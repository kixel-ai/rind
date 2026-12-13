use std::io::{self, Read, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

const MAX_FRAME: usize = 128 * 1024;

fn invalid(message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message.into())
}

fn encode(words: &[&str]) -> Vec<u8> {
    let mut frame = vec![0; 4];
    for (index, word) in words.iter().enumerate() {
        // The vector driver already formats its requests. Pack its byte
        // arguments while preserving numbers and set names as text.
        let text = match words[0] {
            "shake128" | "shake256" | "shake128-symcrypt" | "chacha20" | "chacha20-s2n"
            | "aes-ctr" => index == 2,
            "xmd" => index == 3,
            "hkdf" => index == 5,
            "pbkdf2" => index >= 4,
            "rsa-pss-verify" => index == 6,
            op if op.starts_with("core.") => index >= 3,
            op if op.starts_with("mlkem-") || op.starts_with("mldsa-") => index == 1,
            _ => false,
        };
        let packed = index != 0
            && !text
            && (*word == "-"
                || (word.len().is_multiple_of(2)
                    && word.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))));
        if packed {
            let bytes = if *word == "-" {
                Vec::new()
            } else {
                spec_tests::unhex(word)
            };
            frame.push(1);
            frame.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
            frame.extend_from_slice(&bytes);
        } else {
            frame.push(0);
            frame.extend_from_slice(&(word.len() as u32).to_le_bytes());
            frame.extend_from_slice(word.as_bytes());
        }
    }
    let len = frame.len() - 4;
    assert!(
        (1..=MAX_FRAME).contains(&len),
        "invalid request length {len}"
    );
    frame[..4].copy_from_slice(&(len as u32).to_le_bytes());
    frame
}

fn decode(input: &mut impl Read) -> io::Result<String> {
    let mut len = [0; 4];
    input.read_exact(&mut len)?;
    let len = u32::from_le_bytes(len) as usize;
    if !(1..=MAX_FRAME).contains(&len) {
        return Err(invalid(format!("invalid reply length {len}")));
    }
    let mut frame = vec![0; len];
    input.read_exact(&mut frame)?;
    let kind = frame[0];
    let line = std::str::from_utf8(&frame[1..]).map_err(|e| invalid(e.to_string()))?;
    let refused = matches!(line, "none" | "offcurve" | "badkey" | "infinity" | "panic");
    match kind {
        0 if !refused => Ok(line.to_owned()),
        1 if refused => Ok(line.to_owned()),
        2 => Err(invalid(format!("spec-server rejected the request: {line}"))),
        _ => Err(invalid(format!("invalid reply kind {kind} for {line:?}"))),
    }
}

/// One persistent binary oracle for a fuzz worker.
pub struct Server {
    child: Child,
    input: ChildStdin,
    output: ChildStdout,
}

impl Server {
    /// Launches the compiled spec-server with piped input and output.
    pub fn start(path: &Path) -> io::Result<Self> {
        let mut child = Command::new(path)
            .arg("--binary")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let input = child.stdin.take().unwrap();
        let output = child.stdout.take().unwrap();
        Ok(Self {
            child,
            input,
            output,
        })
    }

    /// Sends a request and returns its validated comparison value.
    pub fn ask(&mut self, words: &[&str]) -> String {
        let line = self
            .exchange(words)
            .unwrap_or_else(|e| panic!("spec-fuzz: {}: {e}", words.join(" ")));
        spec_tests::check_reply(words[0], &line);
        line
    }

    fn exchange(&mut self, words: &[&str]) -> io::Result<String> {
        self.input.write_all(&encode(words))?;
        decode(&mut self.output)
    }

    /// Closes the request stream and checks that the server exits cleanly.
    pub fn finish(self) -> io::Result<()> {
        let Self {
            mut child,
            input,
            mut output,
        } = self;
        drop(input);
        let mut extra = [0];
        let end = output.read(&mut extra);
        if !matches!(end, Ok(0)) {
            let _ = child.kill();
        }
        let status = child.wait()?;
        if end? != 0 {
            return Err(invalid("unexpected output after request stream ended"));
        }
        if !status.success() {
            return Err(invalid(format!("spec-server exited with {status}")));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn request_packs_bytes_but_keeps_decimal_fields() {
        assert_eq!(
            encode(&["shake128", "00ff", "16"]),
            b"\x1b\0\0\0\0\x08\0\0\0shake128\x01\x02\0\0\0\0\xff\0\x02\0\0\x0016"
        );
    }

    #[test]
    fn decodes_consecutive_replies() {
        let mut replies = &b"\x06\0\0\0\0ff 01\x05\0\0\0\x01none"[..];
        assert_eq!(decode(&mut replies).unwrap(), "ff 01");
        assert_eq!(decode(&mut replies).unwrap(), "none");
        assert!(replies.is_empty());
    }

    #[test]
    fn refuses_truncated_replies() {
        for mut reply in [&b"\x06\0\0"[..], &b"\x06\0\0\0\0ff"[..]] {
            assert_eq!(
                decode(&mut reply).unwrap_err().kind(),
                io::ErrorKind::UnexpectedEof
            );
        }
    }

    #[test]
    fn refuses_bad_lengths_and_status() {
        for mut reply in [
            &b"\0\0\0\0"[..],
            &b"\x01\0\x02\0"[..],
            &b"\x05\0\0\0\x01abcd"[..],
            &b"\x04\0\0\0\x02bad"[..],
        ] {
            assert_eq!(
                decode(&mut reply).unwrap_err().kind(),
                io::ErrorKind::InvalidData
            );
        }
    }

    #[test]
    #[ignore = "requires the compiled Lean server"]
    fn persistent_server() {
        let path = std::env::var_os("SPEC_FUZZ_SERVER").expect("set SPEC_FUZZ_SERVER");
        let mut server = Server::start(Path::new(&path)).unwrap();
        for _ in 0..100_000 {
            assert_eq!(
                server.ask(&["sha256", "616263"]),
                "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
            );
        }
        server.finish().unwrap();
    }
}
