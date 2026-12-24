//! What a result needs beside it to be read: the backend and CPU it is for,
//! and the state that CPU was in. `-` stands for what this host does not say.

use std::fs::read_to_string;

/// The backend, the CPU, and its power settings, on one line each.
pub fn describe() -> String {
    let backend = if cfg!(rind_portable) {
        "portable (--cfg rind_portable)"
    } else {
        std::env::consts::ARCH
    };
    let cpuinfo = read_to_string("/proc/cpuinfo").unwrap_or_default();
    let model = cpuinfo
        .lines()
        .find_map(|line| line.strip_prefix("model name")?.split(": ").nth(1))
        .unwrap_or("-");
    format!(
        "backend: {backend}\ncpu: {model}, logical CPU {}, at most {} kHz\nfeatures: {}\npower: governor {}, preference {}, platform profile {}\nload: {}",
        cpu(),
        cpufreq("cpuinfo_max_freq"),
        features(),
        cpufreq("scaling_governor"),
        cpufreq("energy_performance_preference"),
        read("/sys/firmware/acpi/platform_profile"),
        read("/proc/loadavg"),
    )
}

/// The features the vector cases are about, where the CPU has them.
#[cfg(target_arch = "x86_64")]
fn features() -> String {
    let found = [
        ("vaes", is_x86_feature_detected!("vaes")),
        ("avx512f", is_x86_feature_detected!("avx512f")),
        ("avx512vl", is_x86_feature_detected!("avx512vl")),
        ("avx512ifma", is_x86_feature_detected!("avx512ifma")),
    ];
    let found: Vec<&str> = found.iter().filter(|f| f.1).map(|f| f.0).collect();
    if found.is_empty() {
        "-".into()
    } else {
        found.join(" ")
    }
}

#[cfg(not(target_arch = "x86_64"))]
fn features() -> String {
    "-".into()
}

/// The current frequency of the CPU this runs on.
pub fn mhz() -> String {
    cpufreq("scaling_cur_freq")
        .parse::<u64>()
        .map_or("-".into(), |khz| (khz / 1000).to_string())
}

/// The load average over the last minute.
pub fn load() -> String {
    let load = read("/proc/loadavg");
    load.split(' ').next().unwrap_or("-").into()
}

fn cpufreq(file: &str) -> String {
    read(&format!(
        "/sys/devices/system/cpu/cpu{}/cpufreq/{file}",
        cpu()
    ))
}

/// The CPU this runs on, which `admin/timing` pins.
fn cpu() -> String {
    // proc_pid_stat(5)'s field 39, counted from the name's closing
    // parenthesis, since a name may hold spaces.
    read_to_string("/proc/self/stat")
        .ok()
        .and_then(|stat| Some(stat.rsplit_once(") ")?.1.split(' ').nth(36)?.to_owned()))
        .unwrap_or("-".into())
}

fn read(path: &str) -> String {
    read_to_string(path).map_or("-".into(), |text| text.trim().to_owned())
}
