//! Constant-time AVX2 table row copy shared by point selection and RSA.

// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// The routine uses only caller-saved GPRs and ymm0..ymm9. Two stack slots hold
// the output pointer and selector while the loops reuse their registers. Numeric
// labels stay local on both ELF and Mach-O, so LLVM can relax the same jumps.
// The private naked SysV function lets rustc provide the platform thunk,
// unwind metadata, mangled symbol, and per-function text section.
#[unsafe(naked)]
unsafe extern "sysv64" fn copy_row_avx2(
    z: *mut u64,
    table: *const u64,
    height: u64,
    width: u64,
    idx: u64,
) {
    core::arch::naked_asm!(
        r#"
    push rdi
    push r8
    cmp rcx, 18
    je 8f
    mov rax, 1
    vmovq xmm8, rax
    vpbroadcastq ymm8, xmm8
    vmovq xmm4, qword ptr [rsp]
    vpbroadcastq ymm4, xmm4
    xor r9, r9
2: // block
    mov rax, rcx
    sub rax, r9
    cmp rax, 16
    jb 5f
    vpxor ymm0, ymm0, ymm0
    vpxor ymm1, ymm1, ymm1
    vpxor ymm2, ymm2, ymm2
    vpxor ymm3, ymm3, ymm3
    xor rax, rax
    vmovq xmm5, rax
    vpbroadcastq ymm5, xmm5
    lea r11, [rsi + r9 * 8]
    xor r10, r10
3: // block_row
    cmp r10, rdx
    jae 4f
    vpcmpeqq ymm6, ymm4, ymm5
    vmovdqu ymm7, [r11]
    vpand ymm7, ymm7, ymm6
    vpor ymm0, ymm0, ymm7
    vmovdqu ymm7, [r11 + 32]
    vpand ymm7, ymm7, ymm6
    vpor ymm1, ymm1, ymm7
    vmovdqu ymm7, [r11 + 64]
    vpand ymm7, ymm7, ymm6
    vpor ymm2, ymm2, ymm7
    vmovdqu ymm7, [r11 + 96]
    vpand ymm7, ymm7, ymm6
    vpor ymm3, ymm3, ymm7
    lea r11, [r11 + rcx * 8]
    inc r10
    vpaddq ymm5, ymm5, ymm8
    jmp 3b
4: // block_store
    mov rax, [rsp + 8]
    vmovdqu [rax + r9 * 8], ymm0
    vmovdqu [rax + r9 * 8 + 32], ymm1
    vmovdqu [rax + r9 * 8 + 64], ymm2
    vmovdqu [rax + r9 * 8 + 96], ymm3
    add r9, 16
    jmp 2b
5: // tail
    cmp r9, rcx
    jae 13f
    mov rax, [rsp + 8]
    mov qword ptr [rax + r9 * 8], 0
    lea r11, [rsi + r9 * 8]
    xor r10, r10
6: // tail_row
    cmp r10, rdx
    jae 7f
    xor rax, rax
    cmp r10, qword ptr [rsp]
    cmove rax, [r11]
    mov r8, [rsp + 8]
    or [r8 + r9 * 8], rax
    lea r11, [r11 + rcx * 8]
    inc r10
    jmp 6b
7: // tail_next
    inc r9
    jmp 5b
8: // width18
    vpxor ymm0, ymm0, ymm0
    vpxor ymm1, ymm1, ymm1
    vpxor ymm2, ymm2, ymm2
    vpxor ymm3, ymm3, ymm3
    vpxor xmm9, xmm9, xmm9
    mov rax, 1
    vmovq xmm8, rax
    vpbroadcastq ymm8, xmm8
    vmovq xmm4, qword ptr [rsp]
    vpbroadcastq ymm4, xmm4
    xor rax, rax
    vmovq xmm5, rax
    vpbroadcastq ymm5, xmm5
    xor r10, r10
    mov r11, rsi
9: // 18row
    cmp r10, rdx
    jae 12f
    vpcmpeqq ymm6, ymm4, ymm5
    vmovdqu ymm7, [r11]
    vpand ymm7, ymm7, ymm6
    vpor ymm0, ymm0, ymm7
    vmovdqu ymm7, [r11 + 32]
    vpand ymm7, ymm7, ymm6
    vpor ymm1, ymm1, ymm7
    vmovdqu ymm7, [r11 + 64]
    vpand ymm7, ymm7, ymm6
    vpor ymm2, ymm2, ymm7
    vmovdqu ymm7, [r11 + 96]
    vpand ymm7, ymm7, ymm6
    vpor ymm3, ymm3, ymm7
    vmovdqu xmm7, [r11 + 128]
    vpand xmm7, xmm7, xmm6
    vpor xmm9, xmm9, xmm7
    lea r11, [r11 + rcx * 8]
    inc r10
    vpaddq ymm5, ymm5, ymm8
    jmp 9b
12: // 18store
    mov rax, [rsp + 8]
    vmovdqu [rax], ymm0
    vmovdqu [rax + 32], ymm1
    vmovdqu [rax + 64], ymm2
    vmovdqu [rax + 96], ymm3
    vmovdqu [rax + 128], xmm9
13: // done
    pop r8
    pop rdi
    vzeroupper
    ret
"#
    )
}

/// Copy one zero-based row, or zeroes when `idx >= height`.
pub(crate) fn copy_row(
    z: &mut [u64],
    table: &[u64],
    height: u64,
    idx: u64,
    _token: super::cpu::HaveAvx2,
) {
    assert!(height.checked_mul(z.len() as u64) == Some(table.len() as u64));
    // SAFETY: the slices satisfy the routine's exact row-layout contract.
    unsafe { copy_row_avx2(z.as_mut_ptr(), table.as_ptr(), height, z.len() as u64, idx) }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::{super::cpu::HaveAvx2, copy_row};

    #[test]
    fn copies_rows_and_zeroes_out_of_range() {
        let Some(token) = HaveAvx2::check() else {
            return;
        };
        for width in [1, 4, 8, 18, 20] {
            let height = 7;
            let table: Vec<u64> = (0..height * width)
                .map(|i| i as u64 ^ 0x9e37_79b9_7f4a_7c15)
                .collect();
            for idx in 0..=height + 1 {
                let mut got = vec![u64::MAX; width];
                copy_row(&mut got, &table, height as u64, idx as u64, token);
                let want = if idx < height {
                    table[idx * width..(idx + 1) * width].to_vec()
                } else {
                    vec![0; width]
                };
                assert_eq!(got, want, "width={width}, idx={idx}");
            }
        }
    }

    #[cfg(all(rind_abi_check, rind_std))]
    #[test]
    fn abi() {
        let Some(_token) = HaveAvx2::check() else {
            return;
        };
        let mut z = [0; 4];
        let table = [7; 12];
        // SAFETY: the arguments satisfy the routine's row-layout contract.
        unsafe {
            crate::low::abi::call!(
                unsafe extern "sysv64" super::copy_row_avx2,
                z.as_mut_ptr(),
                table.as_ptr(),
                3,
                4,
                2
            );
        }
    }
}
