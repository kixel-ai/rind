# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
#
# SysV64. rdi points at five aligned Fe4 slots, rsi at Multiplication.
# rcx holds p's limbs. The local point and field routines preserve all GPRs,
# k1..k6 and ymm30..31. No frame, spills below rsp or nonvolatile registers.
lea rcx, [rip + {p}]
mov eax, 1
kmovw k1, eax
mov eax, 2
kmovw k2, eax
mov eax, 4
kmovw k3, eax
mov eax, 8
kmovw k4, eax
mov eax, 10
kmovw k5, eax
mov eax, 3
kmovw k6, eax
vpbroadcastq ymm30, [rcx]
vpbroadcastq ymm31, [rcx + 32]
mov rdx, [rsi + 8]
cmp byte ptr [rsi], 0
jne 20f

# Comb. Scratch starts zeroed. Set the accumulator to [0,1,1,0].
mov qword ptr [rdi + 8], 1
mov qword ptr [rdi + 16], 1
mov r8d, 81
2:
mov r9, [rsi + 24]
mov r10d, 9
3:
movzx eax, byte ptr [rdx + r8]
# Scan all 16 entries. No masked memory operands, which could
# suppress reads for non-selected entries.
vpbroadcastq ymm10, rax
.irp i,0,1,2,3,4,5,6,7,8,9
    vpxor ymm\i, ymm\i, ymm\i
.endr
xor r11d, r11d
4:
vpbroadcastq ymm11, r11
vpcmpeqq ymm11, ymm11, ymm10
.irp i,0,1,2,3,4,5,6,7,8,9
    vpternlogq ymm\i, ymm11, [r9 + 32*\i], 0xf8
.endr
add r9, 320
inc r11d
cmp r11d, 16
jne 4b
mov rax, [rsi + 16]
movzx eax, byte ptr [rax + r8]
neg eax
kmovw k7, eax
call 40f
call 50f
inc r8d
dec r10d
jne 3b
sub r8d, 18
js 30f
call 60f
jmp 2b

# Straus. Build the two public tables [P,3P,...,15P] in place, keeping
# 2P in the fifth scratch slot and converting each sum to projective Niels.
20:
mov r8, [rsi + 16]
mov r9d, 2
21:
.irp i,0,1,2,3,4,5,6,7,8,9
    vmovdqa ymm0, [r8 + 32*\i]
    vmovdqa [rdi + 32*\i], ymm0
.endr
call 70f
call 60f
.irp i,0,1,2,3,4,5,6,7,8,9
    vmovdqa ymm0, [rdi + 32*\i]
    vmovdqa [rdi + 1280 + 32*\i], ymm0
.endr
mov r10d, 7
22:
.irp i,0,1,2,3,4,5,6,7,8,9
    vmovdqa ymm0, [rdi + 1280 + 32*\i]
    vmovdqa [rdi + 32*\i], ymm0
    vmovdqa ymm1, [r8 + 32*\i]
    vmovdqa [rdi + 640 + 32*\i], ymm1
.endr
call 50f
add r8, 320
call 70f
dec r10d
jne 22b
add r8, 320
dec r9d
jne 21b

vpxor ymm0, ymm0, ymm0
.irp i,0,1,2,3,4,5,6,7,8,9
    vmovdqa [rdi + 32*\i], ymm0
.endr
mov qword ptr [rdi + 8], 1
mov qword ptr [rdi + 16], 1
mov r8d, 223
23:
# Widths 5,5,8,8 give absolute digits <= 15,15,127,127. Mask each
# index to the actual table size here too, independently of the recoder.
.macro c448_digit off, ptr, base, mask
    movsx eax, byte ptr [rdx + r8 + \off]
    test eax, eax
    jz 24f
    mov r9d, eax
    sar r9d, 31
    xor eax, r9d
    sub eax, r9d
    shr eax, 1
    and eax, \mask
    imul eax, eax, 320
    add rax, [rsi + \ptr]
    kmovw k7, r9d
    .irp i,0,1,2,3,4,5,6,7,8,9
        vmovdqa ymm\i, [rax + \base + 32*\i]
    .endr
    call 40f
    call 50f
24:
.endm
c448_digit 0, 16, 0, 7
c448_digit 224, 16, 2560, 7
c448_digit 448, 24, 0, 63
c448_digit 672, 32, 0, 63
.purgem c448_digit
dec r8d
js 30f
call 60f
jmp 23b
30:
vzeroupper
ret

# Conditionally negate the Niels point in ymm0..9. k7 masks registers
# only. Swap Y-X with Y+X and replace td by 2p-td.
40:
kandw k2, k3, k7
.irp i,0,1,2,3,4,5,6,7,8,9
    vpbroadcastq ymm10, [rcx + 8*\i]
    vpaddq ymm10, ymm10, ymm10
    vpermq ymm\i{{k7}}, ymm\i, 0xe1
    vpsubq ymm\i{{k2}}, ymm10, ymm\i
    vmovdqa [rdi + 640 + 32*\i], ymm\i
.endr
kshiftrw k2, k3, 1
ret

# Niels add. [Y-X,Y+X,T,Z] * [y-x,y+x,td,z] -> [A,B,C,ZZ].
50:
.irp i,0,1,2,3,4,5,6,7,8,9
    vmovdqa ymm0, [rdi + 32*\i]
    vpbroadcastq ymm1, [rcx + 8*\i]
    vpaddq ymm1, ymm1, ymm1
    vpermq ymm2, ymm0, 0xb5
    vpermq ymm3, ymm0, 0
    vpsubq ymm3{{k1}}, ymm1, ymm3
    vpaddq ymm2{{k6}}, ymm2, ymm3
    vmovdqa [rdi + 320 + 32*\i], ymm2
.endr
call 80f
# E=B-A, D=B+A, F=ZZ-C, G=ZZ+C. Form [E,G,F,E] * [F,D,G,D].
.irp i,0,1,2,3,4,5,6,7,8,9
    vmovdqa ymm0, [rdi + 32*\i]
    vpbroadcastq ymm1, [rcx + 8*\i]
    vpaddq ymm1, ymm1, ymm1
    vpermq ymm2, ymm0, 0xf5
    vpermq ymm3, ymm0, 0xa0
    vpaddq ymm4, ymm2, ymm3
    vpaddq ymm2, ymm2, ymm1
    vpsubq ymm2, ymm2, ymm3
    vpunpcklqdq ymm5, ymm2, ymm4
    vpermq ymm6, ymm5, 0x2c
    vpermq ymm7, ymm5, 0x76
    vmovdqa [rdi + 320 + 32*\i], ymm6
    vmovdqa [rdi + 640 + 32*\i], ymm7
.endr
jmp 80f

# Double. [X,Y,Z,X+Y]^2 -> [A,B,C,S].
60:
.irp i,0,1,2,3,4,5,6,7,8,9
    vmovdqa ymm0, [rdi + 32*\i]
    vpermq ymm1, ymm0, 0
    vpermq ymm2, ymm0, 0x55
    vpaddq ymm0{{k4}}, ymm1, ymm2
    vmovdqa [rdi + 320 + 32*\i], ymm0
.endr
call 90f
# H=A+B, G=B-A, E=S-H, F=2C+A-B. The 2p and 3p biases keep
# the differences nonnegative even at the loose post-carry bounds.
.irp i,0,1,2,3,4,5,6,7,8,9
    vmovdqa ymm0, [rdi + 32*\i]
    vpbroadcastq ymm1, [rcx + 8*\i]
    vpaddq ymm2, ymm1, ymm1
    vpermq ymm3, ymm0, 0
    vpermq ymm4, ymm0, 0x55
    vpermq ymm5, ymm0, 0xaa
    vpermq ymm6, ymm0, 0xff
    vpaddq ymm7, ymm3, ymm4
    vpsubq ymm8, ymm4, ymm3
    vpaddq ymm9, ymm2, ymm8
    vpaddq ymm5, ymm5, ymm5
    vpaddq ymm5, ymm5, ymm2
    vpsubq ymm5, ymm5, ymm8
    vpaddq ymm6, ymm6, ymm2
    vpaddq ymm6, ymm6, ymm1
    vpsubq ymm6, ymm6, ymm7
    vmovdqa64 ymm6{{k3}}, ymm5
    vmovdqa64 ymm6{{k2}}, ymm9
    vmovdqa64 ymm5{{k5}}, ymm7
    vmovdqa64 ymm5{{k3}}, ymm9
    vmovdqa [rdi + 320 + 32*\i], ymm6
    vmovdqa [rdi + 640 + 32*\i], ymm5
.endr
jmp 80f

# Projective Niels at r8. Multiply T by 78164 (<2^62 per limb),
# carry the two 224-bit halves and fold phi^2 = phi + 1.
70:
vpbroadcastq ymm10, [rip + {td}]
.irp i,0,1,2,3,4,5,6,7,8,9
    vpbroadcastq ymm\i, [rdi + 32*\i + 24]
    vpmullq ymm\i, ymm\i, ymm10
.endr
.macro c448_carry i,j
    vpsrlq ymm11, ymm\i, 45
    vpandq ymm\i, ymm\i, ymm30
    vpaddq ymm\j, ymm\j, ymm11
.endm
c448_carry 0,1
c448_carry 5,6
c448_carry 1,2
c448_carry 6,7
c448_carry 2,3
c448_carry 7,8
c448_carry 3,4
c448_carry 8,9
vpsrlq ymm10, ymm4, 44
vpsrlq ymm11, ymm9, 44
vpandq ymm4, ymm4, ymm31
vpandq ymm9, ymm9, ymm31
vpaddq ymm0, ymm0, ymm11
vpaddq ymm5, ymm5, ymm10
vpaddq ymm5, ymm5, ymm11
c448_carry 0,1
c448_carry 5,6
.purgem c448_carry
.irp i,0,1,2,3,4,5,6,7,8,9
    vmovdqa ymm10, [rdi + 32*\i]
    vpbroadcastq ymm11, [rcx + 8*\i]
    vpaddq ymm11, ymm11, ymm11
    vpermq ymm12, ymm10, 0x95
    vpermq ymm13, ymm10, 0
    vpaddq ymm12{{k1}}, ymm12, ymm11
    vpsubq ymm12{{k1}}, ymm12, ymm13
    vpaddq ymm12{{k2}}, ymm12, ymm13
    vpsubq ymm12{{k3}}, ymm11, ymm\i
    vpaddq ymm12{{k4}}, ymm12, ymm12
    vmovdqa [r8 + 32*\i], ymm12
.endr
ret

# Four parallel products (80) or squares (90), following Curve448Ifma.lean.
# With phi = 2^224 and inputs a + b*phi, c + d*phi, use
# P0 = ac, P1 = bd, P2 = (a+b)(c+d). Since phi^2 = phi+1 the product
# is (P0+P1) + phi*(P2-P0). Each half has five limbs. The first factor
# and half-sum stay in ymm0..14. The second and its sum occupy adjacent
# scratch rows. Even doubled half-sums are below IFMA's 52-bit limit.
.macro c448_term lo,hi,i,j,square
    .if \square
        .if \i < \j
            vpaddq ymm15, ymm\i, ymm\i
            vpmadd52luq ymm\lo, ymm15, ymm\j
            vpmadd52huq ymm\hi, ymm15, ymm\j
        .elseif \i == \j
            vpmadd52luq ymm\lo, ymm\i, ymm\j
            vpmadd52huq ymm\hi, ymm\i, ymm\j
        .endif
    .else
        vmovdqa ymm15, [rdi + 640 + 32*\j]
        vpmadd52luq ymm\lo, ymm\i, ymm15
        vpmadd52huq ymm\hi, ymm\i, ymm15
    .endif
.endm

# Accumulate the three 5x5 diagonals in low/high pairs. A stage uses
# diagonals k and k+5. The latter weighs twice as much in the next half
# because five full 45-bit limbs span 225 bits.
.macro c448_diag k, l0,h0,l1,h1,l2,h2,square
    .irp reg,\l0,\h0,\l1,\h1,\l2,\h2
        vpxord ymm\reg, ymm\reg, ymm\reg
    .endr
    .irp i,0,1,2,3,4
        .irp j,0,1,2,3,4
            .if \i + \j == \k
                c448_term \l0,\h0,\i,\j,\square
            .endif
        .endr
    .endr
    .irp i,5,6,7,8,9
        .irp j,5,6,7,8,9
            .if \i + \j == 10 + \k
                c448_term \l1,\h1,\i,\j,\square
            .endif
        .endr
    .endr
    .irp i,10,11,12,13,14
        .irp j,10,11,12,13,14
            .if \i + \j == 20 + \k
                c448_term \l2,\h2,\i,\j,\square
            .endif
        .endr
    .endr
.endm

# D = P2-P0. The signed shift transfers the full borrow or carry of
# the low accumulator to the high one, as in the lane model's sub52.
.macro c448_diff lo,hi,p0l,p0h
    vpsubq ymm\lo, ymm\lo, ymm\p0l
    vpsubq ymm\hi, ymm\hi, ymm\p0h
    vpsraq ymm15, ymm\lo, 52
    vpandq ymm\lo, ymm\lo, qword ptr [rip + {mask52}]{{1to4}}
    vpaddq ymm\hi, ymm\hi, ymm15
.endm
.macro c448_emit limb,lo,hi,carry,bits,mask
    vpandq ymm15, ymm\lo, ymm\mask
    vmovdqa [rdi + 32*(\limb)], ymm15
    vpsrlq ymm\carry, ymm\lo, \bits
    vpsllq ymm\hi, ymm\hi, 52-\bits
    vpaddq ymm\carry, ymm\carry, ymm\hi
.endm
.macro c448_product square
    .irp i,0,1,2,3,4,5,6,7,8,9
        vmovdqa ymm\i, [rdi + 320 + 32*\i]
    .endr
    .irp i,0,1,2,3,4
        vpaddq ymm1\i, ymm\i, [rdi + 480 + 32*\i]
        .if !\square
            vmovdqa ymm15, [rdi + 640 + 32*\i]
            vpaddq ymm15, ymm15, [rdi + 800 + 32*\i]
            vmovdqa [rdi + 960 + 32*\i], ymm15
        .endif
    .endr
    # Seed both carry chains with the folded carries from limbs 4 and 9.
    c448_diag 4,16,17,18,19,20,21,\square
    c448_diff 20,21,16,17
    vpaddq ymm16, ymm16, ymm18
    vpaddq ymm17, ymm17, ymm19
    c448_emit 4,16,17,29,44,31
    c448_emit 9,20,21,28,44,31
    vpaddq ymm29, ymm29, ymm28
    .irp k,0,1,2,3
        c448_diag \k,16,17,18,19,20,21,\square
        c448_diag \k+5,22,23,24,25,26,27,\square
        c448_diff 20,21,16,17
        vpaddq ymm24, ymm24, ymm26
        vpaddq ymm25, ymm25, ymm27
        c448_diff 26,27,22,23
        # Low half: P0 + P1 + 2*D' + carry.
        vpaddq ymm16, ymm16, ymm18
        vpaddq ymm17, ymm17, ymm19
        vpaddq ymm26, ymm26, ymm26
        vpaddq ymm27, ymm27, ymm27
        vpaddq ymm16, ymm16, ymm26
        vpaddq ymm17, ymm17, ymm27
        vpaddq ymm16, ymm16, ymm28
        c448_emit \k,16,17,28,45,30
        # High half: D + 2*(P1'+P2') + carry.
        vpaddq ymm24, ymm24, ymm24
        vpaddq ymm25, ymm25, ymm25
        vpaddq ymm20, ymm20, ymm24
        vpaddq ymm21, ymm21, ymm25
        vpaddq ymm20, ymm20, ymm29
        c448_emit \k+5,20,21,29,45,30
    .endr
.endm
80:
c448_product 0
jmp 91f
90:
c448_product 1
91:
.purgem c448_product
.purgem c448_emit
.purgem c448_diff
.purgem c448_diag
.purgem c448_term
# Fold the final short-limb carries. Only limbs 1 and 6 can be loose.
vpaddq ymm4, ymm28, [rdi + 128]
vpaddq ymm9, ymm29, [rdi + 288]
vpsrlq ymm0, ymm9, 44
vpsrlq ymm5, ymm4, 44
vpandq ymm4, ymm4, ymm31
vpandq ymm9, ymm9, ymm31
vmovdqa [rdi + 128], ymm4
vmovdqa [rdi + 288], ymm9
vpaddq ymm5, ymm5, ymm0
.irp i,0,5
    vpaddq ymm\i, ymm\i, [rdi + 32*\i]
    vpsrlq ymm1, ymm\i, 45
    vpandq ymm\i, ymm\i, ymm30
    vpaddq ymm1, ymm1, [rdi + 32*\i + 32]
    vmovdqa [rdi + 32*\i], ymm\i
    vmovdqa [rdi + 32*\i + 32], ymm1
.endr
ret
