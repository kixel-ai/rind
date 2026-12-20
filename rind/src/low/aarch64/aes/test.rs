// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;
use crate::low::aarch64::ghash::PmullTable;

#[test]
fn crypto_values_are_16_byte_aligned() {
    let round_keys = [
        HwDecKey::Aes128(AlignedRoundKeys([[0; 16]; 11])),
        HwDecKey::Aes192(AlignedRoundKeys([[0; 16]; 13])),
        HwDecKey::Aes256(AlignedRoundKeys([[0; 16]; 15])),
    ];
    for key in &round_keys {
        let ptr = match key {
            HwDecKey::Aes128(keys) => keys.0.as_ptr(),
            HwDecKey::Aes192(keys) => keys.0.as_ptr(),
            HwDecKey::Aes256(keys) => keys.0.as_ptr(),
        };
        assert_eq!(ptr.addr() % 16, 0);
    }

    let Some(token) = HaveCryptoExt::check() else {
        return;
    };
    let aes128 = AesKey128::new(&[0; 16], token);
    let aes192 = AesKey192::new(&[0; 24], token);
    let aes256 = AesKey256::new(&[0; 32], token);
    assert_eq!(aes128.round_keys.as_ptr().addr() % 16, 0);
    assert_eq!(aes192.round_keys.as_ptr().addr() % 16, 0);
    assert_eq!(aes256.round_keys.as_ptr().addr() % 16, 0);

    let table = PmullTable::new(0, token);
    assert_eq!(table.htable.as_ptr().addr() % 16, 0);
}

#[test]
#[ignore = "admin/ct-qemu runs it under qemu-aarch64"]
fn ct_qemu_aes_inverse_schedule() {
    use crate::low::ct_qemu;

    let seed = ct_qemu::seed().to_le_bytes();
    for len in [16, 24, 32] {
        let key = seed.iter().cycle().take(len).copied().collect::<Vec<_>>();
        let dec = ct_qemu::traced(|| AesDecKey::new(&key));
        assert!(matches!(dec, AesDecKey::Hw(_)));
    }
}
