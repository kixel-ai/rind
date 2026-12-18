// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

fn bytes(s: &str) -> [u8; 56] {
    hex::decode(s).unwrap().try_into().unwrap()
}

fn x448(k: &[u8; 56], u: &[u8; 56]) -> [u8; 56] {
    let key = PrivateKey::from_bytes(k).unwrap();
    let peer = PublicKey::try_from_slice(u).unwrap();
    ct::into_public(key.diffie_hellman(&peer).unwrap().0)
}

/// The key decodes u once and keeps its bytes as given, even when they
/// exceed p: RFC 7748 reduces u, not its serialization.
#[test]
fn public_key_caches_u() {
    // p + 5 = 2^448 - 2^224 + 4, which reduces to the base point's u = 5.
    let mut above_p = [0; 56];
    above_p[0] = 4;
    above_p[28..].fill(0xff);
    let peer = PublicKey::try_from_slice(&above_p).unwrap();
    assert_eq!(peer.as_bytes(), above_p);
    assert_eq!(peer.u.0, Field::decode(&above_p).0);
    assert_eq!(peer.u.encode(), Field::small(5).encode());

    let key = PrivateKey::from_bytes(&[7; 56]).unwrap();
    let first = ct::into_public(key.diffie_hellman(&peer).unwrap().0);
    let second = ct::into_public(key.diffie_hellman(&peer).unwrap().0);
    assert_eq!(first, second);
    assert_eq!(first, key.public_key().as_bytes());

    assert!(PublicKey::try_from_slice(&above_p[..55]).is_err());
}

#[test]
fn rfc7748() {
    for (k, u, expected) in [
        (
            "3d262fddf9ec8e88495266fea19a34d28882acef045104d0d1aae121700a779c984c24f8cdd78fbff44943eba368f54b29259a4f1c600ad3",
            "06fce640fa3487bfda5f6cf2d5263f8aad88334cbd07437f020f08f9814dc031ddbdc38c19c6da2583fa5429db94ada18aa7a7fb4ef8a086",
            "ce3e4ff95a60dc6697da1db1d85e6afbdf79b50a2412d7546d5f239fe14fbaadeb445fc66a01b0779d98223961111e21766282f73dd96b6f",
        ),
        (
            "203d494428b8399352665ddca42f9de8fef600908e0d461cb021f8c538345dd77c3e4806e25f46d3315c44e0a5b4371282dd2c8d5be3095f",
            "0fbcc2f993cd56d3305b0b7d9e55d4c1a8fb5dbb52f8e9a1e9b6201b165d015894e56c4d3570bee52fe205e28a78b91cdfbde71ce8d157db",
            "884a02576239ff7a2f2f63b2db6a9ff37047ac13568e1e30fe63c4a7ad1b3ee3a5700df34321d62077e63633c575c1c954514e99da7c179d",
        ),
    ] {
        assert_eq!(x448(&bytes(k), &bytes(u)), bytes(expected));
    }
    let alice = PrivateKey::from_bytes(&bytes("9a8f4925d1519f5775cf46b04b5800d4ee9ee8bae8bc5565d498c28dd9c9baf574a9419744897391006382a6f127ab1d9ac2d8c0a598726b")).unwrap();
    let bob = PrivateKey::from_bytes(&bytes("1c306a7ac2a0e2e0990b294470cba339e6453772b075811d8fad0d1d6927c120bb5ee8972b0d3e21374c9c921b09d1b0366f10b65173992d")).unwrap();
    assert_eq!(
        alice.public_key().as_bytes(),
        bytes(
            "9b08f7cc31b7e3e67d22d5aea121074a273bd2b83de09c63faa73d2c22c5d9bbc836647241d953d40c5b12da88120d53177f80e532c41fa0"
        )
    );
    assert_eq!(
        bob.public_key().as_bytes(),
        bytes(
            "3eb7a829b0cd20f5bcfc0b599b6feccf6da4627107bdb0d4f345b43027d8b972fc3e34fb4232a13ca706dcb57aec3dae07bdc1c67bf33609"
        )
    );
    assert_eq!(
        ct::into_public(alice.diffie_hellman(&bob.public_key()).unwrap().0),
        bytes(
            "07fff4181ac6cc95ec1c16a94a0f74d12da232ce40a77552281d282bb60c0b56fd2464c335543936521c24403085d59a449a5037514a879d"
        )
    );
    assert_eq!(
        ct::into_public(bob.diffie_hellman(&alice.public_key()).unwrap().0),
        bytes(
            "07fff4181ac6cc95ec1c16a94a0f74d12da232ce40a77552281d282bb60c0b56fd2464c335543936521c24403085d59a449a5037514a879d"
        )
    );
}

#[test]
fn clamped_multiple_of_order() {
    // 4L is the only clamped multiple of L. Both encodings clamp to it.
    let four_l = bytes(
        "cc1361ad4a0ae38d543d1637ca09b38540da58bb266d3b11a78f28f3fdffffffffffffffffffffffffffffffffffffffffffffffffffffff",
    );
    let mut alias = four_l;
    alias[0] |= 3;
    alias[55] &= 127;
    for scalar in [four_l, alias] {
        let key = PrivateKey::from_bytes(&scalar).unwrap();
        assert_eq!(key.public_key().as_bytes(), [0; 56]);
        assert_eq!(ct::into_public(key.multiply(Field::small(5))), [0; 56]);
    }
}

#[test]
fn iterations() {
    let mut k = [0; 56];
    k[0] = 5;
    let mut u = k;
    (k, u) = (x448(&k, &u), k);
    assert_eq!(
        k,
        bytes(
            "3f482c8a9f19b01e6c46ee9711d9dc14fd4bf67af30765c2ae2b846a4d23a8cd0db897086239492caf350b51f833868b9bc2b3bca9cf4113"
        )
    );
    for _ in 1..1000 {
        (k, u) = (x448(&k, &u), k);
    }
    assert_eq!(
        k,
        bytes(
            "aa3b4749d55b9daf1e5b00288826c467274ce3ebbdd5c17b975e09d4af6c67cf10d087202db88286e2b79fceea3ec353ef54faa26e219f38"
        )
    );
}
