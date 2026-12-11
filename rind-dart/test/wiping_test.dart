// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// Checks that every native buffer holding a secret is wiped before it is
// freed, by swapping in an allocator that records each buffer's bytes as it
// frees it.

import 'dart:ffi';
import 'dart:typed_data';

import 'package:ffi/ffi.dart';
import 'package:rind/rind.dart';
import 'package:rind/rsa.dart' as rsa;
import 'package:rind/src/native.dart';
import 'package:test/test.dart';

/// Allocates from calloc and records the bytes of each buffer it frees.
final class Recording implements Allocator {
  final _live = <int, int>{};

  /// The bytes each freed buffer held when freed, in order.
  final freed = <Uint8List>[];

  @override
  Pointer<T> allocate<T extends NativeType>(int byteCount, {int? alignment}) {
    final pointer = calloc.allocate<T>(byteCount, alignment: alignment);
    _live[pointer.address] = byteCount;
    return pointer;
  }

  @override
  void free(Pointer<NativeType> pointer) {
    final size = _live.remove(pointer.address)!;
    freed.add(Uint8List.fromList(pointer.cast<Uint8>().asTypedList(size)));
    calloc.free(pointer);
  }
}

late Recording recording;

/// Expects [sizes] buffers freed since the test began, each wiped and none
/// still live.
void expectWiped(List<int> sizes) {
  expect(recording._live, isEmpty, reason: 'a buffer was never freed');
  expect([for (final bytes in recording.freed) bytes.length], sizes);
  for (final bytes in recording.freed) {
    expect(bytes, everyElement(0));
  }
}

Uint8List bytes(int length, [int start = 1]) =>
    Uint8List.fromList([for (var i = 0; i < length; i++) (start + i) & 0xff]);

Matcher throwsRind(RindError error) =>
    throwsA(isA<RindException>().having((e) => e.error, 'error', error));

void main() {
  setUp(() {
    recording = Recording();
    secretAllocator = recording;
  });
  tearDown(() => secretAllocator = calloc);

  group('helpers', () {
    test('nativeSecretCopy wipes its copy', () {
      final seen = nativeSecretCopy(
        bytes(32),
        (pointer) => Uint8List.fromList(pointer.asTypedList(32)),
      );
      expect(seen, bytes(32));
      expectWiped([32]);
    });

    test('nativeSecretCopy wipes its copy when the call throws', () {
      expect(
        () => nativeSecretCopy(bytes(32), (_) => throw StateError('call')),
        throwsStateError,
      );
      expectWiped([32]);
    });

    test('nativeSecretCopy of nothing frees a byte', () {
      nativeSecretCopy(Uint8List(0), (_) {});
      expectWiped([1]);
    });

    test('nativeSecretOutput returns what the call wrote and wipes it', () {
      final out = nativeSecretOutput(32, (pointer) {
        pointer.asTypedList(32).setAll(0, bytes(32));
        return 20;
      });
      expect(out, bytes(20));
      expectWiped([32]);
    });

    test('nativeSecretOutput wipes what a failing call wrote', () {
      expect(
        () => nativeSecretOutput(32, (pointer) {
          pointer.asTypedList(32).setAll(0, bytes(32));
          return -RindError.wrongLength.index - 1;
        }),
        throwsRind(RindError.wrongLength),
      );
      expectWiped([32]);
    });
  });

  group('PBKDF2', () {
    final secret = Pbkdf2Secret(
      Pbkdf2Algorithm.hmacSha256,
      Uint8List.fromList('passwd'.codeUnits),
    );
    final salt = bytes(16);

    test('derive wipes the key it staged', () {
      final key = secret.derive(2, salt, 48);
      expect(key, isNot(everyElement(0)));
      expectWiped([48]);
    });

    test('derive wipes its buffer when it fails', () {
      expect(
        () => secret.derive(2, salt, 0),
        throwsRind(RindError.wrongLength),
      );
      expectWiped([1]);
    });

    test('verify wipes the key it was given', () {
      final key = secret.derive(2, salt, 32);
      secret.verify(2, salt, key);
      expect(
        () => secret.verify(3, salt, key),
        throwsRind(RindError.badSignature),
      );
      expectWiped([32, 32, 32]);
    });
  });

  group('Argon2id', () {
    final secret = Argon2Secret(Uint8List.fromList('password'.codeUnits));
    final params = Argon2Params(8, 1, 1);
    final salt = bytes(16);

    test('derive wipes the key it staged', () {
      final key = secret.derive(params, salt, 32);
      expect(key, isNot(everyElement(0)));
      expectWiped([32]);
    });

    test('derive wipes its buffer when it fails', () {
      expect(
        () => secret.derive(params, bytes(4), 32),
        throwsRind(RindError.wrongLength),
      );
      expectWiped([32]);
    });

    test('verify wipes the key it was given', () {
      final key = secret.derive(params, salt, 32);
      secret.verify(params, salt, key);
      expect(
        () => secret.verify(params, bytes(16, 2), key),
        throwsRind(RindError.badSignature),
      );
      expectWiped([32, 32, 32]);
    });
  });

  group('RSA', () {
    // Generating stages no secret natively, so it records nothing.
    late Uint8List pkcs8;
    setUpAll(() => pkcs8 = rsa.KeyPair.generate(rsa.KeySize.rsa2048).toPkcs8());

    test('KeyPair import wipes the key it staged', () {
      final der = pkcs8;
      rsa.KeyPair.fromPkcs8(der);
      expectWiped([der.length]);
    });

    test('KeyPair import wipes the key it refused', () {
      final der = Uint8List.fromList(pkcs8)..[pkcs8.length - 1] ^= 1;
      expect(
        () => rsa.KeyPair.fromPkcs8(der),
        throwsRind(RindError.keyRejected),
      );
      expectWiped([der.length]);
    });

    test('DecryptingKey import wipes the key it staged', () {
      final der = pkcs8;
      final key = rsa.DecryptingKey.fromPkcs8(rsa.OaepAlgorithm.sha256, der);
      expectWiped([der.length]);

      // Plaintexts are the caller's to wipe, so decrypting stages none.
      final ciphertext = key.publicKey.encrypt(bytes(16));
      expect(key.decrypt(ciphertext), bytes(16));
      expectWiped([der.length]);
    });
  });
}
