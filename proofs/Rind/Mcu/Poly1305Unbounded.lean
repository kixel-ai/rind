module
public import Rind.Mcu.Poly1305Stream
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! # The MCU's `poly1305::Unbounded`, its one 26-bit Poly1305 -/

namespace rind.mcu.poly_simd

abbrev Unbounded := low.generic.poly1305_32.Poly1305

namespace Unbounded
open low.generic.poly1305_32

abbrev Tracks := poly.Streaming

theorem new_spec (key : Std.Array U8 32#usize) :
    Poly1305.new key ⦃ p => Tracks (spec.bvs key.val) [] p ⦄ := poly.new_spec key

theorem update_spec {key msg : List (BitVec 8)} {p : Unbounded} (hp : Tracks key msg p) (bytes : Slice U8) :
    p.add_bytes bytes ⦃ q => Tracks key (msg ++ spec.bvs bytes.val) q ⦄ := poly.update_spec p key msg bytes hp

theorem finish_spec {key msg : List (BitVec 8)} {p : Unbounded} (hp : Tracks key msg p) :
    p.finish ⦃ t => spec.bvs t.val = poly1305.mac key msg ⦄ := poly.finish_spec p key msg hp

end Unbounded
end rind.mcu.poly_simd
