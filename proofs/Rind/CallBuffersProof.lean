module
public import Rind.CallBuffers
public import Rind.CallDescProof
@[expose] public section

/-! The buffers of `Rind.CallBuffers` are the regions that proofs about our
instruction model read. -/

open VG
namespace rind.abi

def Buffer.region (b : Buffer) : Region := ⟨b.base, b.len⟩

variable {R R' : Type}

theorem shared_region (f : R → R') (args : List (R × Arg)) (g : R' → BitVec 64) :
    refs (args.map fun a => (f a.1, a.2)) g = (shared args (g ∘ f)).map Buffer.region := by
  induction args with
  | nil => rfl
  | cons a l ih => obtain ⟨r, a⟩ := a; cases a <;> simp_all [refs, shared, Buffer.region]

theorem writable_region (f : R → R') (args : List (R × Arg)) (g : R' → BitVec 64) :
    refMuts (args.map fun a => (f a.1, a.2)) g = (writable args (g ∘ f)).map Buffer.region := by
  induction args with
  | nil => rfl
  | cons a l ih => obtain ⟨r, a⟩ := a; cases a <;> simp_all [refMuts, writable, Buffer.region]

theorem shared_eq (args : List (R × Arg)) (g : R → BitVec 64) :
    refs args g = (shared args g).map Buffer.region := by
  simpa using shared_region id args g

theorem writable_eq (args : List (R × Arg)) (g : R → BitVec 64) :
    refMuts args g = (writable args g).map Buffer.region := by
  simpa using writable_region id args g

theorem contents_region (m : Mem) (bs : List Buffer) :
    abi.contents m (bs.map Buffer.region) = held m bs := by
  simp [abi.contents, held, List.flatMap_map, Buffer.region]

theorem writable_congr {args : List (R × Arg)} {g h : R → BitVec 64} (e : ∀ a ∈ args, g a.1 = h a.1) :
    writable args g = writable args h :=
  List.filterMap_congr fun a ha => by rcases a with ⟨r, _ | _ | _ | _ | _⟩ <;> simp [e _ ha]

theorem shared_congr {args : List (R × Arg)} {g h : R → BitVec 64} (e : ∀ a ∈ args, g a.1 = h a.1) :
    shared args g = shared args h :=
  List.filterMap_congr fun a ha => by rcases a with ⟨r, _ | _ | _ | _ | _⟩ <;> simp [e _ ha]

end rind.abi
