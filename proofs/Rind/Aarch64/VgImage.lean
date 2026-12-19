module
public import Rind.Aarch64.VgDispatch
public import Rind.Aarch64.VgWords

@[expose] public section
namespace ArmPilot.Routine.Linked
open VG VG.AArch64

/-- Link facts only. Table words stay attached to the source instruction. -/
inductive Words (im : Image) (tables : Tables) : List Instr → Addr → Addr → Prop
  | nil (p : Addr) : Words im tables [] p p
  | word {i is p r} : covered i → Legal i → At im p i → Words im tables is (p+4) r →
      Words im tables (i :: is) p r
  | scalar {sz t n off name ws is p r} : Legal (.ldrTbl sz t n off name ws) → tables name ws →
      At im p (.ldrTbl sz t n off name ws) → Words im tables is (p+4) r →
      Words im tables (.ldrTbl sz t n off name ws :: is) p r
  | quad {t n off name ws is p r} : Legal (.ldrqTbl t n off name ws) → tables name ws →
      At im p (.ldrqTbl t n off name ws) → Words im tables is (p+4) r →
      Words im tables (.ldrqTbl t n off name ws :: is) p r
  | address {d name is p r} :
      ((delta p (im.symbols name)).setWidth 21).signExtend 64 = delta p (im.symbols name) →
      im.fetch p = some (adrpWord d ((delta p (im.symbols name)).setWidth 21)) →
      im.fetch (p + 4) = some (loWord d ((im.symbols name).setWidth 12)) →
      Words im tables is (p+8) r → Words im tables (.adrSym d name :: is) p r
  | align {k o is p q r pcs} : Legal (.align k) → p = BitVec.ofNat 64 (4 * o) →
      Padding im p (padding o k) q pcs → Words im tables is q r →
      Words im tables (.align k :: is) p r

theorem Words.block {im tables is p r} (h : Words im tables is p r) : Block im tables is p r := by
  induction h with
  | nil => exact .nil _
  | word hc hl atPC _ ih => exact .cons (.ordinary atPC hc hl) ih
  | scalar hl present atPC _ ih => exact .cons (.table atPC present (scalar_table _ _ _ _ _ _ hl)) ih
  | quad hl present atPC _ ih => exact .cons (.table atPC present (quad_table _ _ _ _ _ hl)) ih
  | address fits hi lo _ ih => exact .cons (.symbol _ _ fits hi lo) ih
  | align hl base pad _ ih => exact .cons (.align hl base pad) ih

/-- An edge can lead into a shared block or leave an out-of-line arm. -/
structure Edge (im : Image) (p q : Addr) where
  off : Int
  reach : -2^25 ≤ off ∧ off < 2^25
  fetch : im.fetch p = (Rind.AArch64.jumpWord off).map (BitVec.ofNat 32)
  dest : p + BitVec.ofInt 64 (4 * off) = q

structure Test (im : Image) (cond : Rind.AArch64.Cond) (p q : Addr) where
  off : Int
  reach : -2^18 ≤ off ∧ off < 2^18
  fetch : im.fetch p = (Rind.AArch64.branchWord cond off).map (BitVec.ofNat 32)
  dest : p + BitVec.ofInt 64 (4 * off) = q

theorem Edge.step {im p q} (h : Edge im p q) :
    ∃ w, im.fetch p = some w ∧ JumpAt h.off w := by
  obtain ⟨w, enc, step⟩ := jump h.off h.reach
  exact ⟨w, by rw [h.fetch, enc, Option.map_some, BitVec.ofNat_toNat, BitVec.setWidth_eq], step⟩

theorem Test.step {im cond p q} (h : Test im cond p q) :
    ∃ w, im.fetch p = some w ∧ BranchAt cond h.off w := by
  obtain ⟨w, enc, step⟩ := branch cond h.off h.reach
  exact ⟨w, by rw [h.fetch, enc, Option.map_some, BitVec.ofNat_toNat, BitVec.setWidth_eq], step⟩

/-- A certificate indexes each fetch by the actual source program, including
the bodies attached to its call nodes. It contains no execution hypothesis. -/
inductive Placed (im : Image) (tables : Tables) : Prog isa → Addr → Addr → Prop
  | block {is p r} : Words im tables is p r → Placed im tables (.block is) p r
  | seq {c d p q r} : Placed im tables c p q → Placed im tables d q r → Placed im tables (.seq c d) p r
  | branch {cond c d p q r} : Test im (.vg cond) p q → Placed im tables c q r →
      Placed im tables d (p+4) r → Placed im tables (.ite cond c d) p r
  | loop {cond c p q} : Placed im tables c p q → Test im (.vg cond) q p →
      Placed im tables (.loop c cond) p (q+4)
  | jump {c p q r} : Edge im p q → Placed im tables c q r → Placed im tables c p r
  | exit {c p q r} : Placed im tables c p q → Edge im q r → Placed im tables c p r
  | call {name c p q r off} : -2^25 ≤ off ∧ off < 2^25 →
      im.fetch p = (callWord off).map (BitVec.ofNat 32) →
      (im.veneerAt (p + BitVec.ofInt 64 (4 * off))).getD (p + BitVec.ofInt 64 (4 * off)) = q →
      Placed im tables c q r → im.fetch r = some (.ofNat 32 retWord) →
      Placed im tables (.call name c) p (p+4)
  | save {a b c p q} : At im p (.push a) → Placed im tables c (p+4) q → At im q (.pop b) →
      Placed im tables (.frame (.push a) c (.pop b)) p (q+4)
  | alloc {n c p q} : n < 4096 → At im p (.alloc n) → Placed im tables c (p+4) q → At im q (.free n) →
      Placed im tables (.frame (.alloc n) c (.free n)) p (q+4)
  | last {reg name c p r} : At im p (.blr reg) → Placed im tables c (im.symbols name) r →
      im.fetch r = some (.ofNat 32 retWord) →
      Placed im tables (.icall (.blr reg) name c (.block [])) p (p+4)
  | dispatch {reg name c d p r} : At im p (.blr reg) → Placed im tables c (im.symbols name) r →
      im.fetch r = some (.ofNat 32 retWord) → Placed im tables d p (p+4) →
      Placed im tables (.icall (.blr reg) name c d) p (p+4)

theorem Placed.lifts {im tables c p r} (h : Placed im tables c p r) : Lifts im tables c p r := by
  induction h with
  | block w => exact w.block.lifts
  | seq _ _ l r => exact l.seq r
  | branch test _ _ yes no =>
    obtain ⟨_, fetch, take⟩ := test.step
    exact .branch fetch take (by rw [test.dest]; exact yes) no
  | loop _ test body =>
    obtain ⟨_, fetch, take⟩ := test.step
    exact body.loop fetch take test.dest
  | jump edge _ body =>
    obtain ⟨_, fetch, take⟩ := edge.step
    exact .jump fetch take (by rw [edge.dest]; exact body)
  | @exit c p q r _ edge body =>
    obtain ⟨_, fetch, take⟩ := edge.step
    obtain ⟨D, hd, go⟩ := body
    refine ⟨Chain D (Fixed [q]), hd.chain (uniqueFixed _), ?_⟩
    intro s a n rel v pc total
    obtain ⟨t,b,xs,l,z,e,path,rb,pz,data,obs,log⟩ := go s a n rel v pc total
    refine ⟨_,_,_,_,_,e, .seq path (.word (pz ▸ fetch) (take z)),
      ⟨rb.gpr, rb.sp, rb.nzcv, rb.dit, rb.low, rb.mem⟩, by simp [target,pz,edge.dest], data, ?_, log⟩
    rw [pz]
    simpa using (Chain.join (E := Fixed [q]) obs (u := []) (k := [q]) (y := []) ⟨rfl,rfl,rfl⟩)
  | call reach fetch dest _ ret b => exact .call _ _ reach fetch dest b ret
  | save first _ last b => exact .frame first (push_refines _) b last (pop_refines _)
  | alloc hn first _ last b => exact .frame first (alloc_refines _ hn) b last (free_refines _ hn)
  | last first _ ret b => exact .icall _ _ first b ret (.inl rfl)
  | dispatch first _ ret _ b rest => exact .icall _ _ first b ret (.inr rest)

-- Two dispatch alternatives share one BLR. The second returns to the
-- pop, which restores the incoming link even though BLR overwrote x30.
private def sample : Image where
  symbols name := if name = "first" then 16 else 20
  fetch pc := match pc.toNat with
    | 0 => some 0xf81f0ffe
    | 4 => some 0xd63f0000
    | 8 => some 0xf84107fe
    | 16 | 20 => some 0xd65f03c0
    | _ => none
  veneerAt _ := none
  ip0 a := a.x 16
  ip1 a := a.x 17
  nzcv a := a.nzcv

example : Lifts sample (fun _ _ => False) (.frame (.push .x30)
    (.icall (.blr .x0) "first" (.block [])
      (.icall (.blr .x0) "second" (.block []) (.block []))) (.pop .x30)) 0 12 := by
  have blr : At sample 4 (.blr .x0) := ⟨0xd63f0000, by decide +kernel, rfl⟩
  apply Placed.lifts
  exact .save ⟨0xf81f0ffe, by decide +kernel, rfl⟩
    (.dispatch blr (.block (.nil _)) rfl (.last blr (.block (.nil _)) rfl))
    ⟨0xf84107fe, by decide +kernel, rfl⟩

end ArmPilot.Routine.Linked
