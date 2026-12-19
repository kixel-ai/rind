module
public import Rind.X86_64.ChaCha20Poly1305WideStore
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (keyBlock ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# Full-width tails from feed-forward through return

The main SSE4.1 seal loop can exit between the first three groups and
the last group. Its comparisons are separate from the pointer updates.
Both open tails and the AVX2 seal tail store and advance in one block.
-/

namespace rind.x86_64.chacha20poly1305asm.WideStore

open WideFeed (Block)
open Interleave.Small

def count (p : Bool) := if p then 6 else 3

def Rows (p : Bool) (g : State) (st : Block) (i : Nat) (f : Block → Block) :=
  if p then WideFeed.eight g st i f else WideFeed.four g st i f

def Slots (p : Bool) (g : State) (st : Block) (i : Nat) :=
  if p then WideFeed.AvxSlots g st i else WideFeed.SseSlots g st i

def feed (p : Bool) := if p then WideFeed.avx else WideFeed.sse
def stores (p isSeal : Bool) := if p then avx else sse isSeal

def advance (p isSeal : Bool) :=
  OpenXor.order p ++ (if isSeal then Seal.adjust p (count p) else OpenTail.adjust p (count p))

def code (p isSeal : Bool) := (feed p ++ stores p isSeal) ++ advance p isSeal

theorem open_eq : OpenSse.tail256Hash_1 = code false false ∧ OpenAvx2.tail512Done = code true false :=
  ⟨rfl,rfl⟩

theorem seal_eq : SealAvx2.tail512RoundsAnd2xhash_2 = code true true ∧
    SealSse.mainRounds_2 = (feed false ++ stores false true) ++ [.vg (.alu .cmp .rbx (.imm 256))] ∧
    SealSse.mainRounds_3 = advance false true := ⟨rfl,rfl,rfl⟩

variable {b : Buffer} {s u t : S} {p : Bool} {st : Block} {i n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

theorem add (len : st.length = 16) (slots : Slots p s.vg st i)
    (rows : Rows p s.vg st i (chacha20.innerBlock^[10])) :
    ∃ u w, execBlock I (feed p) s = some (u,w) ∧ Rows p u.vg st i keyBlock ∧
      Buffer.Keeps s u ∧ u.vg.gpr = s.vg.gpr ∧ u.vg.mem = s.vg.mem := by
  have keep {v : S} (data : novec v.vg = novec s.vg) (lo : v.lo = s.lo) (k : v.k = s.k) :
      Buffer.Keeps s v ∧ v.vg.gpr = s.vg.gpr ∧ v.vg.mem = s.vg.mem := by
      have regs := congrArg State.gpr data
      have rd := congrArg State.rd data
      have wr := congrArg State.wr data
      have syms := congrArg State.syms data
      have mxcsr := congrArg State.mxcsr data
      have mem := congrArg State.mem data
      exact ⟨⟨fun x _ => congrFun regs x, rd, wr, syms, lo, k, mxcsr⟩, regs, mem⟩
  cases p
  · obtain ⟨v, _, e, out, data, _, _, lo, k⟩ := WideFeed.sse_feed s st i len slots rows
    exact ⟨v, _, e, out, keep data lo k⟩
  · obtain ⟨v, _, e, out, data, lo, k⟩ := WideFeed.avx_feed s st i len slots rows
    exact ⟨v, _, e, out, keep data lo k⟩

theorem prefix_eq (isSeal : Bool) (c : b.Cursor (64*i) s) (layout : Layout s)
    (frame : b.Frame s kp r0 r1 key aad rest) (fit : 64*(i+count p) ≤ b.len)
    (len : st.length = 16) (ks : b.ks = ksOf st n) (slots : Slots p s.vg st i)
    (rows : Rows p s.vg st i (chacha20.innerBlock^[10])) :
    ∃ u t w, execBlock I (feed p ++ stores p isSeal) s = some (t,w) ∧
      Buffer.Scratch s u ∧ Buffer.Keeps s u ∧
      (∃ x : BitVec (8 * OpenXor.width p), u.vg.mem = s.vg.mem.writeW (spillAt s.vg (disp p)) x) ∧
      Batch.At (b.refresh s u) (64*i) (64*count p) t ∧
      Buffer.Keeps u t ∧ OpenXor.GroupRows p t.vg st (i+count p) := by
  obtain ⟨v, _, e, fed, f, regs, mem⟩ := add len slots rows
  have cv : b.Cursor (64*i) v := ⟨by rw [regs,c.src], by rw [regs,c.dst],
    by rw [regs]; exact c.len, by rw [mem]; exact c.done⟩
  have l := layout.after f.control
  have fv := frame.after c.done cv.done f.control
  have aux (r : XReg) : Buffer.Scratch s (spilled p v r) := by
    refine ⟨f.control.trans (scratch l p r).toControl, ?_⟩
    intro x hx
    rw [← mem]
    exact (scratch l p r).mem x (by rw [regs]; exact hx)
  have eq (r : XReg) : b.refresh s (spilled p v r) = b.refresh v (spilled p v r) := by
    unfold Buffer.refresh
    rw [regs]
  have kept (r : XReg) : Buffer.Keeps s (spilled p v r) :=
    f.trans ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have write (r : XReg) : (spilled p v r).vg.mem =
      s.vg.mem.writeW (spillAt s.vg (disp p)) (OpenXor.data p v.vg r) := by
    rw [← mem, spillAt, ← regs]; rfl
  rw [Nat.mul_add] at fit
  cases p
  · obtain ⟨t, _, run, ht, g, live⟩ := sse_eq isSeal cv l fv fit len ks fed
    exact ⟨_, t, _, execBlock_append_of e run, aux (temp isSeal), kept _,
      ⟨_, write _⟩, by rw [eq]; exact ht, g, live⟩
  · obtain ⟨t, _, run, ht, g, live⟩ := avx_eq cv l fv fit len ks fed
    exact ⟨_, t, _, execBlock_append_of e run, aux .xmm0, kept _,
      ⟨_, write _⟩, by rw [eq]; exact ht, g, live⟩

theorem open_end (c : b.Cursor (64*i) s) (layout : Layout s) (frame : b.Frame s kp r0 r1 key aad rest)
    (fit : 64*(i+count p) ≤ b.len) (left : b.len ≤ 64*(i+count p) + OpenXor.width p * 4)
    (len : st.length = 16) (ks : b.ks = ksOf st n) (slots : Slots p s.vg st i)
    (rows : Rows p s.vg st i (chacha20.innerBlock^[10])) (acc : Acc s (b.accValue false r0 r1 aad)) :
    ∃ t, Runs (.seq (.block (code p false)) (OpenXor.suffix p)) s t ∧ b.Returned false s t key aad rest := by
  obtain ⟨u, v, _, e, h, f, _, atV, g, live⟩ := prefix_eq false c layout frame fit len ks slots rows
  obtain ⟨z, _, move, inv⟩ := OpenTail.after_groups (by cases p <;> decide) atV g live fit left len (n := n) ks
  have a : Acc u ((b.refresh s u).accValue false r0 r1 aad) := by
    rw [Buffer.accValue, Buffer.refresh_ct frame.stack]
    exact f.acc acc
  obtain ⟨t, _, run, ret⟩ := OpenXor.finish_open inv fit (c.done.refresh frame.stack h) (frame.refresh h) a
  exact ⟨t, ⟨_, Exec.seq (Exec.block (execBlock_append_of e move)) run⟩, ret.refresh frame.stack h⟩

private theorem seal_end (h : Buffer.Scratch s u) (f : Buffer.Keeps s u)
    (atT : Batch.At (b.refresh s u) (64*i) (64*count p) t) (g : Buffer.Keeps u t)
    (live : OpenXor.GroupRows p t.vg st (i+count p)) (done : b.Done s.vg.mem (64*i))
    (frame : b.Frame s kp r0 r1 key aad rest) (fit : 64*(i+count p) ≤ b.len)
    (left : b.len ≤ 64*(i+count p) + OpenXor.width p * 4) (len : st.length = 16)
    (ks : b.ks = ksOf st n) (acc : Acc s (SealHash.value b r0 r1 aad (64*i)))
    (mask : 0 < b.len % 16 → SealHash.SavedMask b s) :
    ∃ z, Runs (.seq (.block (advance p true)) (SealHash.suffix p)) t z ∧ b.Returned true s z key aad rest := by
  have a : Acc u (SealHash.value (b.refresh s u) r0 r1 aad (64*i)) := by
    rw [SealHash.value, Buffer.refresh_output frame.stack]
    exact f.acc acc
  obtain ⟨v, _, move, inv⟩ := Seal.after_groups (by cases p <;> decide) atT g live fit left len (n := n) ks a
  obtain ⟨z, _, run, ret⟩ := inv.finish (frame.refresh h) (done.refresh frame.stack h) fit (by omega) (by omega)
    (fun pos => (mask pos).refresh h)
  exact ⟨z, ⟨_, Exec.seq (Exec.block move) run⟩, ret.refresh frame.stack h⟩

theorem seal_avx (c : b.Cursor (64*i) s) (layout : Layout s) (frame : b.Frame s kp r0 r1 key aad rest)
    (fit : 64*i+384 ≤ b.len) (left : b.len ≤ 64*i+512) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (slots : WideFeed.AvxSlots s.vg st i) (rows : WideFeed.eight s.vg st i (chacha20.innerBlock^[10]))
    (acc : Acc s (SealHash.value b r0 r1 aad (64*i))) (mask : 0 < b.len % 16 → SealHash.SavedMask b s) :
    ∃ t, Runs (.seq (.block SealAvx2.tail512RoundsAnd2xhash_2) (SealHash.suffix true)) s t ∧
      b.Returned true s t key aad rest := by
  have le : 64*(i+count true) ≤ b.len := by change 64*(i+6) ≤ _; omega
  obtain ⟨u, v, _, e, h, f, _, atV, g, live⟩ := prefix_eq true c layout frame le len ks slots rows
  obtain ⟨t, run, ret⟩ := seal_end h f atV g live c.done frame le
    (by change b.len ≤ 64*(i+6) + 32*4; omega) len ks acc mask
  obtain ⟨_, move, finish⟩ := run.split
  have first : Runs (.block (feed true ++ stores true true)) s v := ⟨_, Exec.block e⟩
  exact ⟨t, (first.append move).seq finish, ret⟩

def lastSse : Prog I := seqs [.block SealSse.mainRounds_2, .ite .be (.block []) (.block SealSse.mainLoopXor)]

def exitSse : Prog I := seqs [.block SealSse.cmpq192Rbx, .ite .a (.block SealSse.mainRounds_3) (Seal.arms false)]

/-- At most 256 bytes remain. Skipping the fourth full store leaves the
flags of the unsigned comparison live for the signed loop back edge. -/
theorem seal_sse (c : b.Cursor (64*i) s) (layout : Layout s) (frame : b.Frame s kp r0 r1 key aad rest)
    (fit : 64*i+192 < b.len) (left : b.len ≤ 64*i+256) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (slots : WideFeed.SseSlots s.vg st i) (rows : WideFeed.four s.vg st i (chacha20.innerBlock^[10]))
    (acc : Acc s (SealHash.value b r0 r1 aad (64*i))) (mask : 0 < b.len % 16 → SealHash.SavedMask b s) :
    ∃ z t, Runs lastSse s z ∧ I.eval .g z = some false ∧
      Runs (.seq exitSse (SealHash.suffix false)) z t ∧ b.Returned true s t key aad rest := by
  have le : 64*(i+count false) ≤ b.len := by change 64*(i+3) ≤ _; omega
  obtain ⟨u, v, _, e, h, f, _, atV, g, live⟩ := prefix_eq true c layout frame le len ks slots rows
  have rem : (v.vg.gpr .rbx).toNat = b.len - 64*i := atV.len
  let z := OpenTail.test v 256
  let w := OpenTail.test z 192
  have below := Seal.below v 256 (by decide)
  rw [decide_eq_true (by omega)] at below
  have stop : I.eval .g z = some false := by
    have flag := (Cursor.signed (v.vg.gpr .rbx) 256 (by omega) (by decide)).1
    rw [decide_eq_false (by change ¬256 < _; omega)] at flag
    exact congrArg some flag
  have above := OpenTail.compare z 192 (by decide)
  rw [decide_eq_true (by change 192 < (v.vg.gpr .rbx).toNat; omega)] at above
  have atW : Batch.At (b.refresh s u) (64*i) 192 w := ⟨atV.src,atV.dst,atV.len,atV.wr,atV.done⟩
  have keep : Buffer.Keeps u w := g.trans ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have last : OpenXor.GroupRows false w.vg st (i+3) := live
  obtain ⟨t, run, ret⟩ := seal_end (p := false) h f atW keep last c.done frame le
    (by change b.len ≤ 64*(i+3) + 16*4; omega) len ks acc mask
  obtain ⟨_, ⟨_, move⟩, finish⟩ := run.split
  have cmp : execBlock I [.vg (.alu .cmp .rbx (.imm 256))] v = some (z,[]) := rfl
  have cmp' : execBlock I SealSse.cmpq192Rbx z = some (w,[]) := rfl
  exact ⟨z, t, ⟨_, Exec.seq (Exec.block (execBlock_append_of e cmp)) (Exec.iteT below (Exec.block rfl))⟩,
    stop, Runs.seq ⟨_, Exec.seq (Exec.block cmp') (Exec.iteT above move)⟩ finish, ret⟩

end rind.x86_64.chacha20poly1305asm.WideStore

/-- info: 'rind.x86_64.chacha20poly1305asm.WideStore.open_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.WideStore.open_end

/-- info: 'rind.x86_64.chacha20poly1305asm.WideStore.seal_avx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.WideStore.seal_avx

/-- info: 'rind.x86_64.chacha20poly1305asm.WideStore.seal_sse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.WideStore.seal_sse
