module
public import Rind.X86_64.ChaCha20Ssse3Stores

@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.x86_64.chacha20poly1305asm
open Rind.X86_64.ChaCha20Ssse3 hiding rot16

namespace rind.x86_64.chacha20ssse3

set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

def stream (f : Four) (i : Nat) : Quad :=
  ⟨streamRow f i 0, streamRow f i 1, streamRow f i 2, streamRow f i 3⟩

def blockAt (p : Addr) (i : Nat) := p + BitVec.ofNat 64 (64*i)

theorem blockAt_succ (p : Addr) (i : Nat) : blockAt p (i+1) = blockAt p i + 64 := by
  simp only [blockAt, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem Quad.read_write (q : Quad) (mm : Mem) (p : Addr) : Quad.read (q.write mm p) p = q := by
  have skip (k : Addr) (h : Sep 16 k 0) := skip_slot p k 0 h
  simp only [add_zero] at skip
  simp (disch := unfold chacha20poly1305asm.Sep; decide) only [Quad.read, Quad.write, save4,
    skip, skip_slot, readW_writeW_128]

theorem Quad.read_eq {m m' : Mem} {p : Addr} (eq : ∀ i : Addr, i.toNat < 64 → m (p+i) = m' (p+i)) :
    Quad.read m p = Quad.read m' p := by
  have row (d : Addr) (hd : d.toNat ≤ 48) : m.readW (p+d) 128 = m'.readW (p+d) 128 := by
    apply Mem.readW_congr
    intro i hi
    rw [BitVec.add_assoc]
    apply eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have first := row 0 (by decide)
  rw [add_zero] at first
  rw [Quad.read, Quad.read, first, row 16 (by decide), row 32 (by decide), row 48 (by decide)]

/-- The first k blocks have been XORed in place. -/
structure Prefix (m m' : Mem) (p : Addr) (f : Four) (k : Nat) : Prop where
  frame : VG.Frame [⟨p,64*k⟩] m m'
  data : ∀ i < k, Quad.read m' (blockAt p i) = (Quad.read m (blockAt p i)).xor (stream f i)

theorem block_offset (p : Addr) (i : Nat) (hi : i ≤ 4) (d : Addr) (hd : d.toNat < 64) :
    (blockAt p i + d - p).toNat = 64*i + d.toNat := by
  simp only [blockAt, BitVec.add_assoc, add_sub_left, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Prefix.fresh {m m' : Mem} {p : Addr} {f : Four} {k : Nat} (h : Prefix m m' p f k)
    (j : Nat) (hj : k ≤ j) (hk : j ≤ 4) : Quad.read m' (blockAt p j) = Quad.read m (blockAt p j) := by
  apply Quad.read_eq
  intro i hi
  apply h.frame
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  simp only [Region.Contains, block_offset p j hk i hi]
  omega

theorem Prefix.push {m m' : Mem} {p : Addr} {f : Four} {k : Nat} (h : Prefix m m' p f k)
    (hk : k < 4) (q : Quad) (hq : q = (Quad.read m (blockAt p k)).xor (stream f k)) :
    Prefix m (q.write m' (blockAt p k)) p f (k+1) := by
  have fr : VG.Frame [⟨blockAt p k,64⟩] m' (q.write m' (blockAt p k)) := save4_frame _ _ _ _ _ _
  have inside (x : Addr) (hx : (x - blockAt p k).toNat < 64) :
      64*k ≤ (x-p).toNat ∧ (x-p).toNat < 64*(k+1) := by
    have e := block_offset p k (by omega) _ hx
    rw [show blockAt p k + (x - blockAt p k) = x by bv_omega] at e
    omega
  constructor
  · intro x hx
    have ho := hx _ (List.mem_singleton_self _)
    simp only [Region.Contains] at ho
    rw [fr x, h.frame x] <;> intro r hr <;> obtain rfl := List.mem_singleton.mp hr <;>
      simp only [Region.Contains] <;> first | omega | intro he; have := inside x (by omega); omega
  · intro i hi
    by_cases e : i = k
    · subst i; rw [Quad.read_write, hq]
    rw [← h.data i (by omega)]
    apply Quad.read_eq
    intro d hd
    apply fr
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    simp only [Region.Contains]
    intro he
    have := inside (blockAt p i + d) (by omega)
    rw [block_offset p i (by omega) d hd] at this
    omega

structure Site (s : S) (f : Four) (n : Nat) : Prop where
  out : Output s.vg f
  slots : Slots s.vg
  src : s.vg.gpr .rsi = s.vg.gpr .rdi
  write : InRegions s.vg.wr (s.vg.gpr .rdi) n
  sep : Region.Disjoint ⟨s.vg.gpr .rsp,64⟩ ⟨s.vg.gpr .rdi,n⟩

/-- General registers, live keystream rows and the zero flag survive every
store. The two pointer offsets are measured from the beginning of the group. -/
structure Progress (s u : S) (f : Four) (k : Nat) (di si : Addr) : Prop where
  regs : ∀ r, r ≠ .rdi → r ≠ .rsi → u.vg.gpr r = s.vg.gpr r
  dst : u.vg.gpr .rdi = s.vg.gpr .rdi + di
  src : u.vg.gpr .rsi = s.vg.gpr .rdi + si
  rest : others u.vg = others s.vg
  wr : u.vg.wr = s.vg.wr
  lo : u.lo = s.lo
  zf : u.vg.zf = s.vg.zf
  rows : ∀ r v, outputReg f r = some v → u.vg.xmm r = v
  done : Prefix s.vg.mem u.vg.mem (s.vg.gpr .rdi) f k

variable {s u : S} {f : Four} {n k : Nat} {di si : Addr}

theorem Site.start (h : Site s f n) : Progress s s f 0 0 0 :=
  ⟨fun _ _ _ => rfl, by simp, by simp [h.src], rfl,rfl,rfl,rfl,h.out.rows,
    ⟨VG.Frame.refl _ _, fun _ hi => by omega⟩⟩

theorem Progress.put (h : Progress s u f k di si) (q : Quad) :
    Progress s (put u q) f k di si := by
  refine ⟨h.regs,h.dst,h.src,h.rest,h.wr,h.lo,h.zf,?_,h.done⟩
  intro r v hr
  have := h.rows r v hr
  cases r <;> first | exact this | contradiction

theorem Progress.output (h : Progress s u f k di si) (a : Site s f n) (hn : 64*k ≤ n) :
    Output u.vg f := by
  refine ⟨h.rows, ?_⟩
  intro i hi
  rw [h.regs .rsp (by decide) (by decide), ← a.out.first i hi]
  apply Mem.readW_congr
  intro j hj
  apply h.done.frame
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  apply (a.sep.sub_right (Region.sub_prefix hn)) _
  simp only [Region.Contains, BitVec.add_assoc, add_sub_left, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Progress.writable (h : Progress s u f k di si) (a : Site s f n)
    {w : Nat} (hn : 64*k+w ≤ n) :
    InRegions u.vg.wr (blockAt (s.vg.gpr .rdi) k) w := by
  rw [h.wr]
  exact in_sub a.write _ (by rw [BitVec.toNat_ofNat]; have := Nat.mod_le (64*k) (2^64); omega)

def mixed (s : S) (f : Four) (i : Nat) :=
  (Quad.read s.vg.mem (blockAt (s.vg.gpr .rdi) i)).xor (stream f i)

theorem Progress.store (h : Progress s u f k di si) (hk : k < 4) (hq : scratch u = mixed s f k) :
    Progress s (written u (blockAt (s.vg.gpr .rdi) k)) f (k+1) di si :=
  ⟨h.regs,h.dst,h.src,h.rest,h.wr,h.lo,h.zf,h.rows,h.done.push hk _ hq⟩

theorem Progress.moveSrc (h : Progress s u f k di si) :
    Progress s (moved u .rsi 128) f k di (si+128) := by
  refine ⟨?_,h.dst,?_,h.rest,h.wr,h.lo,h.zf,h.rows,h.done⟩
  · intro r hd hs; simp only [moved,gpr_setReg,hs,↓reduceIte,h.regs r hd hs]
  · simp only [moved,gpr_setReg,↓reduceIte,h.src,BitVec.add_assoc]

theorem Progress.moveDst (h : Progress s u f k di si) :
    Progress s (moved u .rdi 128) f k (di+128) si := by
  refine ⟨?_,?_,h.src,h.rest,h.wr,h.lo,h.zf,h.rows,h.done⟩
  · intro r hd hs; simp only [moved,gpr_setReg,hd,↓reduceIte,h.regs r hd hs]
  · simp only [moved,gpr_setReg,↓reduceIte,h.dst,BitVec.add_assoc]

theorem Progress.slots (h : Progress s u f k di si) (a : Site s f n) : Slots u.vg := by
  have rd : u.vg.rd = s.vg.rd := congrArg (fun x => x.2.2.2.2.2.1) h.rest
  constructor <;> rw [h.regs .rsp (by decide) (by decide)]
  · rw [h.regs .rcx (by decide) (by decide), a.slots.base]
  · exact a.slots.aligned
  · rw [rd, h.wr]; exact a.slots.read
  · rw [h.wr]; exact a.slots.write

structure Layout (f : Four) (i : Nat) (b c d : XReg) : Prop where
  bRow : outputReg f b = some (streamRow f i 1)
  cRow : outputReg f c = some (streamRow f i 2)
  dRow : outputReg f d = some (streamRow f i 3)

theorem Layout.keep {i : Nat} {b c d : XReg} (l : Layout f i b c d) :
    b ≠ .xmm6 ∧ (c ≠ .xmm6 ∧ c ≠ .xmm11) ∧ (d ≠ .xmm6 ∧ d ≠ .xmm11 ∧ d ≠ .xmm2) := by
  obtain ⟨hb,hc,hd⟩ := l
  repeat' first | constructor | intro e; subst_vars; contradiction

def slot (i : Nat) := Int.ofNat (16*i)

theorem Progress.mix (h : Progress s u f k di si) (a : Site s f n) (hk : k < 4)
    (hn : 64*k ≤ n) (q : scratch u = Quad.read s.vg.mem (blockAt (s.vg.gpr .rdi) k))
    (b c d : XReg) (l : Layout f k b c d) :
    ∃ v, Steps (xorBlock (slot k) b c d) u v ∧ Progress s v f k di si ∧ scratch v = mixed s f k := by
  have hs := h.slots a
  have ho := h.output a hn
  obtain ⟨hb,hc,hd⟩ := l.keep
  have off : BitVec.ofInt 64 (slot k) = BitVec.ofNat 64 (16*k) := by interval_cases k <;> rfl
  have eq : sources u.vg (slot k) b c d = stream f k := by
    rw [sources, off, ho.first k hk, ho.rows _ _ l.bRow, ho.rows _ _ l.cRow, ho.rows _ _ l.dRow]
    rfl
  have lo : (BitVec.ofInt 64 (slot k)).toNat ≤ 304 := by rw [off, BitVec.toNat_ofNat]; omega
  have al : (BitVec.ofInt 64 (slot k)).toNat % 16 = 0 := by rw [off, BitVec.toNat_ofNat]; omega
  exact ⟨_, xor_run u _ b c d hb hc hd (hs.aligned _ al) (hs.read _ lo), h.put _,
    by rw [scratch_put, q, eq]; rfl⟩

theorem first_run (a : Site s f n) (hn : 64 ≤ n) :
    ∃ u, Steps first s u ∧ Progress s u f 0 0 0 ∧ scratch u = mixed s f 0 := by
  have hw := in_sub a.write 0 (k := 64) (by simpa)
  rw [add_zero] at hw
  have hl := loads_run s _ a.src hw
  obtain ⟨u,hx,hp,hq⟩ := (a.start.put (Quad.read s.vg.mem (s.vg.gpr .rdi))).mix a (by decide)
    (by omega) (by simp [scratch_put,blockAt]) .xmm12 .xmm4 .xmm0 ⟨rfl,rfl,rfl⟩
  exact ⟨u, hl.append hx, hp, hq⟩

/-- The store and neighboring load overlap in instruction order only. -/
theorem Progress.exchange (h : Progress s u f k di si) (a : Site s f n) (hk : k < 3)
    (hn : 64*k+128 ≤ n) (hq : scratch u = mixed s f k)
    (odd : Bool) (hd : BitVec.ofNat 64 (64*k) = di + if odd then 64 else 0)
    (hs : si = di + if odd then 128 else 0) :
    ∃ v, Steps (exchange odd) u v ∧ Progress s v f (k+1) (if odd then di+128 else di) si ∧
      scratch v = Quad.read s.vg.mem (blockAt (s.vg.gpr .rdi) (k+1)) := by
  have he := exchange_run u odd (blockAt (s.vg.gpr .rdi) k)
    (by rw [h.dst, BitVec.add_assoc, blockAt, hd]) (by rw [h.src,h.dst,BitVec.add_assoc,hs])
    (h.writable a hn)
  have hv := (h.store (by omega) hq).put (Quad.read u.vg.mem (blockAt (s.vg.gpr .rdi) k + 64))
  refine ⟨_,he,?_,?_⟩
  · cases odd
    · exact hv
    · exact hv.moveDst
  · have fresh := h.done.fresh (k+1) (by omega) (by omega)
    rw [blockAt_succ] at fresh ⊢
    cases odd <;> exact fresh

theorem second_run (a : Site s f n) (hn : 128 ≤ n) (more : Bool) :
    ∃ u, Steps (second more) s u ∧ Progress s u f 1 0 (if more then 128 else 0) ∧
      scratch u = mixed s f 1 := by
  obtain ⟨v,hr,hp,hq⟩ := first_run a (by omega)
  obtain ⟨w,he,hw,eq⟩ := hp.exchange a (by decide) hn hq false rfl rfl
  have next : ∃ z, Steps (nextBlock more) v z ∧ Progress s z f 1 0 (if more then 128 else 0) ∧
      scratch z = Quad.read s.vg.mem (blockAt (s.vg.gpr .rdi) 1) := by
    cases more
    · exact ⟨w,he,hw,eq⟩
    · exact ⟨_,he.append (advance_run w .rsi (by decide)),hw.moveSrc,eq⟩
  obtain ⟨z,hz,hs,hq⟩ := next
  obtain ⟨u,hx,hp,hq⟩ := hs.mix a (by decide) (by omega) hq .xmm13 .xmm5 .xmm1 ⟨rfl,rfl,rfl⟩
  exact ⟨u,(hr.append hz).append hx,hp,hq⟩

theorem third_run (a : Site s f n) (hn : 192 ≤ n) :
    ∃ u, Steps third s u ∧ Progress s u f 2 128 128 ∧ scratch u = mixed s f 2 := by
  obtain ⟨v,hr,hp,hq⟩ := second_run a (by omega) true
  obtain ⟨w,he,hw,eq⟩ := hp.exchange a (by decide) hn hq true rfl rfl
  obtain ⟨u,hx,hp,hq⟩ := hw.mix a (by decide) (by omega) eq .xmm10 .xmm14 .xmm8 ⟨rfl,rfl,rfl⟩
  exact ⟨u,(hr.append he).append hx,hp,hq⟩

theorem Progress.last (h : Progress s u f k di si) (a : Site s f n) (hk : k < 4)
    (hn : 64*k+64 ≤ n) (hq : scratch u = mixed s f k)
    (off : Int) (ho : off = 0 ∨ off = 64) (hd : di + BitVec.ofInt 64 off = BitVec.ofNat 64 (64*k)) :
    ∃ v, Steps (writeBlock off) u v ∧ Progress s v f (k+1) di si :=
  ⟨_, stores_run u _ off ho (by rw [h.dst,BitVec.add_assoc,hd]; rfl) (h.writable a hn), h.store hk hq⟩

theorem full_stores (a : Site s f n) (hn : 256 ≤ n) :
    ∃ v, Steps (third ++ nextBlock true ++ xorBlock 48 .xmm15 .xmm9 .xmm3 ++ writeBlock 64 ++
        [advance .rdi 128]) s v ∧ Progress s v f 4 256 256 := by
  obtain ⟨v,hr,hp,hq⟩ := third_run a (by omega)
  obtain ⟨w,he,hw,eq⟩ := hp.exchange a (by decide) hn hq false rfl rfl
  obtain ⟨x,hx,hp,hq⟩ := hw.moveSrc.mix a (by decide) (by omega) eq .xmm15 .xmm9 .xmm3 ⟨rfl,rfl,rfl⟩
  obtain ⟨y,hy,hp⟩ := hp.last a (by decide) hn hq 64 (by decide) rfl
  exact ⟨_, (((hr.append (he.append (advance_run w .rsi (by decide)))).append hx).append hy).append
    (advance_run y .rdi (by decide)), hp.moveDst⟩


end rind.x86_64.chacha20ssse3

/-- info: 'rind.x86_64.chacha20ssse3.full_stores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20ssse3.full_stores
