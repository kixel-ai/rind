module
public import Rind.NistGroup
public import Rind.Pratt
public import Mathlib.NumberTheory.LucasLehmer
@[expose] public section

/-!
# P-521's group

P-521's field prime is a Mersenne prime, by the Lucas–Lehmer test, its group
order is prime, by a Pratt certificate over the primes HOL Light's `PRIME_N521`
lists, and n·G is infinity, so G and its multiples by [1, n) have order n. `Rind.NistGroup` then gives
`p521Add` as Mathlib's group law.
-/

namespace rind.spec

namespace p521Prime

theorem prime_1458105463 : Nat.Prime 1458105463 :=
  prime_of_lucas 3 [(2, 1), (3, 5), (11, 1), (311, 1), (877, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_186406729 : Nat.Prime 186406729 :=
  prime_of_lucas 7 [(2, 3), (3, 1), (61, 1), (157, 1), (811, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_88599952463812275001 : Nat.Prime 88599952463812275001 :=
  prime_of_lucas 11 [(2, 3), (3, 1), (5, 5), (19, 1), (281, 1), (1187, 1), (186406729, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_186406729, trivial⟩

theorem prime_1647781915921980690468599 : Nat.Prime 1647781915921980690468599 :=
  prime_of_lucas 13 [(2, 1), (17, 1), (547, 1), (88599952463812275001, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_88599952463812275001, trivial⟩

theorem prime_10924559 : Nat.Prime 10924559 :=
  prime_of_lucas 7 [(2, 1), (59, 1), (92581, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_3473195323567808068309 : Nat.Prime 3473195323567808068309 :=
  prime_of_lucas 2 [(2, 2), (3, 2), (13, 1), (19, 1), (59, 1), (9227, 1), (65677, 1), (10924559, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_10924559, trivial⟩

theorem prime_144471089338257942164514676806340723 : Nat.Prime 144471089338257942164514676806340723 :=
  prime_of_lucas 11 [(2, 1), (3, 2), (11, 1), (109, 1), (14461, 1), (133279, 1), (3473195323567808068309, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_3473195323567808068309, trivial⟩

theorem prime_10577321 : Nat.Prime 10577321 :=
  prime_of_lucas 17 [(2, 3), (5, 1), (13, 1), (20341, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_101785224689 : Nat.Prime 101785224689 :=
  prime_of_lucas 3 [(2, 4), (7, 1), (131, 1), (6937379, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_43800962361397 : Nat.Prime 43800962361397 :=
  prime_of_lucas 6 [(2, 2), (3, 1), (41, 1), (10861, 1), (8196883, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_19353437 : Nat.Prime 19353437 :=
  prime_of_lucas 2 [(2, 2), (277, 1), (17467, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_60018716061994831 : Nat.Prime 60018716061994831 :=
  prime_of_lucas 7 [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (777241, 1), (19353437, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_19353437, trivial⟩

theorem prime_4239602065187190872179 : Nat.Prime 4239602065187190872179 :=
  prime_of_lucas 2 [(2, 1), (3, 1), (61, 1), (193, 1), (60018716061994831, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_60018716061994831, trivial⟩

theorem prime_7427946019382605513260578233234962521 : Nat.Prime 7427946019382605513260578233234962521 :=
  prime_of_lucas 3 [(2, 3), (5, 1), (43800962361397, 1), (4239602065187190872179, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_43800962361397, prime_4239602065187190872179, trivial⟩

theorem prime_15994076126984618329123851002118749004583184815459808099 : Nat.Prime 15994076126984618329123851002118749004583184815459808099 :=
  prime_of_lucas 2 [(2, 1), (10577321, 1), (101785224689, 1), (7427946019382605513260578233234962521, 1)]
    (by decide +kernel)
    ⟨by norm_num, prime_10577321, prime_101785224689, prime_7427946019382605513260578233234962521, trivial⟩

theorem prime_3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511 : Nat.Prime 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511 :=
  prime_of_lucas 19 [(2, 1), (5, 1), (19, 1), (263, 1), (5449, 1), (15601, 1), (370471, 1), (144471089338257942164514676806340723, 1), (15994076126984618329123851002118749004583184815459808099, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_144471089338257942164514676806340723, prime_15994076126984618329123851002118749004583184815459808099, trivial⟩

theorem prime_3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943 : Nat.Prime 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943 :=
  prime_of_lucas 3 [(2, 1), (3, 2), (11, 1), (31, 1), (161969, 1), (3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511, trivial⟩

theorem prime_n521 : Nat.Prime n521 :=
  prime_of_lucas 3 [(2, 3), (7, 1), (11, 1), (1283, 1), (1458105463, 1), (1647781915921980690468599, 1), (3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_1458105463, prime_1647781915921980690468599, prime_3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943, trivial⟩

end p521Prime

/-- `PRIME_P521`: 2⁵²¹ - 1 passes the Lucas–Lehmer test, which Mathlib's
`norm_num` extension runs. -/
theorem p521_prime : Nat.Prime p521 := by
  rw [show p521 = mersenne 521 by unfold mersenne p521; decide +kernel]
  exact lucas_lehmer_sufficiency _ (by norm_num) (by norm_num)

/-- `PRIME_N521`. -/
theorem n521_prime : Nat.Prime n521 := p521Prime.prime_n521

instance : Fact (Nat.Prime p521) := ⟨p521_prime⟩

instance : Fact (3 < p521) := ⟨by simp [p521]⟩

instance : Fact (Nat.Prime n521) := ⟨n521_prime⟩

/-- P-521's curve over `ZMod p521`. -/
abbrev p521Curve := nist.curve p521 b521

theorem b521_ne_two : (b521 + 2) % p521 ≠ 0 ∧ (b521 + (p521 - 2)) % p521 ≠ 0 := by
  simp only [b521, p521]; decide

theorem p521OnCurve_G : p521OnCurve p521G := by
  simp only [p521OnCurve, nist.OnCurve, p521G, p521, b521]; decide

-- Split the 520 bits after the leading one into eight equal checks. Each boundary is a kernel-checked equality,
-- so the reductions for earlier inversions can be released.
open nist in
private def segment (G : ℕ × ℕ) (start : nist.Point) : ℕ → ℕ → nist.Point
  | 0, _ => start
  | steps + 1, k =>
    if k = 1 then some G
    else match segment G start steps (k / 2) with
      | none => none
      | some Q =>
        let D := addEuclid p521 Q Q
        if addOk p521 Q Q D then
          if k % 2 = 0 then some D
          else
            let S := addEuclid p521 D G
            if addOk p521 D G S then some S else none
        else none

private theorem segment_eq (G : ℕ × ℕ) (fuel steps k : ℕ) (start : nist.Point)
    {prior : ℕ} (h : nist.mulCheck p521 G fuel prior = start) (hk : k / 2 ^ steps = prior) :
    nist.mulCheck p521 G (fuel + steps) k = segment G start steps k := by
  subst prior
  induction steps generalizing k with
  | zero => simpa [segment] using h
  | succ steps ih =>
    rw [Nat.add_succ, nist.mulCheck, segment, ih (k / 2) (by rwa [Nat.div_div_eq_div_mul, ← pow_succ'])]
    rfl

private abbrev generator := p521G.get (by decide)

private theorem check1 :
    nist.mulCheck p521 generator 66 ((n521 - 1) / 2 ^ 455) =
    some (0x162af8f86c2e4cf34466d323117bc52eed02e87dc2da882b2bd464115a0a09d4e0df1275ff3a8f15c937d68cef40950b984a5e5ad718c25f8035c460d8a0ef5fdeb,
      0x9565b932f8dbd384b2e2937601b6b4cd1cb015bc1a6c326ffefdcbb71043a0e1438504cfc3dbb12e3169a391d1e67071ff08815568af9292492c6818f4cd404f18) := by
  decide +kernel

private theorem check2 :
    nist.mulCheck p521 generator 131 ((n521 - 1) / 2 ^ 390) =
    some (0x153aeb3561f8398cf486164b8f83b470b2f9f98a6657b9263f02c572ad0e827cb9f600a50810d29a1d20750ea643702f39a0e32cded6d3f4e6366e83b8f9ba887a8,
      0xe79698f46d314da123d14b2003802e860359dd4dcb8b1847003127fd63cde578ae66ee3332c6e094efec9fcd3b9d387929da8268e204aca3fa072c5cf9de0784a6) := by
  exact (segment_eq generator 66 65 ((n521 - 1) / 2 ^ 390) _ check1 (by decide +kernel)).trans (by decide +kernel)

private theorem check3 :
    nist.mulCheck p521 generator 196 ((n521 - 1) / 2 ^ 325) =
    some (0x146cd7f8b17f45a74f250bbace2c598dcd69df269a6ae07973a5df7e3ef9e8d5371798b2806b71c0beb5908f5510fcacabbd7ee99f8c931fbb76ffda213bd6eaf01,
      0x198f096a6f735f3255048bf65db4269fb415b8f46aa54b605319109b3ea9f8ce46495bfe2d6c6a6edeab21f3d5354d9a28c3b852860d4a203ec5539eab08222b3e8) := by
  exact (segment_eq generator 131 65 ((n521 - 1) / 2 ^ 325) _ check2 (by decide +kernel)).trans (by decide +kernel)

private theorem check4 :
    nist.mulCheck p521 generator 261 ((n521 - 1) / 2 ^ 260) =
    some (0x34e5d3cda18de1eb0f90927eab98887aee9e89ad295803e4729bcadf71ca232f6649598fb241581eb2886037162c0dec5dce1cb4406d84604cff7f7baa78c6a53e,
      0x14d1afe4b31659901c0a840d06fd3110b61ed8466ba6677e62f8498b848833d47048b733e018f0bfd22549636ae5a7aa6871e9e4836054826bbb9612430019a62f2) := by
  exact (segment_eq generator 196 65 ((n521 - 1) / 2 ^ 260) _ check3 (by decide +kernel)).trans (by decide +kernel)

private theorem check5 :
    nist.mulCheck p521 generator 326 ((n521 - 1) / 2 ^ 195) =
    some (0x9c0b7c04d063167dcfc744013d77038c168ef930a82c621f747f8c9249bc60de59e5ef975b761e6eda5a3fccdf2d21ac497497b6e7c2018a085e9da1e490120245,
      0x1c6335b9f68ca70ce4ba1415081337ef4a1ab606343d92310f2108968924e4fa4d253e527a454d94656547122ad09254e091669ac3dcbbddec78e40b25173ccb836) := by
  exact (segment_eq generator 261 65 ((n521 - 1) / 2 ^ 195) _ check4 (by decide +kernel)).trans (by decide +kernel)

private theorem check6 :
    nist.mulCheck p521 generator 391 ((n521 - 1) / 2 ^ 130) =
    some (0x162fc43ba5c45c3d29a9de38e2c3a0c1b054dbe3b38e4eb4e948897733b78260569a86f20281a38a6aa4f0e3cfd1bdffde28190272a34e8b1634fce69168f29da05,
      0x267d5667eaff5076529cb6a94108cbd582bbc83c5d165f431bfdadd64b3d10f20b4f913d0e1d643790fc3af2eb967f5b49fc14a1ea32a8d4561b2e38777afb452f) := by
  exact (segment_eq generator 326 65 ((n521 - 1) / 2 ^ 130) _ check5 (by decide +kernel)).trans (by decide +kernel)

private theorem check7 :
    nist.mulCheck p521 generator 456 ((n521 - 1) / 2 ^ 65) =
    some (0x349d4d409dd0476de362c1f0b48d2d32b477dadee9a1bc6f25ea8fe83693ca15ab184195e42a258cb2fc50e886d286beeb4c64dfdece36a58992de4cd5a5a352a3,
      0xe2e79c0a0c3c96e5c90d093940ef9da468303a6e39572af65d6e9ab20f70f3fe95cb659dc627c8c1546b3fb8c028164a55d48b520030799b2238081c101149aa65) := by
  exact (segment_eq generator 391 65 ((n521 - 1) / 2 ^ 65) _ check6 (by decide +kernel)).trans (by decide +kernel)

private theorem check8 :
    nist.mulCheck p521 generator 521 ((n521 - 1) / 2 ^ 0) =
    nist.neg p521 p521G := by
  exact (segment_eq generator 456 65 ((n521 - 1) / 2 ^ 0) _ check7 (by decide +kernel)).trans (by decide +kernel)

/-- n·G is infinity: the kernel computes (n - 1)·G and finds -G. -/
theorem p521_fromM_G : ∃ X : p521Curve.Point, nist.fromM X = p521G ∧ X ≠ 0 ∧ n521 • X = 0 :=
  nist.fromM_G b521_ne_two.1 b521_ne_two.2 (by simp [n521]) p521OnCurve_G (fuel := 521)
    check8

/-- A multiple of G by a scalar in [1, n) has order n, as G does. -/
theorem p521_g_mult_order (d : Nat) (hd0 : 0 < d) (hd : d < n521) :
    nist.OrderOf p521 n521 (p521Pow p521G d) := by
  obtain ⟨X, hX, hX0, hn⟩ := p521_fromM_G
  rw [← hX]
  exact nist.mult_order X hX0 hn d hd0 hd

/-- A multiple of G by a scalar in [1, n) is a finite point of the curve. -/
theorem p521_g_mult (k : Nat) (hk0 : 0 < k) (hk : k < n521) :
    ∃ x y, p521Pow p521G k = some (x, y) ∧ p521OnCurve (some (x, y)) := by
  obtain ⟨X, hX, hX0, hn⟩ := p521_fromM_G
  rw [← hX]
  exact nist.mult_finite X hX0 hn k hk0 hk

end rind.spec
