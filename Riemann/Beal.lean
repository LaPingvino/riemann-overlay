/-
# Beal's conjecture: the statement, its coprime form, and what follows from Fermat (`SESSION 454`)

**Beal's conjecture.** If `A^x + B^y = C^z` with `A, B, C, x, y, z` positive integers and `x, y, z > 2`,
then `A`, `B`, `C` have a common prime factor. It is open, with a prize from the AMS
[RECALL, UNVERIFIED on the amount and terms]. It is not a consequence of RH or GRH, and no tree in
`trees.json` states it; it sits here beside the toolkit (`TOOLKIT.md` §1.6), not in the headline cone.

**In this file**, each with the standard three axioms (`audit/PrintAxioms.lean`):
* `BealConjecture`, `BealFor x y z`: the statement, and the statement at fixed exponents.
* `bealFor_iff_coprime`: the conjecture is equivalent to `A^x + B^y ≠ C^z` whenever `gcd(A, B) = 1`
  (a prime dividing `A` and `B` divides `C^z`, hence `C`).
* `bealFor_iff_fermat`: at equal exponents `(n, n, n)` it is Fermat's Last Theorem for `n`
  (Mathlib's coprime reduction `fermatLastTheoremWith_of_fermatLastTheoremWith_coprime`).
* `fermatLastTheorem_of_beal`: Beal implies Fermat's Last Theorem.
* `bealFor_of_dvd`: the signatures `(n, n, n)` with `3 ∣ n` or
  `4 ∣ n` hold outright, from Mathlib's `fermatLastTheoremThree` and `fermatLastTheoremFour`.
* `polynomial_beal`: **the polynomial analogue holds**. Over a field, with exponents `≥ 3` that are
  nonzero in the field, coprime nonzero `a, b` with `a^x + b^y = c^z` are constants. It is a
  corollary of Mathlib's `Polynomial.flt_catalan` (Mason–Stothers and descent).
-/
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Polynomial

namespace Riemann.Beal

/-- Beal's conjecture at fixed exponents `(x, y, z)`. -/
def BealFor (x y z : ℕ) : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → A ^ x + B ^ y = C ^ z →
    ∃ p : ℕ, p.Prime ∧ p ∣ A ∧ p ∣ B ∧ p ∣ C

/-- **Beal's conjecture.** -/
def BealConjecture : Prop :=
  ∀ x y z : ℕ, 2 < x → 2 < y → 2 < z → BealFor x y z

/-- **The coprime form**: at positive exponents, `BealFor x y z` is equivalent to `A^x + B^y ≠ C^z`
for all positive `A, B, C` with `A` and `B` coprime. -/
theorem bealFor_iff_coprime {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) :
    BealFor x y z ↔ ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → A.Coprime B → A ^ x + B ^ y ≠ C ^ z := by
  constructor
  · intro h A B C hA hB hC hcop heq
    obtain ⟨p, hp, hpA, hpB, -⟩ := h A B C hA hB hC heq
    refine hp.one_lt.ne' (Nat.dvd_one.mp ?_)
    rw [← hcop.gcd_eq_one]
    refine Nat.dvd_gcd hpA hpB
  · intro h A B C hA hB hC heq
    by_cases hcop : A.Coprime B
    · refine absurd heq (h A B C hA hB hC hcop)
    · set p := (A.gcd B).minFac
      have hp : p.Prime := Nat.minFac_prime hcop
      have hpA : p ∣ A := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left A B)
      have hpB : p ∣ B := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right A B)
      have hpC : p ∣ C ^ z := by
        rw [← heq]
        refine dvd_add (dvd_pow hpA hx.ne') (dvd_pow hpB hy.ne')
      refine ⟨p, hp, hpA, hpB, hp.dvd_of_dvd_pow hpC⟩

/-- **At equal exponents Beal is Fermat**: `BealFor n n n ↔ FermatLastTheoremFor n`. -/
theorem bealFor_iff_fermat {n : ℕ} : BealFor n n n ↔ FermatLastTheoremFor n := by
  classical
  constructor
  · intro h
    refine fermatLastTheoremWith_of_fermatLastTheoremWith_coprime fun a b c ha hb hc hg heq => ?_
    obtain ⟨p, hp, hpa, hpb, hpc⟩ :=
      h a b c (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hc) heq
    have hd : p ∣ ({a, b, c} : Finset ℕ).gcd id := by
      refine Finset.dvd_gcd fun i hi => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · refine hpa
      · refine hpb
      · refine hpc
    rw [hg] at hd
    refine hp.one_lt.ne' (Nat.dvd_one.mp hd)
  · intro h A B C hA hB hC heq
    refine absurd heq (h A B C hA.ne' hB.ne' hC.ne')

/-- **Beal implies Fermat's Last Theorem.** -/
theorem fermatLastTheorem_of_beal (h : BealConjecture) : FermatLastTheorem := fun n hn =>
  bealFor_iff_fermat.1 (h n n n hn hn hn)

/-- The signatures `(n, n, n)` with `3 ∣ n` or `4 ∣ n` hold, from Mathlib's `fermatLastTheoremThree`
and `fermatLastTheoremFour`. -/
theorem bealFor_of_dvd {n : ℕ} (hn : 3 ∣ n ∨ 4 ∣ n) : BealFor n n n := by
  refine bealFor_iff_fermat.2 ?_
  rcases hn with h | h
  · refine fermatLastTheoremThree.mono h
  · refine fermatLastTheoremFour.mono h

open Polynomial in
/-- **Beal for polynomials**: over a field `k`, if `x, y, z ≥ 3` are nonzero in `k` and `a, b, c` are
nonzero polynomials with `a, b` coprime and `a^x + b^y = c^z`, then `a`, `b`, `c` are constants. -/
theorem polynomial_beal {k : Type*} [Field k] {x y z : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    (chx : (x : k) ≠ 0) (chy : (y : k) ≠ 0) (chz : (z : k) ≠ 0)
    {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b)
    (heq : a ^ x + b ^ y = c ^ z) :
    a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0 := by
  have h1 : 3 * (y * z) ≤ x * y * z := by
    rw [mul_assoc]; refine Nat.mul_le_mul_right _ hx
  have h2 : 3 * (z * x) ≤ x * y * z := by
    rw [show x * y * z = y * (z * x) by ring]; refine Nat.mul_le_mul_right _ hy
  have h3 : 3 * (x * y) ≤ x * y * z := by
    rw [mul_comm (x * y) z]; refine Nat.mul_le_mul_right _ hz
  have hineq : y * z + z * x + x * y ≤ x * y * z := by omega
  refine Polynomial.flt_catalan (by omega) (by omega) (by omega) hineq chx chy chz ha hb hc hab
    one_ne_zero one_ne_zero (neg_ne_zero.2 one_ne_zero) ?_
  simp only [map_one, one_mul, map_neg, neg_mul, heq, add_neg_cancel]

/-! ## abc reduces Beal to a bounded search

OpenAI's release of 2026-12-11 states the abc conjecture as proved, in Lean
(`OAI/NumberTheory/ABC`, comparator statements `ComparatorChallenges/ClassicalABC.lean` and
`EffectiveABC.lean`, github.com/openai/math at `0a7d702b`, Apache-2.0). Their pin differs from this
repository's, so their statements enter here as verbatim `Prop`s, as ERH did (`Trees.lean`).
That proof has not been built here.

The reduction is classical: for a coprime solution with `x, y, z ≥ 3`, not all `3`,
`1/x + 1/y + 1/z ≤ 11/12`, so `rad(A^x B^y C^z) ≤ ABC < (C^z)^{11/12}` (`prod_pow_twelve_lt`), and
abc at `ε = 1/22` gives `C^z ≤ K^24` (`le_pow_24_of_abc_at`). The case `(3, 3, 3)` is Fermat for 3.
-/

/-- OpenAI `OAI.NumberTheory.ABC.radical`, verbatim. -/
def oaiRadical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- OpenAI `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` (`ClassicalABC.lean`), verbatim as
a `Prop`. -/
def OaiABC : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∃ K : ℝ,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (oaiRadical (a * b * c) : ℝ) ^ (1 + ε)

namespace Effective

/-- OpenAI `Effective.eta`, verbatim. -/
noncomputable def eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)
/-- OpenAI `Effective.wittLength`, verbatim. -/
noncomputable def wittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊
/-- OpenAI `Effective.digitCount`, verbatim. -/
noncomputable def digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)
/-- OpenAI `Effective.heightThreshold`, verbatim. -/
noncomputable def heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)
/-- OpenAI `Effective.cutoff`, verbatim. -/
noncomputable def cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)

/-- OpenAI `OAI.NumberTheory.ABC.Effective.explicit_abc_bound` (`EffectiveABC.lean`), verbatim as a `Prop`. -/
def OaiExplicitABC : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ (a b c : ℕ), 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ (cutoff δ : ℝ) * (oaiRadical (a * b * c) : ℝ) ^ (1 + δ)

end Effective

/-- A coprime solution is pairwise coprime. -/
theorem coprime_right_of_sum {A B C x y z : ℕ} (hAB : A.Coprime B)
    (heq : A ^ x + B ^ y = C ^ z) (hx : 0 < x) (hz : 0 < z) : A.Coprime C := by
  refine Nat.coprime_of_dvd fun p hp hpA hpC => ?_
  have hpAx : p ∣ A ^ x := dvd_pow hpA hx.ne'
  have hpCz : p ∣ C ^ z := dvd_pow hpC hz.ne'
  rw [← heq] at hpCz
  have hpB : p ∣ B := hp.dvd_of_dvd_pow ((Nat.dvd_add_right hpAx).1 hpCz)
  refine hp.one_lt.ne' (Nat.dvd_one.mp ?_)
  rw [← hAB.gcd_eq_one]
  refine Nat.dvd_gcd hpA hpB

/-- The radical of `A^x B^y C^z` is at most `ABC`. -/
theorem oaiRadical_le {A B C x y z : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    oaiRadical (A ^ x * B ^ y * C ^ z) ≤ A * B * C := by
  have hfac : (A ^ x * B ^ y * C ^ z).primeFactors = (A * B * C).primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity), Nat.primeFactors_pow _ hx.ne',
      Nat.primeFactors_pow _ hy.ne', Nat.primeFactors_pow _ hz.ne',
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity)]
  unfold oaiRadical
  rw [hfac]
  refine Nat.le_of_dvd (by positivity) ?_
  simpa using Nat.prod_primeFactors_dvd (A * B * C)

/-- Exponents `≥ 3`, not all `3`: `12 (xy + yz + zx) ≤ 11 xyz`, that is `1/x + 1/y + 1/z ≤ 11/12`. -/
theorem exponent_ineq {x y z : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    (h333 : ¬ (x = 3 ∧ y = 3 ∧ z = 3)) :
    12 * (x * y + y * z + z * x) ≤ 11 * (x * y * z) := by
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 3 := ⟨x - 3, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = b + 3 := ⟨y - 3, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, z = c + 3 := ⟨z - 3, by omega⟩
  have h1 : 1 ≤ a + b + c := by omega
  nlinarith [Nat.zero_le (a * b * c), Nat.zero_le (a * b), Nat.zero_le (b * c),
    Nat.zero_le (c * a)]

/-- For a solution with exponents `≥ 3`, not all `3`: `(ABC)^12 < (C^z)^11`. -/
theorem prod_pow_twelve_lt {A B C x y z : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z) (h333 : ¬ (x = 3 ∧ y = 3 ∧ z = 3))
    (heq : A ^ x + B ^ y = C ^ z) :
    (A * B * C) ^ 12 < (C ^ z) ^ 11 := by
  set c := C ^ z with hc
  have hAx : A ^ x < c := by
    have : 0 < B ^ y := by positivity
    omega
  have hBy : B ^ y ≤ c := by omega
  have hc1 : 1 ≤ c := by
    have : 0 < A ^ x := by positivity
    omega
  have hn : x * y * z ≠ 0 := by positivity
  rw [← Nat.pow_lt_pow_iff_left hn]
  have eA : A ^ (x * y * z) < c ^ (y * z) := by
    rw [mul_assoc, pow_mul]; refine Nat.pow_lt_pow_left hAx (by positivity)
  have eB : B ^ (x * y * z) ≤ c ^ (z * x) := by
    rw [show x * y * z = y * (z * x) by ring, pow_mul]; refine Nat.pow_le_pow_left hBy _
  have eC : C ^ (x * y * z) = c ^ (x * y) := by
    rw [hc, ← pow_mul, show x * y * z = z * (x * y) by ring]
  have hprod : (A * B * C) ^ (x * y * z) < c ^ (x * y + y * z + z * x) := by
    rw [mul_pow, mul_pow, eC, show x * y + y * z + z * x = y * z + z * x + x * y by ring,
      pow_add, pow_add]
    have hCpos : 0 < c ^ (x * y) := by positivity
    have hBpos : 0 < B ^ (x * y * z) := by positivity
    calc A ^ (x * y * z) * B ^ (x * y * z) * c ^ (x * y)
        < c ^ (y * z) * B ^ (x * y * z) * c ^ (x * y) := by gcongr
      _ ≤ c ^ (y * z) * c ^ (z * x) * c ^ (x * y) := by gcongr
  calc ((A * B * C) ^ 12) ^ (x * y * z) = ((A * B * C) ^ (x * y * z)) ^ 12 := by ring
    _ < (c ^ (x * y + y * z + z * x)) ^ 12 := Nat.pow_lt_pow_left hprod (by norm_num)
    _ = c ^ (12 * (x * y + y * z + z * x)) := by rw [← pow_mul, mul_comm]
    _ ≤ c ^ (11 * (x * y * z)) := Nat.pow_le_pow_right hc1 (exponent_ineq hx hy hz h333)
    _ = (c ^ 11) ^ (x * y * z) := by ring

/-- **The core step.** If `c ≤ K · R^{1 + 1/22}` with `R ≤ P` and `P^12 < c^11`, then `c ≤ K^24`. -/
theorem le_pow_24_of_abc_at {c R P : ℕ} {K : ℝ} (hc : 0 < c) (hRP : R ≤ P)
    (hP : P ^ 12 < c ^ 11) (h : (c : ℝ) ≤ K * (R : ℝ) ^ (1 + (1 / 22 : ℝ))) :
    (c : ℝ) ≤ K ^ 24 := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  -- `P ≤ c^{11/12}`
  have hP12 : (P : ℝ) ^ (12 : ℝ) ≤ (c : ℝ) ^ (11 : ℝ) := by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hP.le
  have hPc : (P : ℝ) ≤ (c : ℝ) ^ ((11 : ℝ) / 12) := by
    have := Real.rpow_le_rpow (by positivity) hP12 (by norm_num : (0 : ℝ) ≤ 1 / 12)
    rwa [← Real.rpow_mul hP0, ← Real.rpow_mul hc0.le, show (12 : ℝ) * (1 / 12) = 1 by norm_num,
      Real.rpow_one, show (11 : ℝ) * (1 / 12) = 11 / 12 by norm_num] at this
  -- `R^{23/22} ≤ c^{23/24}`
  have hRc : (R : ℝ) ^ (1 + (1 / 22 : ℝ)) ≤ (c : ℝ) ^ ((23 : ℝ) / 24) := by
    have h1 : (R : ℝ) ≤ (c : ℝ) ^ ((11 : ℝ) / 12) := (Nat.cast_le.2 hRP).trans hPc
    have := Real.rpow_le_rpow hR0 h1 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 22)
    rwa [← Real.rpow_mul hc0.le, show (11 : ℝ) / 12 * (1 + 1 / 22) = 23 / 24 by norm_num] at this
  have hK : (c : ℝ) ≤ K * (c : ℝ) ^ ((23 : ℝ) / 24) := by
    refine h.trans ?_
    have hK0 : 0 ≤ K := by
      by_contra hK
      have : K * (R : ℝ) ^ (1 + (1 / 22 : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith
    gcongr
  -- `c^{1/24} ≤ K`
  have hsplit : (c : ℝ) = (c : ℝ) ^ ((1 : ℝ) / 24) * (c : ℝ) ^ ((23 : ℝ) / 24) := by
    rw [← Real.rpow_add hc0]; norm_num
  have hpos : 0 < (c : ℝ) ^ ((23 : ℝ) / 24) := by positivity
  have hroot : (c : ℝ) ^ ((1 : ℝ) / 24) ≤ K := by
    have := hK
    rw [hsplit] at this
    refine le_of_mul_le_mul_right ?_ hpos
    calc (c : ℝ) ^ ((1 : ℝ) / 24) * (c : ℝ) ^ ((23 : ℝ) / 24)
        = (c : ℝ) := hsplit.symm
      _ ≤ K * (c : ℝ) ^ ((23 : ℝ) / 24) := hK
  have hr0 : 0 ≤ (c : ℝ) ^ ((1 : ℝ) / 24) := by positivity
  calc (c : ℝ) = ((c : ℝ) ^ ((1 : ℝ) / 24)) ^ (24 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    _ ≤ K ^ 24 := pow_le_pow_left₀ hr0 hroot 24

/-- A coprime solution with exponents `≥ 3`, together with an abc-type bound at `ε = 1/22`,
has `C^z ≤ K^24`. -/
theorem solution_le_of_bound {A B C x y z : ℕ} {K : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z) (heq : A ^ x + B ^ y = C ^ z)
    (h : ((C ^ z : ℕ) : ℝ) ≤ K * (oaiRadical (A ^ x * B ^ y * C ^ z) : ℝ) ^ (1 + (1 / 22 : ℝ))) :
    ((C ^ z : ℕ) : ℝ) ≤ K ^ 24 := by
  by_cases h333 : x = 3 ∧ y = 3 ∧ z = 3
  · obtain ⟨rfl, rfl, rfl⟩ := h333
    refine absurd heq (fermatLastTheoremThree A B C hA.ne' hB.ne' hC.ne')
  refine le_pow_24_of_abc_at (by positivity) (oaiRadical_le hA hB hC (by omega) (by omega) (by omega))
    (prod_pow_twelve_lt hA hB hx hy hz h333 heq) h

/-- **abc reduces Beal to a bounded search**: under OpenAI's abc statement there is `N` such that
every coprime solution of `A^x + B^y = C^z` with `x, y, z ≥ 3` has `C^z ≤ N`. So deciding Beal comes down
to the coprime solutions with `C^z ≤ N` (`bealFor_iff_coprime`). -/
theorem beal_bounded_of_abc (habc : OaiABC) :
    ∃ N : ℕ, ∀ A B C x y z : ℕ, 0 < A → 0 < B → 0 < C → 3 ≤ x → 3 ≤ y → 3 ≤ z →
      A.Coprime B → A ^ x + B ^ y = C ^ z → C ^ z ≤ N := by
  obtain ⟨K, hK⟩ := habc (1 / 22) (by norm_num)
  refine ⟨⌈K ^ 24⌉₊, fun A B C x y z hA hB hC hx hy hz hAB heq => ?_⟩
  have hAC := coprime_right_of_sum hAB heq (by omega) (by omega)
  have hBC := coprime_right_of_sum hAB.symm (by rw [add_comm]; refine heq) (by omega) (by omega)
  have p1 := Nat.Coprime.pow x y hAB
  have p2 := Nat.Coprime.pow x z hAC
  have p3 := Nat.Coprime.pow y z hBC
  have hpair : ({A ^ x, B ^ y, C ^ z} : Set ℕ).Pairwise Nat.Coprime := by
    intro i hi j hj hij
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | (refine absurd rfl hij) | assumption | (refine Nat.Coprime.symm ‹_›)
  have hlt := hK (A ^ x) (B ^ y) (C ^ z) (by positivity) (by positivity) (by positivity) hpair heq
  have := solution_le_of_bound hA hB hC hx hy hz heq hlt.le
  exact_mod_cast this.trans (Nat.le_ceil _)

/-- **The same with OpenAI's explicit constant**: every coprime solution with `x, y, z ≥ 3` has
`C^z ≤ cutoff(1/22)^24`. The bound is a tower of exponentials, so this is a reduction in principle,
not a search anyone can run. -/
theorem beal_bounded_of_explicit_abc (habc : Effective.OaiExplicitABC) :
    ∀ A B C x y z : ℕ, 0 < A → 0 < B → 0 < C → 3 ≤ x → 3 ≤ y → 3 ≤ z →
      A.Coprime B → A ^ x + B ^ y = C ^ z → C ^ z ≤ Effective.cutoff (1 / 22) ^ 24 := by
  intro A B C x y z hA hB hC hx hy hz hAB heq
  have hle := habc (1 / 22) (by norm_num) (A ^ x) (B ^ y) (C ^ z) (by positivity) (by positivity)
    heq (Nat.Coprime.pow x y hAB)
  have := solution_le_of_bound hA hB hC hx hy hz heq hle
  exact_mod_cast this

/-! ## OpenAI's Beal claim (`2026-12-14`), as a `Prop`

OpenAI's repository at `d8a83e95` (github.com/openai/math, Apache-2.0) claims Beal in Lean:
the comparator statement is `ComparatorChallenges/Beal.lean`, the Formal Conjectures form with a
`gcd`; the proof is `OAI.NumberTheory.Beal.conjecture`, 655 files under `OAI/NumberTheory/Beal`, at
Lean `v4.34.1`. That proof was built at their pin in `SESSION 455` (`tools/trees.sh beal`); `#print axioms` gives the
standard three, and `diff` finds no change between their comparator `def` and their solution's. Their pin
differs from this repository's, so the proof is not imported. The statement below is theirs, verbatim, and
`bealConjecture_iff` shows it is equivalent to `BealConjecture` on this pin, so
`fermatLastTheorem_of_beal ∘ bealConjecture_iff.1` turns it into Fermat.
-/

/-- OpenAI / Formal Conjectures `BealConjecture.bealConjecture` (`ComparatorChallenges/Beal.lean`),
verbatim. -/
def oaiBealConjecture : Prop := ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id

/-- For `A ≠ 0`, `1 < gcd {A, B, C}` is equivalent to a common prime divisor of `A`, `B`, `C`. -/
theorem one_lt_gcd_iff {A B C : ℕ} (hA : A ≠ 0) :
    1 < Finset.gcd {A, B, C} id ↔ ∃ p : ℕ, p.Prime ∧ p ∣ A ∧ p ∣ B ∧ p ∣ C := by
  classical
  have hdA : Finset.gcd {A, B, C} id ∣ A := Finset.gcd_dvd (by simp)
  have hdB : Finset.gcd {A, B, C} id ∣ B := Finset.gcd_dvd (by simp)
  have hdC : Finset.gcd {A, B, C} id ∣ C := Finset.gcd_dvd (by simp)
  have hg0 : Finset.gcd {A, B, C} id ≠ 0 := fun h => hA (Nat.eq_zero_of_zero_dvd (h ▸ hdA))
  constructor
  · intro h
    have hp := Nat.minFac_prime (Nat.ne_of_gt h)
    refine ⟨_, hp, (Nat.minFac_dvd _).trans hdA, (Nat.minFac_dvd _).trans hdB,
      (Nat.minFac_dvd _).trans hdC⟩
  · rintro ⟨p, hp, hpA, hpB, hpC⟩
    have hd : p ∣ Finset.gcd {A, B, C} id := by
      refine Finset.dvd_gcd fun i hi => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · refine hpA
      · refine hpB
      · refine hpC
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) hd
    have := hp.two_le
    omega

/-- **OpenAI's Beal statement is ours**: `oaiBealConjecture ↔ BealConjecture`. -/
theorem bealConjecture_iff : oaiBealConjecture ↔ BealConjecture := by
  constructor
  · intro h x y z hx hy hz A B C hA hB hC heq
    refine (one_lt_gcd_iff hA.ne').1 (h hA.ne' hB.ne' hC.ne' hx hy hz heq)
  · intro h A B C x y z hA hB hC hx hy hz heq
    refine (one_lt_gcd_iff hA).2 (h x y z hx hy hz A B C (Nat.pos_of_ne_zero hA)
      (Nat.pos_of_ne_zero hB) (Nat.pos_of_ne_zero hC) heq)

/-! ## OpenAI's route, top layer, on this pin

Ported from `OAI/NumberTheory/Beal/{PrimitiveSum,ReducedPowers,SmallSignatures,Signatures}.lean`
(github.com/openai/math at `d8a83e95`, Apache-2.0). Changes: only the fields and symmetries of
`PrimitiveSum` that the split uses; the tactic `exact` became `refine`; `exclude334` and
`exclude344` (their `Eisenstein.no_334`, `QuarticCube`) enter as hypotheses here.

`bealConjecture_of_families` shows which inputs carry the proof: six signature families. In their tree
the four large families are proved from height bounds, and every height bound comes from one theorem,
`OAI.NumberTheory.Beal.Spectral.inequality`. By the import cone (`SESSION 455`), that theorem is
150,400 of the 176,129 lines.
-/

namespace Route

/-- OpenAI `Beal.PrimitiveSum`, the fields used here. -/
structure PrimitiveSum (a b c : ℕ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  ab : a.Coprime b
  bc : b.Coprime c
  ac : a.Coprime c
  eqn : a = b + c ∨ b = a + c ∨ c = a + b

namespace PrimitiveSum
variable {a b c : ℕ}
theorem bac (h : PrimitiveSum a b c) : PrimitiveSum b a c :=
  ⟨h.b_pos, h.a_pos, h.c_pos, h.ab.symm, h.ac, h.bc, by have := h.eqn; omega⟩
theorem acb (h : PrimitiveSum a b c) : PrimitiveSum a c b :=
  ⟨h.a_pos, h.c_pos, h.b_pos, h.ac, h.bc.symm, h.ab, by have := h.eqn; omega⟩
theorem bca (h : PrimitiveSum a b c) : PrimitiveSum b c a := h.bac.acb
theorem cab (h : PrimitiveSum a b c) : PrimitiveSum c a b := h.acb.bac
theorem cba (h : PrimitiveSum a b c) : PrimitiveSum c b a := h.bca.bac
end PrimitiveSum

/-- OpenAI `Beal.Exclude`: no primitive sum at signature `(i, j, k)`, in any order. -/
def Exclude (i j k : ℕ) : Prop :=
  ∀ ⦃a b c : ℕ⦄, ¬PrimitiveSum (a ^ i) (b ^ j) (c ^ k)

/-- OpenAI `Beal.ReducedExponent`: an odd prime or four. -/
def ReducedExponent (i : ℕ) : Prop := 3 ≤ i ∧ (i.Prime ∨ i = 4)

theorem shrink (a : ℕ) {x : ℕ} (hx : 3 ≤ x) :
    ∃ i b : ℕ, ReducedExponent i ∧ a ^ x = b ^ i := by
  have d : ∃ i, ReducedExponent i ∧ i ∣ x := by
    rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hx with h | ⟨p, hp, d, z, hz⟩
    · refine ⟨4, ⟨by decide, Or.inr rfl⟩, h⟩
    · refine ⟨p, ⟨by have := hp.two_le; omega, Or.inl hp⟩, d⟩
  obtain ⟨i, hi, q, e⟩ := d
  refine ⟨i, a ^ q, hi, by rw [← pow_mul, e, Nat.mul_comm]⟩

/-- OpenAI `conjecture_of_sorted_exclusions`: Beal follows from the sorted reduced signatures. -/
theorem conjecture_of_sorted_exclusions
    (H : ∀ i j k, ReducedExponent i → ReducedExponent j → ReducedExponent k →
      i ≤ j → j ≤ k → Exclude i j k) :
    ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
      3 ≤ x → 3 ≤ y → 3 ≤ z →
      a ^ x + b ^ y = c ^ z →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  intro a b c x y z ha hb hc hx hy hz e
  by_contra fail
  have hab : (a ^ x).Coprime (b ^ y) := by
    apply Nat.coprime_of_dvd
    intro p hp pa pb
    have pc : p ∣ c ^ z := e ▸ dvd_add pa pb
    refine fail ⟨p, hp, hp.dvd_of_dvd_pow pa, hp.dvd_of_dvd_pow pb, hp.dvd_of_dvd_pow pc⟩
  have h : PrimitiveSum (a ^ x) (b ^ y) (c ^ z) :=
    ⟨pow_pos ha _, pow_pos hb _, pow_pos hc _, hab,
     by rw [← e]; refine Nat.coprime_add_self_right.mpr hab.symm,
     by rw [← e, Nat.add_comm]; refine Nat.coprime_add_self_right.mpr hab,
     Or.inr (Or.inr e.symm)⟩
  obtain ⟨i, a', hi, ei⟩ := shrink a hx
  obtain ⟨j, b', hj, ej⟩ := shrink b hy
  obtain ⟨k, c', hk, ek⟩ := shrink c hz
  rw [ei, ej, ek] at h
  rcases le_total i j with ij | ji
  · rcases le_total j k with jk | kj
    · refine H i j k hi hj hk ij jk h
    rcases le_total i k with ik | ki
    · refine H i k j hi hk hj ik kj h.acb
    · refine H k i j hk hi hj ki ij h.cab
  rcases le_total i k with ik | ki
  · refine H j i k hj hi hk ji ik h.bac
  rcases le_total j k with jk | kj
  · refine H j k i hj hk hi jk ki h.bca
  · refine H k j i hk hj hi kj ji h.cba

/-- OpenAI `exclude333`, from Mathlib's `fermatLastTheoremThree`. -/
theorem exclude333 : Exclude 3 3 3 := by
  intro a b c h
  have nz : ∀ {a : ℕ}, 0 < a ^ 3 → a ≠ 0 := fun {a} h ha => by subst ha; simp at h
  have ha := nz h.a_pos
  have hb := nz h.b_pos
  have hc := nz h.c_pos
  rcases h.eqn with e | e | e
  · refine fermatLastTheoremThree b c a hb hc ha e.symm
  · refine fermatLastTheoremThree a c b ha hc hb e.symm
  · refine fermatLastTheoremThree a b c ha hb hc e.symm

/-- **Beal from six signature families** (OpenAI `OAI.NumberTheory.Beal.conjecture_of_signature_families`, with their
`exclude334` and `exclude344` as hypotheses). -/
theorem bealConjecture_of_families
    (hbulk : ∀ ⦃i j k⦄, ReducedExponent i → ReducedExponent j → ReducedExponent k →
      i ≤ j → j ≤ k → (i ≥ 4 ∨ j ≥ 5) → Exclude i j k)
    (h33 : ∀ ⦃k : ℕ⦄, k.Prime → 5 ≤ k → Exclude 3 3 k)
    (h334 : Exclude 3 3 4) (h344 : Exclude 3 4 4) (h345 : Exclude 3 4 5)
    (h34 : ∀ ⦃k : ℕ⦄, k.Prime → 7 ≤ k → Exclude 3 4 k) :
    BealConjecture := by
  intro x y z hx hy hz A B C hA hB hC heq
  refine conjecture_of_sorted_exclusions ?_ A B C x y z hA hB hC hx hy hz heq
  intro i j k hi hj hk ij jk
  by_cases hb : i ≥ 4 ∨ j ≥ 5
  · refine hbulk hi hj hk ij jk hb
  have hi3 : i = 3 := by have := hi.1; omega
  subst i
  rcases (show j = 3 ∨ j = 4 by omega) with rfl | rfl
  · rcases (show k = 3 ∨ k = 4 ∨ k ≥ 5 by omega) with rfl | rfl | hk5
    · refine exclude333
    · refine h334
    · refine h33 (hk.2.resolve_right (by omega)) hk5
  rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k ≥ 7 by omega) with rfl | rfl | rfl | hk7
  · refine h344
  · refine h345
  · refine ((by decide : ¬ Nat.Prime 6) (hk.2.resolve_right (by decide))).elim
  · refine h34 (hk.2.resolve_right (by omega)) hk7

end Route

end Riemann.Beal
