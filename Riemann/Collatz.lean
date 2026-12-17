/-
# Collatz: the conjecture, Terras's lemma, and a certified density of starting values that drop (`SESSION 456`)

Not part of the headline program; a side chapter beside `CONSEQUENCES.md`.

**In this file**, each with the standard three axioms (`audit/PrintAxioms.lean`):
* `collatz`, `CollatzConjecture`: the map and the conjecture. `T` is Terras's shortcut map,
  `n/2` or `(3n+1)/2`.
* `exists_collatz_iterate_eq`: every `T`-iterate is a `collatz`-iterate.
* `collatzConjecture_of_drops`: if every `n ≥ 2` has some `T`-iterate below `n`, the conjecture holds.
* `iterate_T_two_pow_mul_add` (**Terras 1976**): `T^i (2^i m + r) = 3^j m + T^i r`, where `j = oddCount i r`
  counts the odd terms among `r, T r, …, T^{i-1} r`. The first `i` steps depend only on `n mod 2^i`.
* `drops_of_good`: if a residue `r` mod `2^k` passes the finite test `good k r`, every
  `n = 2^k m + r` with `m ≥ 1` drops below itself within `k` steps.
* `card_good_ten`, `card_good_sixteen`: `960` of the `1024` residues mod `2^10`, and `63422` of the `65536`
  residues mod `2^16`, pass. Evaluated by the kernel.
* `density_drops`: among `n ∈ [2^k, 2^k (N+1))`, at least c(k) · N drop below themselves within `k` steps,
  where c(k) counts the residues that pass. With `k = 16` this is a lower density `≥ 63422/65536 > 0.967`.

**Terras–Everett, in full** (`457`): `tendsto_density_drops`, the proportion of `n < X` that drop below
themselves tends to `1`. The route:
* `sum_pow_oddCount`: parity vectors are uniform, as `∑_{r < 2^k} x^{oddCount k r} = (1 + x)^k`.
  The residues `r` and `r + 2^k` share their first `k` parities and differ at step `k + 1`.
* `card_bad_le`: with `x = √3/√2`, the residues whose first `k` steps multiply by at least `2^k` number at most
  `((1 + √3)/√2)^k`, a fraction `ρ^k` of `2^k`, where `ρ = (1 + √3)/(2√2) < 1` (`rho_lt_one`).
* `drops_of_not_bad`, `card_not_drops_le`: the other residues drop once `n ≥ 8^k`, so below `2^k N`
  at most `#bad k · N + 8^k` do not drop.
**A rate** (`458`): `card_not_drops_le_rpow`, at most `3 · 9^δ · X^{1-δ}` of the `n < X` fail to drop, with
`δ = log(1/ρ)/log 9 ≈ 0.0158` (`delta`, `delta_pos`). It takes `k = ⌊log₉ X⌋` in the bound
`ρ^k X + ρ^k 2^k + 8^k` (`card_not_drops_le_real`).
Tao (2019) proved far more (`CONSEQUENCES.md`); it is not formalised here.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log

namespace Riemann.Collatz

/-- The Collatz map. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- **The Collatz conjecture.** -/
def CollatzConjecture : Prop := ∀ n : ℕ, 0 < n → ∃ k, collatz^[k] n = 1

/-- Terras's shortcut map: `n/2` for even `n`, `(3n+1)/2` for odd `n`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The number of odd terms among `n, T n, …, T^{i-1} n`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, n => n % 2 + oddCount i (T n)

theorem T_eq_collatz_iterate (n : ℕ) : ∃ a, T n = collatz^[a] n := by
  by_cases h : n % 2 = 0
  · refine ⟨1, ?_⟩
    simp [T, collatz, h]
  · refine ⟨2, ?_⟩
    have h3 : (3 * n + 1) % 2 = 0 := by omega
    simp [T, collatz, h, h3]

/-- Every `T`-iterate is a `collatz`-iterate. -/
theorem exists_collatz_iterate_eq (i n : ℕ) : ∃ k, collatz^[k] n = T^[i] n := by
  induction i generalizing n with
  | zero => refine ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨a, ha⟩ := T_eq_collatz_iterate n
    obtain ⟨k, hk⟩ := ih (T n)
    refine ⟨k + a, ?_⟩
    rw [Function.iterate_add_apply, ← ha, hk, Function.iterate_succ_apply]

theorem T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T; split <;> omega

theorem iterate_T_pos {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < T^[i] n := by
  induction i generalizing n with
  | zero => simpa using hn
  | succ i ih => rw [Function.iterate_succ_apply]; refine ih (T_pos hn)

/-- **The stopping-time reduction**: if every `n ≥ 2` has a `T`-iterate below `n`, the Collatz
conjecture holds. -/
theorem collatzConjecture_of_drops (h : ∀ n : ℕ, 2 ≤ n → ∃ i, T^[i] n < n) : CollatzConjecture := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · refine ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := h n h2
    obtain ⟨k', hk'⟩ := ih _ hi (iterate_T_pos hn i)
    obtain ⟨a, ha⟩ := exists_collatz_iterate_eq i n
    refine ⟨k' + a, ?_⟩
    rw [Function.iterate_add_apply, ha, hk']

/-- One step of `T` on `2q + r`. -/
theorem T_two_mul_add (q r : ℕ) : T (2 * q + r) = 3 ^ (r % 2) * q + T r := by
  unfold T
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · have h' : (2 * q + r) % 2 = 0 := by omega
    rw [if_pos h', if_pos h, h, pow_zero, one_mul]; omega
  · have h' : (2 * q + r) % 2 = 1 := by omega
    rw [if_neg (by omega), if_neg (by omega), h, pow_one]; omega

/-- **Terras's lemma**: `T^i (2^i m + r) = 3^j m + T^i r` with `j = oddCount i r`. -/
theorem iterate_T_two_pow_mul_add (i m r : ℕ) :
    T^[i] (2 ^ i * m + r) = 3 ^ oddCount i r * m + T^[i] r := by
  induction i generalizing m r with
  | zero => simp [oddCount]
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show 2 ^ (i + 1) * m + r = 2 * (2 ^ i * m) + r by ring, T_two_mul_add,
      show 3 ^ (r % 2) * (2 ^ i * m) = 2 ^ i * (3 ^ (r % 2) * m) by ring, ih, oddCount, pow_add]
    ring

/-- The finite test: some `i ≤ k` has `3^{oddCount i r} < 2^i` and `T^i r ≤ r`. -/
def good (k r : ℕ) : Bool :=
  (List.range k).any fun i => decide (3 ^ oddCount (i + 1) r < 2 ^ (i + 1) ∧ T^[i + 1] r ≤ r)

/-- **A passing residue drops**: if `good k r`, every `n = 2^k m + r` with `m ≥ 1` has some
`T^i n < n` with `1 ≤ i ≤ k`. -/
theorem drops_of_good {k r m : ℕ} (hg : good k r = true) (hm : 0 < m) :
    ∃ i, 0 < i ∧ i ≤ k ∧ T^[i] (2 ^ k * m + r) < 2 ^ k * m + r := by
  simp only [good, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hg
  obtain ⟨i, hik, h3, hT⟩ := hg
  refine ⟨i + 1, by omega, by omega, ?_⟩
  have hk : 2 ^ k * m = 2 ^ (i + 1) * (2 ^ (k - (i + 1)) * m) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
  have hm' : 0 < 2 ^ (k - (i + 1)) * m := Nat.mul_pos (pow_pos (by norm_num) _) hm
  rw [hk, iterate_T_two_pow_mul_add]
  have := Nat.mul_lt_mul_of_pos_right h3 hm'
  omega

/-- `960` of the `1024` residues mod `2^10` pass (kernel evaluation). -/
theorem card_good_ten : ((Finset.range (2 ^ 10)).filter fun r => good 10 r = true).card = 960 := by
  decide +kernel

open Classical in
/-- **The density bound**: among `n ∈ [2^k, 2^k (N+1))`, at least c(k) · N have some `T^i n < n`
with `1 ≤ i ≤ k`, where c(k) counts the residues mod `2^k` that pass `good k`. -/
theorem density_drops (k N : ℕ) :
    ((Finset.range (2 ^ k)).filter fun r => good k r = true).card * N ≤
      ((Finset.Ico (2 ^ k) (2 ^ k * (N + 1))).filter
        fun n => ∃ i, 0 < i ∧ i ≤ k ∧ T^[i] n < n).card := by
  set G := (Finset.range (2 ^ k)).filter fun r => good k r = true
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) _
  let f : ℕ × ℕ → ℕ := fun p => 2 ^ k * p.1 + p.2
  have hinj : Set.InjOn f ↑(Finset.Icc 1 N ×ˢ G) := by
    rintro ⟨m, r⟩ hmr ⟨m', r'⟩ hmr' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, G, Finset.mem_filter,
      Finset.mem_range] at hmr hmr'
    simp only [f] at he
    have h1 : (2 ^ k * m + r) % 2 ^ k = r := by
      rw [Nat.mul_add_mod]; refine Nat.mod_eq_of_lt hmr.2.1
    have h2 : (2 ^ k * m' + r') % 2 ^ k = r' := by
      rw [Nat.mul_add_mod]; refine Nat.mod_eq_of_lt hmr'.2.1
    have hr : r = r' := by rw [← h1, ← h2, he]
    subst hr
    have : 2 ^ k * m = 2 ^ k * m' := by omega
    rw [Prod.mk.injEq]
    refine ⟨Nat.eq_of_mul_eq_mul_left hpos this, rfl⟩
  have hsub : (Finset.Icc 1 N ×ˢ G).image f ⊆ (Finset.Ico (2 ^ k) (2 ^ k * (N + 1))).filter
      fun n => ∃ i, 0 < i ∧ i ≤ k ∧ T^[i] n < n := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, G, Finset.mem_filter,
      Finset.mem_range, f] at hn
    obtain ⟨⟨m, r⟩, ⟨⟨hm1, hmN⟩, hr, hg⟩, rfl⟩ := hn
    dsimp only
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, ?_⟩, drops_of_good hg (by omega)⟩
    · show 2 ^ k ≤ 2 ^ k * m + r
      have hm : 1 ≤ m := hm1
      calc 2 ^ k = 2 ^ k * 1 := (mul_one _).symm
        _ ≤ 2 ^ k * m := Nat.mul_le_mul_left _ hm
        _ ≤ _ := Nat.le_add_right _ _
    · show 2 ^ k * m + r < 2 ^ k * (N + 1)
      have hN : m + 1 ≤ N + 1 := Nat.succ_le_succ hmN
      have hr' : r < 2 ^ k := hr
      calc 2 ^ k * m + r < 2 ^ k * m + 2 ^ k := Nat.add_lt_add_left hr' _
        _ = 2 ^ k * (m + 1) := by ring
        _ ≤ 2 ^ k * (N + 1) := Nat.mul_le_mul_left _ hN
  calc G.card * N = (Finset.Icc 1 N ×ˢ G).card := by
        rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]
    _ = ((Finset.Icc 1 N ×ˢ G).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

set_option maxRecDepth 100000 in
/-- `63422` of the `65536` residues mod `2^16` pass (kernel evaluation, about 70 s). -/
theorem card_good_sixteen :
    ((Finset.range (2 ^ 16)).filter fun r => good 16 r = true).card = 63422 := by
  decide +kernel

open Classical in
/-- **A certified density**: among `n ∈ [2^16, 2^16 (N+1))`, at least `63422 · N` drop below themselves
within 16 steps of `T`. As a lower density: `≥ 63422/65536 > 0.967`. -/
theorem density_drops_sixteen (N : ℕ) :
    63422 * N ≤ ((Finset.Ico (2 ^ 16) (2 ^ 16 * (N + 1))).filter
        fun n => ∃ i, 0 < i ∧ i ≤ 16 ∧ T^[i] n < n).card := by
  have h := density_drops 16 N
  rwa [card_good_sixteen] at h

/-! ## Terras–Everett: almost every `n` drops (`SESSION 457`) -/

section TerrasEverett
open Finset Filter Topology

theorem oddCount_succ' (i n : ℕ) : oddCount (i + 1) n = oddCount i n + (T^[i] n) % 2 := by
  induction i generalizing n with
  | zero => simp [oddCount]
  | succ i ih =>
    rw [oddCount, ih (T n), oddCount, Function.iterate_succ_apply]
    ring
theorem oddCount_two_pow_mul_add (i m r : ℕ) : oddCount i (2 ^ i * m + r) = oddCount i r := by
  induction i generalizing m r with
  | zero => simp [oddCount]
  | succ i ih =>
    rw [oddCount, oddCount, show 2 ^ (i + 1) * m + r = 2 * (2 ^ i * m) + r by ring, T_two_mul_add,
      show 3 ^ (r % 2) * (2 ^ i * m) = 2 ^ i * (3 ^ (r % 2) * m) by ring, ih]
    congr 1; omega
theorem iterate_T_two_pow_add_mod (k r : ℕ) :
    (T^[k] (2 ^ k + r)) % 2 = 1 - (T^[k] r) % 2 := by
  have h := iterate_T_two_pow_mul_add k 1 r
  rw [mul_one, mul_one] at h
  rw [h]
  have h3 : (3 ^ oddCount k r) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  omega
theorem sum_pow_oddCount (x : ℝ) (k : ℕ) :
    ∑ r ∈ range (2 ^ k), x ^ oddCount k r = (1 + x) ^ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [pow_succ 2 k, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib, pow_succ, ← ih,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [oddCount_succ', oddCount_succ', show 2 ^ k + r = 2 ^ k * 1 + r by ring,
      oddCount_two_pow_mul_add, show 2 ^ k * 1 + r = 2 ^ k + r by ring, iterate_T_two_pow_add_mod]
    rcases Nat.mod_two_eq_zero_or_one (T^[k] r) with h | h <;> rw [h] <;> simp [pow_add] <;> ring

/-- The residues mod `2^k` whose first `k` steps multiply by at least `2^k`. -/
def bad (k : ℕ) : Finset ℕ := (range (2 ^ k)).filter fun r => 2 ^ k ≤ 3 ^ oddCount k r

/-- **The tail bound**: `#bad k ≤ ((1 + √3)/√2)^k`. -/
theorem card_bad_le (k : ℕ) : ((bad k).card : ℝ) ≤ ((1 + √3) / √2) ^ k := by
  have h2 : (0 : ℝ) < √2 ^ k := pow_pos (Real.sqrt_pos.2 (by norm_num)) k
  calc ((bad k).card : ℝ) = ∑ r ∈ range (2 ^ k), if 2 ^ k ≤ 3 ^ oddCount k r then (1 : ℝ) else 0 := by
        rw [bad, Finset.card_filter]; push_cast; rfl
    _ ≤ ∑ r ∈ range (2 ^ k), √3 ^ oddCount k r / √2 ^ k := by
        refine Finset.sum_le_sum fun r _ => ?_
        split
        · next h =>
          rw [le_div_iff₀ h2, one_mul]
          have e2 : (√2 ^ k) ^ 2 = (2 : ℝ) ^ k := by
            rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
          have e3 : (√3 ^ oddCount k r) ^ 2 = (3 : ℝ) ^ oddCount k r := by
            rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
          refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
          rw [e2, e3]
          exact_mod_cast h
        · positivity
    _ = ((1 + √3) / √2) ^ k := by
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, sum_pow_oddCount, mul_pow, inv_pow]

theorem rho_lt_one : (1 + √3) / (2 * √2) < 1 := by
  have h3 : √3 < 2 := by
    rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [div_lt_one (by positivity)]
  nlinarith [Real.sqrt_nonneg 3]

theorem T_le_two_mul (x : ℕ) : T x ≤ 2 * x := by
  unfold T; split <;> omega

theorem iterate_T_le (k x : ℕ) : T^[k] x ≤ 2 ^ k * x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    calc T^[k] (T x) ≤ 2 ^ k * T x := ih _
      _ ≤ 2 ^ k * (2 * x) := Nat.mul_le_mul_left _ (T_le_two_mul x)
      _ = 2 ^ (k + 1) * x := by ring

/-- **A good residue drops once `m ≥ 4^k`.** -/
theorem drops_of_not_bad {k r m : ℕ} (hr : r < 2 ^ k) (hj : 3 ^ oddCount k r < 2 ^ k)
    (hm : 4 ^ k ≤ m) : T^[k] (2 ^ k * m + r) < 2 ^ k * m + r := by
  rw [iterate_T_two_pow_mul_add]
  have h1 : T^[k] r < 4 ^ k := by
    calc T^[k] r ≤ 2 ^ k * r := iterate_T_le k r
      _ < 2 ^ k * 2 ^ k := Nat.mul_lt_mul_of_pos_left hr (pow_pos (by norm_num) k)
      _ = 4 ^ k := by rw [← mul_pow]; norm_num
  have h2 : 3 ^ oddCount k r * m + m ≤ 2 ^ k * m := by
    have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at this; omega
  omega

/-- `n` drops below itself under `T`. -/
def Drops (n : ℕ) : Prop := ∃ i, 0 < i ∧ T^[i] n < n

open Classical in
/-- **Few non-dropping `n`**: below `2^k N`, at most `#bad k · N + 8^k` do not drop. -/
theorem card_not_drops_le (k N : ℕ) :
    ((range (2 ^ k * N)).filter fun n => ¬ Drops n).card ≤ (bad k).card * N + 8 ^ k := by
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  set A := (range (2 ^ k * N)).filter fun n => n % 2 ^ k ∈ bad k
  have hsub : ((range (2 ^ k * N)).filter fun n => ¬ Drops n) ⊆ A ∪ range (8 ^ k) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    simp only [mem_union, mem_filter, mem_range, A]
    by_contra hc
    push Not at hc
    obtain ⟨hA, hB⟩ := hc
    have hr : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
    have hgood : 3 ^ oddCount k (n % 2 ^ k) < 2 ^ k := by
      by_contra h
      refine hA hn.1 ?_
      simp only [bad, mem_filter, mem_range]
      refine ⟨hr, by omega⟩
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hgood
      · refine h
    have hm : 4 ^ k ≤ n / 2 ^ k := by
      rw [Nat.le_div_iff_mul_le hpos, ← mul_pow]
      norm_num; omega
    have hd := drops_of_not_bad hr hgood hm
    rw [Nat.div_add_mod] at hd
    refine hn.2 ⟨k, hk, hd⟩
  have hA : A.card ≤ (bad k).card * N := by
    have hinj : Set.InjOn (fun n => (n / 2 ^ k, n % 2 ^ k)) ↑A := by
      intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      rw [← Nat.div_add_mod a (2 ^ k), ← Nat.div_add_mod b (2 ^ k), h.1, h.2]
    have hmaps : ∀ n ∈ A, (n / 2 ^ k, n % 2 ^ k) ∈ range N ×ˢ bad k := by
      intro n hn
      simp only [A, mem_filter, mem_range] at hn
      simp only [mem_product, mem_range]
      refine ⟨Nat.div_lt_of_lt_mul hn.1, hn.2⟩
    calc A.card ≤ (range N ×ˢ bad k).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = (bad k).card * N := by rw [card_product, card_range, mul_comm]
  calc _ ≤ (A ∪ range (8 ^ k)).card := card_le_card hsub
    _ ≤ A.card + (range (8 ^ k)).card := card_union_le _ _
    _ ≤ (bad k).card * N + 8 ^ k := by rw [card_range]; omega

open Classical in
/-- **Terras–Everett**: almost every `n` drops below itself under `T`. The proportion of `n < X` with
some `T^i n < n` tends to `1`. -/
theorem tendsto_density_drops :
    Tendsto (fun X : ℕ => (((range X).filter Drops).card : ℝ) / X) atTop (𝓝 1) := by
  set ρ : ℝ := (1 + √3) / (2 * √2)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := rho_lt_one
  have hbad : ∀ k, ((bad k).card : ℝ) ≤ ρ ^ k * 2 ^ k := fun k => by
    refine (card_bad_le k).trans (le_of_eq ?_)
    rw [← mul_pow]; congr 1
    have : √2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    simp only [ρ]; field_simp
  rw [tendsto_order]
  constructor
  · intro a ha
    set ε := 1 - a with hε
    have hεpos : 0 < ε := by linarith
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < ε / 2) hρ1
    set C : ℝ := ρ ^ k * 2 ^ k + 8 ^ k with hC
    have hC0 : 0 ≤ C := by positivity
    obtain ⟨X0, hX0⟩ := exists_nat_gt (2 * C / ε)
    filter_upwards [eventually_ge_atTop (X0 + 1)] with X hX
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hXbig : 2 * C / ε < X := lt_of_lt_of_le hX0 (by exact_mod_cast (show X0 ≤ X by omega))
    have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
    set N := X / 2 ^ k + 1
    have hXN : X ≤ 2 ^ k * N := by
      have := Nat.lt_mul_div_succ X hpos
      simp only [N]; omega
    have hNX : ((2 ^ k * N : ℕ) : ℝ) ≤ X + 2 ^ k := by
      have : 2 ^ k * (X / 2 ^ k) ≤ X := Nat.mul_div_le X (2 ^ k)
      have h' : 2 ^ k * N ≤ X + 2 ^ k := by simp only [N]; rw [Nat.mul_add, Nat.mul_one]; omega
      exact_mod_cast h'
    -- non-dropping count below `X`
    have hnd : (((range X).filter fun n => ¬ Drops n).card : ℝ) ≤ ρ ^ k * X + C := by
      have h1 : ((range X).filter fun n => ¬ Drops n).card ≤
          ((range (2 ^ k * N)).filter fun n => ¬ Drops n).card :=
        card_le_card (filter_subset_filter _ (range_subset_range.2 hXN))
      have h2 := card_not_drops_le k N
      have h3 : (((range X).filter fun n => ¬ Drops n).card : ℝ) ≤ (bad k).card * N + 8 ^ k := by
        exact_mod_cast h1.trans h2
      have hN : ((bad k).card : ℝ) * N ≤ ρ ^ k * (X + 2 ^ k) := by
        calc ((bad k).card : ℝ) * N ≤ ρ ^ k * 2 ^ k * N :=
              mul_le_mul_of_nonneg_right (hbad k) (Nat.cast_nonneg _)
          _ = ρ ^ k * ((2 ^ k * N : ℕ) : ℝ) := by push_cast; ring
          _ ≤ ρ ^ k * (X + 2 ^ k) := mul_le_mul_of_nonneg_left hNX (by positivity)
      calc _ ≤ ((bad k).card : ℝ) * N + 8 ^ k := h3
        _ ≤ ρ ^ k * (X + 2 ^ k) + 8 ^ k := by linarith
        _ = ρ ^ k * X + C := by rw [hC]; ring
    have hsplit : (((range X).filter Drops).card : ℝ) =
        X - (((range X).filter fun n => ¬ Drops n).card : ℝ) := by
      have := card_filter_add_card_filter_not (s := range X) (p := Drops)
      rw [card_range] at this
      have h' : (((range X).filter Drops).card : ℝ) + ((range X).filter fun n => ¬ Drops n).card = X := by
        exact_mod_cast this
      linarith
    rw [lt_div_iff₀ hXpos, hsplit]
    have hCX : C < ε / 2 * X := by
      rw [div_lt_iff₀ hεpos] at hXbig; linarith
    have hkX : ρ ^ k * X < ε / 2 * X := mul_lt_mul_of_pos_right hk hXpos
    nlinarith
  · intro a ha
    refine Eventually.of_forall fun X => lt_of_le_of_lt ?_ ha
    rcases Nat.eq_zero_or_pos X with rfl | hX
    · simp
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast (card_filter_le _ _).trans (card_range X).le

/-! ### A power saving (`SESSION 458`) -/

/-- `ρ = (1 + √3)/(2√2)`, the tail ratio. -/
noncomputable def rho : ℝ := (1 + √3) / (2 * √2)

theorem rho_pos : 0 < rho := by unfold rho; positivity

theorem card_bad_le_rho (k : ℕ) : ((bad k).card : ℝ) ≤ rho ^ k * 2 ^ k := by
  refine (card_bad_le k).trans (le_of_eq ?_)
  rw [← mul_pow]; congr 1
  have : √2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  simp only [rho]; field_simp

open Classical in
/-- Non-dropping `n < X`, for any `k`: at most `ρ^k X + ρ^k 2^k + 8^k`. -/
theorem card_not_drops_le_real (k X : ℕ) :
    (((range X).filter fun n => ¬ Drops n).card : ℝ) ≤ rho ^ k * X + rho ^ k * 2 ^ k + 8 ^ k := by
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  set N := X / 2 ^ k + 1
  have hXN : X ≤ 2 ^ k * N := by
    have := Nat.lt_mul_div_succ X hpos
    simp only [N]; omega
  have hNX : ((2 ^ k * N : ℕ) : ℝ) ≤ X + 2 ^ k := by
    have : 2 ^ k * (X / 2 ^ k) ≤ X := Nat.mul_div_le X (2 ^ k)
    have h' : 2 ^ k * N ≤ X + 2 ^ k := by simp only [N]; rw [Nat.mul_add, Nat.mul_one]; omega
    exact_mod_cast h'
  have h1 : ((range X).filter fun n => ¬ Drops n).card ≤
      ((range (2 ^ k * N)).filter fun n => ¬ Drops n).card :=
    card_le_card (filter_subset_filter _ (range_subset_range.2 hXN))
  have h3 : (((range X).filter fun n => ¬ Drops n).card : ℝ) ≤ (bad k).card * N + 8 ^ k := by
    exact_mod_cast h1.trans (card_not_drops_le k N)
  have hN : ((bad k).card : ℝ) * N ≤ rho ^ k * (X + 2 ^ k) := by
    calc ((bad k).card : ℝ) * N ≤ rho ^ k * 2 ^ k * N :=
          mul_le_mul_of_nonneg_right (card_bad_le_rho k) (Nat.cast_nonneg _)
      _ = rho ^ k * ((2 ^ k * N : ℕ) : ℝ) := by push_cast; ring
      _ ≤ rho ^ k * (X + 2 ^ k) := mul_le_mul_of_nonneg_left hNX (pow_nonneg rho_pos.le _)
  linarith

/-- The saving exponent `δ = log(1/ρ) / log 9 ≈ 0.016`. -/
noncomputable def delta : ℝ := Real.log rho⁻¹ / Real.log 9

theorem delta_pos : 0 < delta := by
  unfold delta
  refine div_pos (Real.log_pos ?_) (Real.log_pos (by norm_num))
  rw [one_lt_inv₀ rho_pos]
  refine rho_lt_one

theorem nine_rpow_neg_delta : (9 : ℝ) ^ (-delta) = rho := by
  rw [Real.rpow_def_of_pos (by norm_num), delta, mul_comm, neg_mul, div_mul_cancel₀ _
    (Real.log_pos (by norm_num : (1:ℝ) < 9)).ne', Real.log_inv, neg_neg, Real.exp_log rho_pos]

open Classical in
/-- **A power saving**: at most `3 · 9^δ · X^{1-δ}` of the `n < X` fail to drop, with `δ = log(1/ρ)/log 9`. -/
theorem card_not_drops_le_rpow (X : ℕ) (hX : 1 ≤ X) :
    (((range X).filter fun n => ¬ Drops n).card : ℝ) ≤ 3 * 9 ^ delta * (X : ℝ) ^ (1 - delta) := by
  set k := Nat.log 9 X
  have hk1 : 9 ^ k ≤ X := Nat.pow_log_le_self 9 (by omega)
  have hk2 : X < 9 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have h9k : (9 : ℝ) ^ k ≤ X := by exact_mod_cast hk1
  have hρ1 : rho ≤ 1 := rho_lt_one.le
  have hρ0 := rho_pos
  -- each term is at most `ρ^k X`
  have t2 : rho ^ k * 2 ^ k ≤ rho ^ k * X := by
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num) (by norm_num) k).trans h9k)
      (pow_nonneg hρ0.le k)
  have t3 : (8 : ℝ) ^ k ≤ rho ^ k * X := by
    have h89 : (8 : ℝ) / 9 ≤ rho := by
      have h3 : (1.7 : ℝ) ≤ √3 := by
        rw [show (1.7 : ℝ) = √(1.7 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        refine Real.sqrt_le_sqrt (by norm_num)
      have h2 : √2 ≤ 1.42 := by
        rw [show (1.42 : ℝ) = √(1.42 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        refine Real.sqrt_le_sqrt (by norm_num)
      unfold rho
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc (8 : ℝ) ^ k = (8 / 9) ^ k * 9 ^ k := by rw [← mul_pow]; norm_num
      _ ≤ rho ^ k * X := mul_le_mul (pow_le_pow_left₀ (by norm_num) h89 k) h9k (by positivity)
          (pow_nonneg hρ0.le k)
  -- `ρ^k ≤ 9^δ X^{-δ}`
  have hρk : rho ^ k ≤ 9 ^ delta * (X : ℝ) ^ (-delta) := by
    have e : rho ^ k = 9 ^ delta * ((9 : ℝ) ^ (k + 1)) ^ (-delta) := by
      rw [← nine_rpow_neg_delta, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (9 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Real.rpow_le_rpow_of_nonpos hXr ?_ (by linarith [delta_pos])
    exact_mod_cast hk2.le
  calc _ ≤ rho ^ k * X + rho ^ k * 2 ^ k + 8 ^ k := card_not_drops_le_real k X
    _ ≤ 3 * (rho ^ k * X) := by linarith
    _ ≤ 3 * (9 ^ delta * (X : ℝ) ^ (-delta) * X) := by gcongr
    _ = 3 * 9 ^ delta * (X : ℝ) ^ (1 - delta) := by
        rw [Real.rpow_sub hXr, Real.rpow_one, Real.rpow_neg hXr.le]; field_simp

end TerrasEverett

end Riemann.Collatz
