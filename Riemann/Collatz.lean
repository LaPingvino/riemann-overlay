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
**Sharper, and below `n^θ`** (`459`). Terras's affine bound `2^k (T^k x + 1) ≤ 3^j (x + 2^k)`
(`iterate_T_affine`) gives `T^k r < 2 · 3^j` for `r < 2^k`. With it:
* `card_not_drops_le_rpow'`: the saving improves to `δ' = log(1/ρ)/log(2/ρ) ≈ 0.048`;
* `tendsto_density_goesBelow`: almost every `n` reaches some `T^i n < 3 n^θ`, with `θ = log₂(15/8) ≈ 0.907`.
  The per-block exceptions number at most `c^k`, with `c = (1+√3)/√(15/8) < 2` (because `12 < 12.25`).
  The literature has `θ` down to `log 3/log 4 ≈ 0.79` (Korec 1994) [RECALL, UNVERIFIED].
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
import Mathlib.Analysis.SpecialFunctions.Log.Base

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

/-! ### Terras's affine bound, and a sharper count (`SESSION 459`) -/

/-- **Terras's affine bound**: `2^k (T^k x + 1) ≤ 3^{oddCount k x} (x + 2^k)`. -/
theorem iterate_T_affine (k x : ℕ) : 2 ^ k * (T^[k] x + 1) ≤ 3 ^ oddCount k x * (x + 2 ^ k) := by
  induction k generalizing x with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [Function.iterate_succ_apply, oddCount, pow_add]
    have h1 := ih (T x)
    have h2 : 2 * T x + 2 ^ (k + 1) ≤ 3 ^ (x % 2) * (x + 2 ^ (k + 1)) := by
      unfold T
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · rw [if_pos h, h, pow_zero, one_mul]; omega
      · rw [if_neg (by omega), h, pow_one]
        have : 0 < 2 ^ (k + 1) := pow_pos (by norm_num) _
        omega
    calc 2 ^ (k + 1) * (T^[k] (T x) + 1) = 2 * (2 ^ k * (T^[k] (T x) + 1)) := by ring
      _ ≤ 2 * (3 ^ oddCount k (T x) * (T x + 2 ^ k)) := Nat.mul_le_mul_left 2 h1
      _ = 3 ^ oddCount k (T x) * (2 * T x + 2 ^ (k + 1)) := by ring
      _ ≤ 3 ^ oddCount k (T x) * (3 ^ (x % 2) * (x + 2 ^ (k + 1))) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring

theorem iterate_T_lt_two_mul (k r : ℕ) (hr : r < 2 ^ k) : T^[k] r + 1 < 2 * 3 ^ oddCount k r := by
  have h := iterate_T_affine k r
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  have h3 : 0 < 3 ^ oddCount k r := pow_pos (by norm_num) _
  have : 3 ^ oddCount k r * (r + 2 ^ k) < 3 ^ oddCount k r * (2 * 2 ^ k) :=
    Nat.mul_lt_mul_of_pos_left (by omega) h3
  have h' : 2 ^ k * (T^[k] r + 1) < 2 ^ k * (2 * 3 ^ oddCount k r) := by
    calc _ ≤ _ := h
      _ < 3 ^ oddCount k r * (2 * 2 ^ k) := this
      _ = 2 ^ k * (2 * 3 ^ oddCount k r) := by ring
  refine Nat.lt_of_mul_lt_mul_left h'

/-- The residues mod `2^k` with `2 · 3^{oddCount k r} > 2^k`. -/
def bad' (k : ℕ) : Finset ℕ := (range (2 ^ k)).filter fun r => 2 ^ k < 2 * 3 ^ oddCount k r

theorem card_bad'_le (k : ℕ) : ((bad' k).card : ℝ) ≤ √2 * ((1 + √3) / √2) ^ k := by
  have h2 : (0 : ℝ) < √2 ^ k := pow_pos (Real.sqrt_pos.2 (by norm_num)) k
  calc ((bad' k).card : ℝ) = ∑ r ∈ range (2 ^ k), if 2 ^ k < 2 * 3 ^ oddCount k r then (1 : ℝ) else 0 := by
        rw [bad', Finset.card_filter]; push_cast; rfl
    _ ≤ ∑ r ∈ range (2 ^ k), √2 * (√3 ^ oddCount k r / √2 ^ k) := by
        refine Finset.sum_le_sum fun r _ => ?_
        split
        · next h =>
          rw [← mul_div_assoc, le_div_iff₀ h2, one_mul]
          have e2 : (√2 ^ k) ^ 2 = (2 : ℝ) ^ k := by
            rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
          have e3 : (√2 * √3 ^ oddCount k r) ^ 2 = 2 * (3 : ℝ) ^ oddCount k r := by
            rw [mul_pow, ← pow_mul, mul_comm (oddCount k r), pow_mul, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (by norm_num)]
          refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
          rw [e2, e3]
          exact_mod_cast h.le
        · positivity
    _ = √2 * ((1 + √3) / √2) ^ k := by
        rw [← Finset.mul_sum]
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, sum_pow_oddCount, mul_pow, inv_pow]

/-- **Sharp drop**: a residue with `2 · 3^j ≤ 2^k` drops at step `k ≥ 1` as soon as `m ≥ 2`. -/
theorem drops_of_not_bad' {k r m : ℕ} (hk : 0 < k) (hr : r < 2 ^ k)
    (hj : 2 * 3 ^ oddCount k r ≤ 2 ^ k) (hm : 2 ≤ m) : Drops (2 ^ k * m + r) := by
  refine ⟨k, hk, ?_⟩
  rw [iterate_T_two_pow_mul_add]
  have h1 := iterate_T_lt_two_mul k r hr
  have h2 : 2 * 3 ^ oddCount k r * m ≤ 2 ^ k * m := Nat.mul_le_mul_right m hj
  have h3 : 2 * 3 ^ oddCount k r ≤ 3 ^ oddCount k r * m := by
    rw [mul_comm]; refine Nat.mul_le_mul_left _ hm
  nlinarith

open Classical in
theorem card_not_drops_le' (k N : ℕ) :
    ((range (2 ^ k * N)).filter fun n => ¬ Drops n).card ≤ (bad' k).card * N + 2 ^ (k + 1) := by
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  set A := (range (2 ^ k * N)).filter fun n => n % 2 ^ k ∈ bad' k
  have hsub : ((range (2 ^ k * N)).filter fun n => ¬ Drops n) ⊆ A ∪ range (2 ^ (k + 1)) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    simp only [mem_union, mem_filter, mem_range, A]
    by_contra hc
    push Not at hc
    obtain ⟨hA, hB⟩ := hc
    have hr : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
    have hgood : 2 * 3 ^ oddCount k (n % 2 ^ k) ≤ 2 ^ k := by
      by_contra h
      refine hA hn.1 ?_
      simp only [bad', mem_filter, mem_range]
      refine ⟨hr, by omega⟩
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · have : 0 < 3 ^ oddCount 0 (n % 2 ^ 0) := pow_pos (by norm_num) _
        simp [oddCount] at hgood
      · refine h
    have hm : 2 ≤ n / 2 ^ k := by
      rw [Nat.le_div_iff_mul_le hpos]
      rw [pow_succ] at hB; omega
    have hd := drops_of_not_bad' hk hr hgood hm
    rw [Nat.div_add_mod] at hd
    refine hn.2 hd
  have hA : A.card ≤ (bad' k).card * N := by
    have hinj : Set.InjOn (fun n => (n / 2 ^ k, n % 2 ^ k)) ↑A := by
      intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      rw [← Nat.div_add_mod a (2 ^ k), ← Nat.div_add_mod b (2 ^ k), h.1, h.2]
    have hmaps : ∀ n ∈ A, (n / 2 ^ k, n % 2 ^ k) ∈ range N ×ˢ bad' k := by
      intro n hn
      simp only [A, mem_filter, mem_range] at hn
      simp only [mem_product, mem_range]
      refine ⟨Nat.div_lt_of_lt_mul hn.1, hn.2⟩
    calc A.card ≤ (range N ×ˢ bad' k).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = (bad' k).card * N := by rw [card_product, card_range, mul_comm]
  calc _ ≤ (A ∪ range (2 ^ (k + 1))).card := card_le_card hsub
    _ ≤ A.card + (range (2 ^ (k + 1))).card := card_union_le _ _
    _ ≤ (bad' k).card * N + 2 ^ (k + 1) := by rw [card_range]; omega


/-! ### The sharper rate (`SESSION 459`) -/

open Classical in
theorem card_not_drops_le_real' (k X : ℕ) :
    (((range X).filter fun n => ¬ Drops n).card : ℝ) ≤
      √2 * rho ^ k * X + √2 * rho ^ k * 2 ^ k + 2 * 2 ^ k := by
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
  have h3 : (((range X).filter fun n => ¬ Drops n).card : ℝ) ≤ (bad' k).card * N + 2 ^ (k + 1) := by
    exact_mod_cast h1.trans (card_not_drops_le' k N)
  have hb : ((bad' k).card : ℝ) ≤ √2 * rho ^ k * 2 ^ k := by
    refine (card_bad'_le k).trans (le_of_eq ?_)
    rw [mul_assoc, ← mul_pow]; congr 2
    have : √2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    simp only [rho]; field_simp
  have hN : ((bad' k).card : ℝ) * N ≤ √2 * rho ^ k * (X + 2 ^ k) := by
    calc ((bad' k).card : ℝ) * N ≤ √2 * rho ^ k * 2 ^ k * N :=
          mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)
      _ = √2 * rho ^ k * ((2 ^ k * N : ℕ) : ℝ) := by push_cast; ring
      _ ≤ √2 * rho ^ k * (X + 2 ^ k) :=
          mul_le_mul_of_nonneg_left hNX (by have := rho_pos; positivity)
  have : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
  linarith

/-- The sharper saving exponent `δ' = log(1/ρ) / log(2/ρ) ≈ 0.048`. -/
noncomputable def delta' : ℝ := Real.log rho⁻¹ / Real.log (2 / rho)

theorem one_lt_two_div_rho : 1 < 2 / rho := by
  have h : rho < 1 := rho_lt_one
  rw [one_lt_div rho_pos]; linarith

theorem delta'_pos : 0 < delta' := by
  unfold delta'
  refine div_pos (Real.log_pos ?_) (Real.log_pos one_lt_two_div_rho)
  rw [one_lt_inv₀ rho_pos]; refine rho_lt_one

theorem two_div_rho_rpow_neg_delta' : (2 / rho) ^ (-delta') = rho := by
  rw [Real.rpow_def_of_pos (by have := rho_pos; positivity), delta', mul_comm, neg_mul,
    div_mul_cancel₀ _ (Real.log_pos one_lt_two_div_rho).ne', Real.log_inv, neg_neg,
    Real.exp_log rho_pos]

open Classical in
/-- **A sharper power saving**: at most `(2 + 2√2)/ρ · X^{1-δ'}` of the `n < X` fail to drop, with
`δ' = log(1/ρ)/log(2/ρ) ≈ 0.048`. -/
theorem card_not_drops_le_rpow' (X : ℕ) (hX : 1 ≤ X) :
    (((range X).filter fun n => ¬ Drops n).card : ℝ) ≤
      (2 + 2 * √2) / rho * (X : ℝ) ^ (1 - delta') := by
  set b : ℝ := 2 / rho
  have hb1 : 1 < b := one_lt_two_div_rho
  have hb0 : 0 < b := by linarith
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  set k := ⌊Real.logb b X⌋₊
  have hlog : 0 ≤ Real.logb b X := Real.logb_nonneg hb1 hXr
  have hk1 : b ^ k ≤ X := by
    rw [← Real.rpow_natCast]
    calc b ^ (k : ℝ) ≤ b ^ (Real.logb b X) :=
          Real.rpow_le_rpow_of_exponent_le hb1.le (Nat.floor_le hlog)
      _ = X := Real.rpow_logb hb0 hb1.ne' hX0
  have hk2 : (X : ℝ) < b ^ (k + 1) := by
    rw [← Real.rpow_natCast]
    calc (X : ℝ) = b ^ (Real.logb b X) := (Real.rpow_logb hb0 hb1.ne' hX0).symm
      _ < b ^ (((k + 1 : ℕ) : ℝ)) := by
          refine Real.rpow_lt_rpow_of_exponent_lt hb1 ?_
          push_cast; refine Nat.lt_floor_add_one _
  have hρ0 := rho_pos
  have hρ1 : rho ≤ 1 := rho_lt_one.le
  have h2k : (2 : ℝ) ^ k ≤ rho ^ k * X := by
    calc (2 : ℝ) ^ k = rho ^ k * b ^ k := by
          rw [← mul_pow]; congr 1; simp only [b]; field_simp
      _ ≤ rho ^ k * X := mul_le_mul_of_nonneg_left hk1 (by positivity)
  have h2kX : (2 : ℝ) ^ k ≤ X := h2k.trans (by
    calc rho ^ k * X ≤ 1 * X := mul_le_mul_of_nonneg_right (pow_le_one₀ hρ0.le hρ1) hX0.le
      _ = X := one_mul _)
  have hρk : rho ^ k ≤ rho⁻¹ * (X : ℝ) ^ (-delta') := by
    have e : rho ^ (k + 1) = (b ^ (k + 1)) ^ (-delta') := by
      rw [← Real.rpow_natCast b, ← Real.rpow_mul hb0.le, mul_comm, Real.rpow_mul hb0.le,
        two_div_rho_rpow_neg_delta', Real.rpow_natCast]
    have : rho ^ (k + 1) ≤ (X : ℝ) ^ (-delta') := by
      rw [e]
      refine Real.rpow_le_rpow_of_nonpos hX0 hk2.le (by linarith [delta'_pos])
    rw [pow_succ] at this
    rw [le_inv_mul_iff₀ hρ0, mul_comm]; refine this
  have hs : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  calc _ ≤ √2 * rho ^ k * X + √2 * rho ^ k * 2 ^ k + 2 * 2 ^ k := card_not_drops_le_real' k X
    _ ≤ √2 * rho ^ k * X + √2 * rho ^ k * X + 2 * (rho ^ k * X) := by
        gcongr
    _ = (2 + 2 * √2) * (rho ^ k * X) := by ring
    _ ≤ (2 + 2 * √2) * (rho⁻¹ * (X : ℝ) ^ (-delta') * X) := by gcongr
    _ = (2 + 2 * √2) / rho * (X : ℝ) ^ (1 - delta') := by
        rw [Real.rpow_sub hX0, Real.rpow_one, Real.rpow_neg hX0.le]; field_simp

/-! ### Almost all orbits go below `3 n^θ`, `θ = log₂(15/8)` (`SESSION 459`) -/

/-- A general tail bound: residues with `A ≤ 3^{oddCount k r}` number at most `(1 + √3)^k / √A`. -/
theorem card_three_pow_ge_mul_sqrt (k : ℕ) (A : ℝ) (hA : 0 < A) :
    (((range (2 ^ k)).filter fun r => A ≤ 3 ^ oddCount k r).card : ℝ) * √A ≤ (1 + √3) ^ k := by
  have hsA : 0 < √A := Real.sqrt_pos.2 hA
  calc _ = ∑ r ∈ range (2 ^ k), (if A ≤ 3 ^ oddCount k r then (1 : ℝ) else 0) * √A := by
        rw [← Finset.sum_mul, Finset.card_filter]; push_cast; rfl
    _ ≤ ∑ r ∈ range (2 ^ k), √3 ^ oddCount k r := by
        refine Finset.sum_le_sum fun r _ => ?_
        split
        · next h =>
          rw [one_mul]
          refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
          rw [Real.sq_sqrt hA.le, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
          refine h
        · rw [zero_mul]; positivity
    _ = (1 + √3) ^ k := sum_pow_oddCount _ k

/-- The exponent `θ = log₂(15/8) ≈ 0.907`. -/
noncomputable def theta : ℝ := Real.logb 2 (15 / 8)

theorem two_pow_rpow_theta (k : ℕ) : ((2 : ℝ) ^ k) ^ theta = (15 / 8) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    theta, Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]

/-- `n` goes below `3 n^θ` at some step. -/
def GoesBelow (n : ℕ) : Prop := ∃ i, (T^[i] n : ℝ) < 3 * (n : ℝ) ^ theta

/-- In the block `[2^k, 2^{k+1})`, `n = 2^k + r` goes below `3 n^θ` at step `k` if `3^j < (15/8)^k`. -/
theorem goesBelow_of_small {k r : ℕ} (hr : r < 2 ^ k) (hj : (3 : ℝ) ^ oddCount k r < (15 / 8) ^ k) :
    GoesBelow (2 ^ k + r) := by
  refine ⟨k, ?_⟩
  have h := iterate_T_two_pow_mul_add k 1 r
  rw [mul_one, mul_one] at h
  have h2 := iterate_T_lt_two_mul k r hr
  have h3 : (T^[k] (2 ^ k + r) : ℝ) < 3 * 3 ^ oddCount k r := by
    rw [h]; push_cast
    have : ((T^[k] r : ℕ) : ℝ) + 1 < 2 * 3 ^ oddCount k r := by exact_mod_cast h2
    linarith
  have h4 : ((15 : ℝ) / 8) ^ k ≤ ((2 ^ k + r : ℕ) : ℝ) ^ theta := by
    rw [← two_pow_rpow_theta]
    refine Real.rpow_le_rpow (by positivity) (by push_cast; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)])
      (by unfold theta; refine Real.logb_nonneg (by norm_num) (by norm_num))
  calc _ < 3 * 3 ^ oddCount k r := h3
    _ ≤ 3 * ((2 ^ k + r : ℕ) : ℝ) ^ theta := by linarith

/-- `c = (1 + √3)/√(15/8)`, the per-block growth of the exceptions; `c < 2`. -/
noncomputable def cθ : ℝ := (1 + √3) / √(15 / 8)

theorem ctheta_lt_two : cθ < 2 := by
  have hs : 0 < √(15 / 8 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  unfold cθ; rw [div_lt_iff₀ hs]
  -- `(1 + √3)^2 = 4 + 2√3 < 7.5 = (2 √(15/8))^2`
  have h3 : √3 < 1.75 := by
    rw [show (1.75 : ℝ) = √(1.75 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have e3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have e15 : √(15 / 8 : ℝ) * √(15 / 8) = 15 / 8 := Real.mul_self_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

theorem one_lt_ctheta : 1 < cθ := by
  have hs : 0 < √(15 / 8 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  unfold cθ; rw [one_lt_div hs]
  have : √(15 / 8 : ℝ) < √4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4 : √(4 : ℝ) = 2 := by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : 1 ≤ √3 := by rw [show (1:ℝ) = √1 by simp]; refine Real.sqrt_le_sqrt (by norm_num)
  linarith

open Classical in
/-- Exceptions in one block: at most `c^k`. -/
theorem card_block_le (k : ℕ) :
    (((Ico (2 ^ k) (2 ^ (k + 1))).filter fun n => ¬ GoesBelow n).card : ℝ) ≤ cθ ^ k := by
  have hA : (0 : ℝ) < (15 / 8) ^ k := by positivity
  set B := (range (2 ^ k)).filter fun r => ((15 : ℝ) / 8) ^ k ≤ 3 ^ oddCount k r
  have hmaps : ∀ n ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun n => ¬ GoesBelow n), n - 2 ^ k ∈ B := by
    intro n hn
    simp only [mem_filter, mem_Ico] at hn
    simp only [B, mem_filter, mem_range]
    have hr : n - 2 ^ k < 2 ^ k := by rw [pow_succ] at hn; omega
    refine ⟨hr, ?_⟩
    by_contra h
    push Not at h
    have := goesBelow_of_small hr h
    rw [Nat.add_sub_cancel' hn.1.1] at this
    refine hn.2 this
  have hinj : Set.InjOn (fun n => n - 2 ^ k)
      ↑((Ico (2 ^ k) (2 ^ (k + 1))).filter fun n => ¬ GoesBelow n) := by
    intro a ha b hb h
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at ha hb
    simp only at h; omega
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  have hB := card_three_pow_ge_mul_sqrt k _ hA
  have hsq : √(((15 : ℝ) / 8) ^ k) = √(15 / 8) ^ k := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) k), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (by norm_num)]
  rw [hsq] at hB
  have hs : 0 < √(15 / 8 : ℝ) ^ k := pow_pos (Real.sqrt_pos.2 (by norm_num)) k
  calc _ ≤ (B.card : ℝ) := by exact_mod_cast hcard
    _ ≤ (1 + √3) ^ k / √(15 / 8) ^ k := by rw [le_div_iff₀ hs]; refine hB
    _ = cθ ^ k := by rw [cθ, div_pow]

open Classical in
/-- **Exceptions below `2^K`**: at most `1 + c^K/(c - 1)`. -/
theorem card_not_goesBelow_le (K : ℕ) :
    (((range (2 ^ K)).filter fun n => ¬ GoesBelow n).card : ℝ) ≤ 1 + cθ ^ K / (cθ - 1) := by
  have hc1 := one_lt_ctheta
  have hsum : ∀ K, (((range (2 ^ K)).filter fun n => ¬ GoesBelow n).card : ℝ) ≤
      1 + ∑ k ∈ range K, cθ ^ k := by
    intro K
    induction K with
    | zero =>
      simp only [pow_zero, range_one, sum_range_zero, add_zero]
      exact_mod_cast (card_filter_le _ _).trans (card_singleton 0).le
    | succ K ih =>
      have hsplit : range (2 ^ (K + 1)) = range (2 ^ K) ∪ Ico (2 ^ K) (2 ^ (K + 1)) := by
        rw [range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (Nat.zero_le _)
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K))]
      rw [hsplit, filter_union, sum_range_succ]
      have := card_union_le ((range (2 ^ K)).filter fun n => ¬ GoesBelow n)
        ((Ico (2 ^ K) (2 ^ (K + 1))).filter fun n => ¬ GoesBelow n)
      have h' : (((range (2 ^ K)).filter (fun n => ¬ GoesBelow n) ∪
          (Ico (2 ^ K) (2 ^ (K + 1))).filter fun n => ¬ GoesBelow n).card : ℝ) ≤
          ((range (2 ^ K)).filter fun n => ¬ GoesBelow n).card +
          ((Ico (2 ^ K) (2 ^ (K + 1))).filter fun n => ¬ GoesBelow n).card := by exact_mod_cast this
      linarith [card_block_le K]
  refine (hsum K).trans ?_
  have hg := geom_sum_eq hc1.ne' K
  have : ∑ k ∈ range K, cθ ^ k ≤ cθ ^ K / (cθ - 1) := by
    rw [hg]; refine div_le_div_of_nonneg_right (by linarith) (by linarith)
  linarith

open Classical in
/-- **Almost all orbits go below `3 n^θ`**, `θ = log₂(15/8) ≈ 0.907`: the proportion of `n < X` with some
`T^i n < 3 n^θ` tends to `1`. -/
theorem tendsto_density_goesBelow :
    Tendsto (fun X : ℕ => (((range X).filter GoesBelow).card : ℝ) / X) atTop (𝓝 1) := by
  have hc1 := one_lt_ctheta
  have hc2 := ctheta_lt_two
  set q := cθ / 2
  have hq0 : 0 ≤ q := by simp only [q]; linarith
  have hq1 : q < 1 := by simp only [q]; linarith
  rw [tendsto_order]
  constructor
  · intro a ha
    set ε := 1 - a
    have hε : 0 < ε := by simp only [ε]; linarith
    obtain ⟨K0, hK0⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε * (cθ - 1) / 4) hq1
    obtain ⟨X1, hX1⟩ := exists_nat_gt (4 / ε)
    filter_upwards [eventually_ge_atTop (2 ^ K0 + X1 + 1)] with X hX
    replace hX : 2 ^ K0 + X1 + 1 ≤ X := hX
    have hXpos : 0 < X := Nat.lt_of_lt_of_le (Nat.succ_pos _) hX
    have hXr : (0 : ℝ) < X := by exact_mod_cast hXpos
    set K := Nat.log 2 X + 1
    have hXK : X < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) X
    have hKX : 2 ^ K ≤ 2 * X := by
      have := Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
      simp only [K, pow_succ]; omega
    have hK0K : K0 ≤ K := by
      have : 2 ^ K0 < 2 ^ K := lt_of_le_of_lt (by omega) hXK
      exact_mod_cast (Nat.pow_lt_pow_iff_right (by norm_num)).1 this |>.le
    -- exceptions below `X`
    have hex : (((range X).filter fun n => ¬ GoesBelow n).card : ℝ) ≤ 1 + cθ ^ K / (cθ - 1) :=
      le_trans (by exact_mod_cast card_le_card (filter_subset_filter _ (range_subset_range.2 hXK.le)))
        (card_not_goesBelow_le K)
    have hcK : cθ ^ K / (cθ - 1) ≤ ε / 2 * X := by
      have e : cθ ^ K = q ^ K * 2 ^ K := by rw [← mul_pow]; congr 1; simp only [q]; ring
      have hqK : q ^ K ≤ q ^ K0 := pow_le_pow_of_le_one hq0 hq1.le hK0K
      have h2K : ((2 : ℝ) ^ K) ≤ 2 * X := by exact_mod_cast hKX
      rw [div_le_iff₀ (by linarith), e]
      calc q ^ K * 2 ^ K ≤ (ε * (cθ - 1) / 4) * (2 * X) :=
            mul_le_mul (hqK.trans hK0.le) h2K (by positivity) (by positivity)
        _ = ε / 2 * X * (cθ - 1) := by ring
    have h1 : (1 : ℝ) < ε / 2 * X := by
      have : (4 / ε : ℝ) < X := lt_of_lt_of_le hX1 (by exact_mod_cast (le_trans (Nat.le_add_left X1 (2 ^ K0)) (Nat.le_of_succ_le hX)))
      rw [div_lt_iff₀ hε] at this; linarith
    have hsplit : (((range X).filter GoesBelow).card : ℝ) =
        X - (((range X).filter fun n => ¬ GoesBelow n).card : ℝ) := by
      have := card_filter_add_card_filter_not (s := range X) (p := GoesBelow)
      rw [card_range] at this
      have h' : (((range X).filter GoesBelow).card : ℝ) +
          ((range X).filter fun n => ¬ GoesBelow n).card = X := by exact_mod_cast this
      linarith
    rw [lt_div_iff₀ hXr, hsplit]
    simp only [ε] at h1 hcK
    nlinarith
  · intro a ha
    refine Eventually.of_forall fun X => lt_of_le_of_lt ?_ ha
    rcases Nat.eq_zero_or_pos X with rfl | hX
    · simp
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast (card_filter_le _ _).trans (card_range X).le

end TerrasEverett

end Riemann.Collatz
