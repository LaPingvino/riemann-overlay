/-
# Collatz: almost all orbits go below `3 n^θ` for any `θ > log 3/log 4` (Korec's exponent)

Sharpens `tendsto_density_goesBelow` (`θ = log₂(15/8) ≈ 0.907`) of `Riemann.Collatz` by freeing the tilt.

* `card_three_pow_ge_mul_rpow`: for real `s ≥ 0`, the residues `r < 2^k` with `A ≤ 3^{oddCount k r}` number
  at most `(1 + 3^s)^k / A^s` (the case `s = 1/2` is `card_three_pow_ge_mul_sqrt`).
* `GoesBelowAt θ n`: some `T^i n < 3 n^θ`. `goesBelowAt_of_small`, `card_block_le_at`: in the block
  `[2^k, 2^{k+1})` at most `c^k` fail, `c = (1 + 3^s)/2^{θ s}`.
* `tendsto_density_of_block`: any predicate whose block exceptions are at most `c^k` with `1 < c < 2`
  holds on a set of density `1`.
* the tilt condition `1 + 3^s < 2 · 2^{θ s}` for some `s ≥ 0` gives density `1` (inside `tendsto_density_goesBelowAt_of_lt`).
* `exists_tilt`, `tendsto_density_goesBelowAt_of_lt`: such an `s` exists for each `θ > log 3/log 4 ≈ 0.7925`
  (take `s` small: `3^s ≤ 1 + s log 3 + (s log 3)^2` against `2^{θ s} ≥ 1 + θ s log 2`).
  The optimal `θ` at tilt `s` is `log₂((1 + 3^s)/2)/s`, increasing in `s`, with limit `log 3/log 4` at `0`.
* `tendsto_density_goesBelowAt_four_fifths`: the instance `θ = 4/5` (as `3^5 = 243 < 256 = 4^4`).
-/
import Riemann.Collatz

namespace Riemann.Collatz

open Finset Filter Topology

/-- A tilted tail bound: residues with `A ≤ 3^{oddCount k r}` number at most `(1 + 3^s)^k / A^s`. -/
theorem card_three_pow_ge_mul_rpow (k : ℕ) (A s : ℝ) (hA : 0 < A) (hs : 0 ≤ s) :
    (((range (2 ^ k)).filter fun r => A ≤ 3 ^ oddCount k r).card : ℝ) * A ^ s ≤
      (1 + (3 : ℝ) ^ s) ^ k := by
  calc _ = ∑ r ∈ range (2 ^ k), (if A ≤ 3 ^ oddCount k r then (1 : ℝ) else 0) * A ^ s := by
        rw [← Finset.sum_mul, Finset.card_filter]; push_cast; rfl
    _ ≤ ∑ r ∈ range (2 ^ k), ((3 : ℝ) ^ s) ^ oddCount k r := by
        refine Finset.sum_le_sum fun r _ => ?_
        split
        · next h =>
          rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
          refine Real.rpow_le_rpow hA.le h hs
        · rw [zero_mul]; positivity
    _ = _ := sum_pow_oddCount _ k

/-- `n` goes below `3 n^θ` at some step. -/
def GoesBelowAt (θ : ℝ) (n : ℕ) : Prop := ∃ i, (T^[i] n : ℝ) < 3 * (n : ℝ) ^ θ

/-- In the block `[2^k, 2^{k+1})`, `n = 2^k + r` goes below `3 n^θ` at step `k` if `3^j < (2^θ)^k`. -/
theorem goesBelowAt_of_small {θ : ℝ} (hθ : 0 ≤ θ) {k r : ℕ} (hr : r < 2 ^ k)
    (hj : (3 : ℝ) ^ oddCount k r < ((2 : ℝ) ^ θ) ^ k) : GoesBelowAt θ (2 ^ k + r) := by
  refine ⟨k, ?_⟩
  have h := iterate_T_two_pow_mul_add k 1 r
  rw [mul_one, mul_one] at h
  have h2 := iterate_T_lt_two_mul k r hr
  have h3 : (T^[k] (2 ^ k + r) : ℝ) < 3 * 3 ^ oddCount k r := by
    rw [h]; push_cast
    have : ((T^[k] r : ℕ) : ℝ) + 1 < 2 * 3 ^ oddCount k r := by exact_mod_cast h2
    linarith
  have h4 : ((2 : ℝ) ^ θ) ^ k ≤ ((2 ^ k + r : ℕ) : ℝ) ^ θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
    refine Real.rpow_le_rpow (by positivity)
      (by push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) hθ
  calc _ < 3 * 3 ^ oddCount k r := h3
    _ ≤ 3 * ((2 ^ k + r : ℕ) : ℝ) ^ θ := by linarith

open Classical in
/-- Exceptions in one block: at most `((1 + 3^s)/2^{θ s})^k`. -/
theorem card_block_le_at {θ s : ℝ} (hθ : 0 ≤ θ) (hs : 0 ≤ s) (k : ℕ) :
    (((Ico (2 ^ k) (2 ^ (k + 1))).filter fun n => ¬ GoesBelowAt θ n).card : ℝ) ≤
      ((1 + (3 : ℝ) ^ s) / (2 : ℝ) ^ (θ * s)) ^ k := by
  have hA : (0 : ℝ) < ((2 : ℝ) ^ θ) ^ k := by positivity
  set B := (range (2 ^ k)).filter fun r => ((2 : ℝ) ^ θ) ^ k ≤ 3 ^ oddCount k r
  have hmaps : ∀ n ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun n => ¬ GoesBelowAt θ n),
      n - 2 ^ k ∈ B := by
    intro n hn
    simp only [mem_filter, mem_Ico] at hn
    simp only [B, mem_filter, mem_range]
    have hr : n - 2 ^ k < 2 ^ k := by rw [pow_succ] at hn; omega
    refine ⟨hr, ?_⟩
    by_contra h
    push Not at h
    have := goesBelowAt_of_small hθ hr h
    rw [Nat.add_sub_cancel' hn.1.1] at this
    refine hn.2 this
  have hinj : Set.InjOn (fun n => n - 2 ^ k)
      ↑((Ico (2 ^ k) (2 ^ (k + 1))).filter fun n => ¬ GoesBelowAt θ n) := by
    intro a ha b hb h
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at ha hb
    simp only at h; omega
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  have hB := card_three_pow_ge_mul_rpow k _ s hA hs
  have hAs : (((2 : ℝ) ^ θ) ^ k) ^ s = ((2 : ℝ) ^ (θ * s)) ^ k := by
    have e1 : ((2 : ℝ) ^ θ) ^ k = (2 : ℝ) ^ (θ * k) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have e2 : ((2 : ℝ) ^ (θ * s)) ^ k = (2 : ℝ) ^ (θ * s * k) := by
      rw [Real.rpow_mul (by norm_num) (θ * s), Real.rpow_natCast]
    rw [e1, e2, ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [hAs] at hB
  have hpos : 0 < ((2 : ℝ) ^ (θ * s)) ^ k := by positivity
  calc _ ≤ (B.card : ℝ) := by exact_mod_cast hcard
    _ ≤ (1 + (3 : ℝ) ^ s) ^ k / ((2 : ℝ) ^ (θ * s)) ^ k := by rw [le_div_iff₀ hpos]; refine hB
    _ = _ := by rw [div_pow]

open Classical in
/-- Block exceptions at most `c^k` (`c > 1`) give at most `1 + c^K/(c - 1)` exceptions below `2^K`. -/
theorem card_not_le_of_block {P : ℕ → Prop} {c : ℝ} (hc1 : 1 < c)
    (hb : ∀ k, (((Ico (2 ^ k) (2 ^ (k + 1))).filter fun n => ¬ P n).card : ℝ) ≤ c ^ k) (K : ℕ) :
    (((range (2 ^ K)).filter fun n => ¬ P n).card : ℝ) ≤ 1 + c ^ K / (c - 1) := by
  have hsum : ∀ K, (((range (2 ^ K)).filter fun n => ¬ P n).card : ℝ) ≤
      1 + ∑ k ∈ range K, c ^ k := by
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
      have := card_union_le ((range (2 ^ K)).filter fun n => ¬ P n)
        ((Ico (2 ^ K) (2 ^ (K + 1))).filter fun n => ¬ P n)
      have h' : (((range (2 ^ K)).filter (fun n => ¬ P n) ∪
          (Ico (2 ^ K) (2 ^ (K + 1))).filter fun n => ¬ P n).card : ℝ) ≤
          ((range (2 ^ K)).filter fun n => ¬ P n).card +
          ((Ico (2 ^ K) (2 ^ (K + 1))).filter fun n => ¬ P n).card := by exact_mod_cast this
      linarith [hb K]
  refine (hsum K).trans ?_
  have hg := geom_sum_eq hc1.ne' K
  have : ∑ k ∈ range K, c ^ k ≤ c ^ K / (c - 1) := by
    rw [hg]; refine div_le_div_of_nonneg_right (by linarith) (by linarith)
  linarith

open Classical in
/-- **Density one from block bounds**: if the exceptions to `P` in `[2^k, 2^{k+1})` number at most `c^k`
with `1 < c < 2`, the proportion of `n < X` satisfying `P` tends to `1`. -/
theorem tendsto_density_of_block {P : ℕ → Prop} {c : ℝ} (hc1 : 1 < c) (hc2 : c < 2)
    (hb : ∀ k, (((Ico (2 ^ k) (2 ^ (k + 1))).filter fun n => ¬ P n).card : ℝ) ≤ c ^ k) :
    Tendsto (fun X : ℕ => (((range X).filter P).card : ℝ) / X) atTop (𝓝 1) := by
  set q := c / 2
  have hq0 : 0 ≤ q := by simp only [q]; linarith
  have hq1 : q < 1 := by simp only [q]; linarith
  rw [tendsto_order]
  constructor
  · intro a ha
    set ε := 1 - a
    have hε : 0 < ε := by simp only [ε]; linarith
    obtain ⟨K0, hK0⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε * (c - 1) / 4) hq1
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
    have hex : (((range X).filter fun n => ¬ P n).card : ℝ) ≤ 1 + c ^ K / (c - 1) :=
      le_trans (by exact_mod_cast card_le_card (filter_subset_filter _ (range_subset_range.2 hXK.le)))
        (card_not_le_of_block hc1 hb K)
    have hcK : c ^ K / (c - 1) ≤ ε / 2 * X := by
      have e : c ^ K = q ^ K * 2 ^ K := by rw [← mul_pow]; congr 1; simp only [q]; ring
      have hqK : q ^ K ≤ q ^ K0 := pow_le_pow_of_le_one hq0 hq1.le hK0K
      have h2K : ((2 : ℝ) ^ K) ≤ 2 * X := by exact_mod_cast hKX
      rw [div_le_iff₀ (by linarith), e]
      calc q ^ K * 2 ^ K ≤ (ε * (c - 1) / 4) * (2 * X) :=
            mul_le_mul (hqK.trans hK0.le) h2K (by positivity) (by positivity)
        _ = ε / 2 * X * (c - 1) := by ring
    have h1 : (1 : ℝ) < ε / 2 * X := by
      have : (4 / ε : ℝ) < X := lt_of_lt_of_le hX1
        (by exact_mod_cast (le_trans (Nat.le_add_left X1 (2 ^ K0)) (Nat.le_of_succ_le hX)))
      rw [div_lt_iff₀ hε] at this; linarith
    have hsplit : (((range X).filter P).card : ℝ) =
        X - (((range X).filter fun n => ¬ P n).card : ℝ) := by
      have := card_filter_add_card_filter_not (s := range X) (p := P)
      rw [card_range] at this
      have h' : (((range X).filter P).card : ℝ) +
          ((range X).filter fun n => ¬ P n).card = X := by exact_mod_cast this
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

/-- For `θ > log 3/log 4` a small tilt `s > 0` has `1 + 3^s < 2 · 2^{θ s}`. -/
theorem exists_tilt {θ : ℝ} (hθ : Real.log 3 / Real.log 4 < θ) :
    ∃ s : ℝ, 0 < s ∧ 1 + (3 : ℝ) ^ s < 2 * (2 : ℝ) ^ (θ * s) := by
  set L3 := Real.log 3
  set L2 := Real.log 2
  have hL3 : 0 < L3 := Real.log_pos (by norm_num)
  have hL2 : 0 < L2 := Real.log_pos (by norm_num)
  have hL4 : Real.log 4 = 2 * L2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [hL4, div_lt_iff₀ (by positivity)] at hθ
  set d := 2 * θ * L2 - L3
  have hd : 0 < d := by simp only [d]; linarith
  set s := min (1 / L3) (d / L3 ^ 2) / 2
  have hs0 : 0 < s := by positivity
  have hs1 : s * L3 ≤ 1 := by
    have : s ≤ 1 / L3 := by
      have := min_le_left (1 / L3) (d / L3 ^ 2)
      simp only [s]; linarith [lt_min (by positivity : 0 < 1 / L3) (by positivity : 0 < d / L3 ^ 2)]
    rw [le_div_iff₀ hL3] at this; linarith
  have hs2 : s * L3 ^ 2 < d := by
    have : s < d / L3 ^ 2 := by
      have := min_le_right (1 / L3) (d / L3 ^ 2)
      simp only [s]; linarith [lt_min (by positivity : 0 < 1 / L3) (by positivity : 0 < d / L3 ^ 2)]
    rwa [lt_div_iff₀ (by positivity)] at this
  refine ⟨s, hs0, ?_⟩
  have e3 : (3 : ℝ) ^ s = Real.exp (s * L3) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have e2 : (2 : ℝ) ^ (θ * s) = Real.exp (L2 * (θ * s)) := Real.rpow_def_of_pos (by norm_num) _
  have hx : |s * L3| ≤ 1 := by rw [abs_of_pos (by positivity)]; refine hs1
  have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2
  have h2 := Real.add_one_le_exp (L2 * (θ * s))
  have hsq : (s * L3) ^ 2 < s * d := by
    have := mul_lt_mul_of_pos_left hs2 hs0
    nlinarith
  rw [e3, e2]
  simp only [d] at hsq
  nlinarith

open Classical in
/-- **Korec's exponent**: for each `θ > log 3/log 4 ≈ 0.7925`, the proportion of `n < X` with some
`T^i n < 3 n^θ` tends to `1`. -/
theorem tendsto_density_goesBelowAt_of_lt {θ : ℝ} (hθ : Real.log 3 / Real.log 4 < θ) :
    Tendsto (fun X : ℕ => (((range X).filter (GoesBelowAt θ)).card : ℝ) / X) atTop (𝓝 1) := by
  have h0 : 0 ≤ Real.log 3 / Real.log 4 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  obtain ⟨s, hs, hc⟩ := exists_tilt hθ
  have hθ0 : 0 ≤ θ := by linarith
  replace hs := hs.le
  set c := (1 + (3 : ℝ) ^ s) / (2 : ℝ) ^ (θ * s)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (θ * s) := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hc2 : c < 2 := by rw [div_lt_iff₀ h2]; linarith
  refine tendsto_density_of_block (c := max c (3 / 2)) (lt_max_of_lt_right (by norm_num)) (max_lt hc2 (by norm_num))
    fun k => (card_block_le_at hθ0 hs k).trans (pow_le_pow_left₀ hc0 (le_max_left _ _) k)

/-- `log 3/log 4 < 4/5`, as `3^5 = 243 < 256 = 4^4`. -/
theorem log_three_div_log_four_lt : Real.log 3 / Real.log 4 < 4 / 5 := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ h4]
  have : Real.log ((3 : ℝ) ^ 5) < Real.log ((4 : ℝ) ^ 4) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith

open Classical in
/-- **Almost all orbits go below `3 n^{4/5}`**. -/
theorem tendsto_density_goesBelowAt_four_fifths :
    Tendsto (fun X : ℕ => (((range X).filter (GoesBelowAt (4 / 5))).card : ℝ) / X) atTop (𝓝 1) :=
  tendsto_density_goesBelowAt_of_lt log_three_div_log_four_lt

end Riemann.Collatz
