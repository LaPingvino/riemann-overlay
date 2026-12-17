import Mathlib

/-!
# Tao's holding time (Lemma 7.6) (`SESSION 468`)

This follows Tao, *Almost all orbits of the Collatz map attain almost bounded values* (arXiv:1909.03562), §7.3. The pair sums
`b_j = a_{2j−1} + a_{2j}` are i.i.d. with the `Pascal` law `P(b) = (b−1)/2^b` (`pascal`). `Hold = (j, b_{[1,j]})` at the first `j` with
`b_j = 3`. `hold j l` is its law, defined recursively: `hold 1 = δ_3/4`, and `hold (j+1) = Pascal' ∗ hold j` in `l`, where `Pascal'` is
`Pascal` with `b = 3` removed.

* `hasSum_pascal_mul_pow`: `Σ_b P(b) y^b = y²/(2−y)²`. `hasSum_mul_pascal`: `E Pascal = 4`.
* `hasSum_hold_mul_pow`: `Σ_l hold (j+1) l y^l = (y³/4) R(y)^j` with `R(y) = y²/(2−y)² − y³/4`.
* **Lemma 7.6**: `hasSum_hold_prod` (a probability law), `hasSum_hold_mean_fst` and `hasSum_hold_mean_snd` (mean `(4, 16)`),
  `summable_hold_mul_exp` (exponential tail with base `21/20`, from `(21/20)·R(21/20) < 1`), and `hold_pos` (non-degeneracy).

Tao uses Lemma 7.6 to feed Lemma 2.2 (a local limit theorem), which Mathlib does not have. That is the next wall (`LEADS 467`).
-/

namespace Riemann.Collatz.Tao.Hold

open Finset

/-- Tao's `Pascal` law: `P(b) = (b − 1)/2^b`, the law of `a_1 + a_2` for independent `Geom(2)` variables. -/
noncomputable def pascal (b : ℕ) : ℝ := ((b - 1 : ℕ) : ℝ) / 2 ^ b

theorem pascal_nonneg (b : ℕ) : 0 ≤ pascal b := by unfold pascal; positivity

/-- The generating function: `Σ_b P(b) y^b = y²/(2 − y)²` for `0 ≤ y < 2`. -/
theorem hasSum_pascal_mul_pow {y : ℝ} (hy0 : 0 ≤ y) (hy : y < 2) :
    HasSum (fun b => pascal b * y ^ b) (y ^ 2 / (2 - y) ^ 2) := by
  set r := y / 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr]; linarith
  have hn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact_mod_cast hr1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h2 := hasSum_geometric_of_lt_one hr0 hr1
  have h3 := hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  have := (h1.sub h2).add h3
  have key : (fun b : ℕ => pascal b * y ^ b) = fun b : ℕ => (b : ℝ) * r ^ b - r ^ b + (if b = 0 then 1 else 0) := by
    funext b
    simp only [pascal, hr, div_pow]
    rcases b with _ | b
    · simp
    · simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, add_zero]
      have h2b : (2 : ℝ) ^ (b + 1) ≠ 0 := by positivity
      field_simp
      push_cast; ring
  rw [key]
  have h1r : (1 : ℝ) - r ≠ 0 := by linarith
  have h2y : (2 : ℝ) - y ≠ 0 := by linarith
  have hv : r / (1 - r) ^ 2 - (1 - r)⁻¹ + 1 = y ^ 2 / (2 - y) ^ 2 := by
    rw [hr]; field_simp; ring
  rw [← hv]; refine this

/-- `Σ_b P(b) = 1`. -/
theorem hasSum_pascal : HasSum pascal 1 := by
  have := hasSum_pascal_mul_pow (y := 1) (by norm_num) (by norm_num)
  simp only [one_pow, mul_one] at this
  norm_num at this; refine this

/-- `E Pascal = Σ_b b P(b) = 4`. -/
theorem hasSum_mul_pascal : HasSum (fun b : ℕ => (b : ℝ) * pascal b) 4 := by
  have hc := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 (r := 1 / 2) (by norm_num)
  -- Σ_n C(n+2,2) (1/2)^n = 8; the shifted series is Σ_b C(b,2) (1/2)^b = 2
  have hs : HasSum (fun b : ℕ => ((b.choose 2 : ℕ) : ℝ) * (1 / 2) ^ b) 2 := by
    rw [← hasSum_nat_add_iff' 2]
    have e : (fun n : ℕ => (((n + 2).choose 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 2)) =
        fun n => (1 / 4) * ((((n + 2).choose 2 : ℕ) : ℝ) * (1 / 2) ^ n) := by
      funext n; rw [pow_add]; ring
    have hv : (2 : ℝ) - ∑ i ∈ range 2, ((i.choose 2 : ℕ) : ℝ) * (1 / 2) ^ i = 1 / 4 * (1 / (1 - 1 / 2) ^ (2 + 1)) := by
      simp [Finset.sum_range_succ]; norm_num
    rw [hv, e]; refine hc.mul_left (1 / 4)
  have e2 : (fun b : ℕ => (b : ℝ) * pascal b) = fun b : ℕ => 2 * (((b.choose 2 : ℕ) : ℝ) * (1 / 2) ^ b) := by
    funext b
    simp only [pascal]
    rcases b with _ | b
    · simp
    · rw [Nat.choose_two_right]
      simp only [Nat.add_sub_cancel]
      have hd : 2 ∣ (b + 1) * b := by
        rcases Nat.even_or_odd b with ⟨k, hk⟩ | ⟨k, hk⟩
        · refine ⟨(b + 1) * k, by subst hk; ring⟩
        · refine ⟨(k + 1) * b, by subst hk; ring⟩
      rw [Nat.cast_div hd (by norm_num), one_div_pow]
      push_cast; field_simp
  rw [e2, show (4 : ℝ) = 2 * 2 by norm_num]; refine hs.mul_left 2


/-- `Pascal'`: `Pascal` with the value `b = 3` removed (mass `3/4`). -/
noncomputable def pascal' (b : ℕ) : ℝ := if b = 3 then 0 else pascal b

theorem pascal'_nonneg (b : ℕ) : 0 ≤ pascal' b := by
  unfold pascal'; split_ifs
  · refine le_rfl
  · refine pascal_nonneg b

theorem pascal_three : pascal 3 = 1 / 4 := by norm_num [pascal]

/-- `R(y) = Σ_b P'(b) y^b = y²/(2−y)² − y³/4`. -/
noncomputable def R (y : ℝ) : ℝ := y ^ 2 / (2 - y) ^ 2 - y ^ 3 / 4

theorem hasSum_pascal'_mul_pow {y : ℝ} (hy0 : 0 ≤ y) (hy : y < 2) :
    HasSum (fun b : ℕ => pascal' b * y ^ b) (R y) := by
  have h := (hasSum_pascal_mul_pow hy0 hy).sub (hasSum_ite_eq 3 (y ^ 3 / 4))
  have e : (fun b : ℕ => pascal' b * y ^ b) = fun b : ℕ => pascal b * y ^ b - if b = 3 then y ^ 3 / 4 else 0 := by
    funext b; unfold pascal'; split_ifs with hb
    · subst hb; rw [pascal_three]; ring
    · ring
  rw [e]; refine h

theorem hasSum_mul_pascal' : HasSum (fun b : ℕ => (b : ℝ) * pascal' b) (13 / 4) := by
  have h := hasSum_mul_pascal.sub (hasSum_ite_eq 3 (3 / 4 : ℝ))
  have e : (fun b : ℕ => (b : ℝ) * pascal' b) = fun b : ℕ => (b : ℝ) * pascal b - if b = 3 then (3 / 4 : ℝ) else 0 := by
    funext b; unfold pascal'; split_ifs with hb
    · subst hb; rw [pascal_three]; norm_num
    · ring
  rw [e]; norm_num at h ⊢; refine h

/-- The law of Tao's holding time `Hold = (j, b_{[1,j]})`, `j` the first index with `b_j = 3`:
`hold 1 l = [l = 3]/4`, and `hold (j+1) = Pascal' ∗ hold j` in the second coordinate. -/
noncomputable def hold : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, l => if l = 3 then 1 / 4 else 0
  | j + 2, l => ∑ kl ∈ antidiagonal l, pascal' kl.1 * hold (j + 1) kl.2

theorem hold_nonneg : ∀ j l, 0 ≤ hold j l
  | 0, _ => le_rfl
  | 1, l => by unfold hold; split_ifs <;> norm_num
  | j + 2, l => Finset.sum_nonneg fun kl _ => mul_nonneg (pascal'_nonneg _) (hold_nonneg (j + 1) _)

/-- Cauchy product of two nonnegative series with known sums. -/
theorem hasSum_antidiagonal {f g : ℕ → ℝ} {a b : ℝ} (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n)
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun n => ∑ kl ∈ antidiagonal n, f kl.1 * g kl.2) (a * b) := by
  have hf' : Summable fun n => ‖f n‖ := by simpa [Real.norm_eq_abs, abs_of_nonneg (hf0 _)] using hf.summable
  have hg' : Summable fun n => ‖g n‖ := by simpa [Real.norm_eq_abs, abs_of_nonneg (hg0 _)] using hg.summable
  have hs := summable_sum_mul_antidiagonal_of_summable_norm' hf' hf.summable hg' hg.summable
  have he := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf' hg'
  rw [hf.tsum_eq, hg.tsum_eq] at he
  rw [he]; refine hs.hasSum

/-- The generating function of the `j`-th slice: `Σ_l hold (j+1) l y^l = (y³/4) R(y)^j`. -/
theorem hasSum_hold_mul_pow {y : ℝ} (hy0 : 0 ≤ y) (hy : y < 2) :
    ∀ j : ℕ, HasSum (fun l : ℕ => hold (j + 1) l * y ^ l) (y ^ 3 / 4 * R y ^ j)
  | 0 => by
    have e : (fun l : ℕ => hold 1 l * y ^ l) = fun l : ℕ => if l = 3 then y ^ 3 / 4 else 0 := by
      funext l; simp only [hold]; split_ifs with h
      · subst h; ring
      · ring
    rw [e, pow_zero, mul_one]; refine hasSum_ite_eq 3 _
  | j + 1 => by
    have h := hasSum_antidiagonal (fun b => mul_nonneg (pascal'_nonneg b) (pow_nonneg hy0 b))
      (fun l => mul_nonneg (hold_nonneg (j + 1) l) (pow_nonneg hy0 l))
      (hasSum_pascal'_mul_pow hy0 hy) (hasSum_hold_mul_pow hy0 hy j)
    have e : (fun l : ℕ => hold (j + 1 + 1) l * y ^ l) =
        fun n => ∑ kl ∈ antidiagonal n, pascal' kl.1 * y ^ kl.1 * (hold (j + 1) kl.2 * y ^ kl.2) := by
      funext n
      simp only [hold, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
      rw [← hkl, pow_add]; ring
    rw [e, show y ^ 3 / 4 * R y ^ (j + 1) = R y * (y ^ 3 / 4 * R y ^ j) by ring]; refine h

/-- The `j`-th slice has mass `(1/4)(3/4)^j`. -/
theorem hasSum_hold (j : ℕ) : HasSum (fun l : ℕ => hold (j + 1) l) (1 / 4 * (3 / 4) ^ j) := by
  have h := hasSum_hold_mul_pow (y := 1) (by norm_num) (by norm_num) j
  simp only [one_pow, mul_one] at h
  have hR : R 1 = 3 / 4 := by norm_num [R]
  rw [hR] at h; refine h

/-- The `j`-th slice has first `l`-moment `(1/4)(3/4)^j (3 + 13j/3)`. -/
theorem hasSum_mul_hold : ∀ j : ℕ,
    HasSum (fun l : ℕ => (l : ℝ) * hold (j + 1) l) (1 / 4 * (3 / 4) ^ j * (3 + 13 * j / 3))
  | 0 => by
    have e : (fun l : ℕ => (l : ℝ) * hold 1 l) = fun l : ℕ => if l = 3 then (3 / 4 : ℝ) else 0 := by
      funext l; simp only [hold]; split_ifs with h
      · subst h; norm_num
      · ring
    rw [e]; norm_num; refine hasSum_ite_eq 3 _
  | j + 1 => by
    have h1 := hasSum_antidiagonal (fun b => mul_nonneg (Nat.cast_nonneg b) (pascal'_nonneg b))
      (fun l => hold_nonneg (j + 1) l) hasSum_mul_pascal' (hasSum_hold j)
    have hp : HasSum pascal' (3 / 4) := by
      have := hasSum_pascal'_mul_pow (y := 1) (by norm_num) (by norm_num)
      simp only [one_pow, mul_one] at this
      have hR : R 1 = 3 / 4 := by norm_num [R]
      rwa [hR] at this
    have h2 := hasSum_antidiagonal pascal'_nonneg
      (fun l => mul_nonneg (Nat.cast_nonneg l) (hold_nonneg (j + 1) l)) hp (hasSum_mul_hold j)
    have e : (fun l : ℕ => (l : ℝ) * hold (j + 1 + 1) l) = fun n : ℕ =>
        (∑ kl ∈ antidiagonal n, ((kl.1 : ℕ) : ℝ) * pascal' kl.1 * hold (j + 1) kl.2) +
        ∑ kl ∈ antidiagonal n, pascal' kl.1 * ((kl.2 : ℝ) * hold (j + 1) kl.2) := by
      funext n
      simp only [hold, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
      rw [← hkl]; push_cast; ring
    rw [e]
    have hv : 1 / 4 * (3 / 4 : ℝ) ^ (j + 1) * (3 + 13 * ((j + 1 : ℕ) : ℝ) / 3) =
        13 / 4 * (1 / 4 * (3 / 4) ^ j) + 3 / 4 * (1 / 4 * (3 / 4) ^ j * (3 + 13 * (j : ℝ) / 3)) := by
      push_cast; ring
    rw [hv]; refine h1.add h2


theorem hold_zero (l : ℕ) : hold 0 l = 0 := rfl

/-- Iterated sums over `j` of a function vanishing at `j = 0`. -/
theorem hasSum_succ_iff {F : ℕ → ℝ} (h0 : F 0 = 0) {a : ℝ} : HasSum (fun j => F (j + 1)) a → HasSum F a := by
  intro h
  rw [← hasSum_nat_add_iff' 1]; simpa [h0] using h

/-- **Lemma 7.6, mass**: `Hold` is a probability law on `ℕ × ℕ`. -/
theorem hasSum_hold_prod : HasSum (fun p : ℕ × ℕ => hold p.1 p.2) 1 := by
  have hfib : ∀ j, HasSum (fun l => hold j l) (if j = 0 then 0 else 1 / 4 * (3 / 4) ^ (j - 1)) := by
    intro j; rcases j with _ | j
    · simp only [hold_zero, if_true]; refine hasSum_zero
    · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]; refine hasSum_hold j
  have hgeo : HasSum (fun j : ℕ => 1 / 4 * (3 / 4 : ℝ) ^ j) 1 := by
    have := (hasSum_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 4)
    norm_num at this ⊢; refine this
  have hout : HasSum (fun j : ℕ => if j = 0 then (0 : ℝ) else 1 / 4 * (3 / 4) ^ (j - 1)) 1 :=
    hasSum_succ_iff (by simp) (by simpa using hgeo)
  have hs : Summable (fun p : ℕ × ℕ => hold p.1 p.2) := by
    rw [summable_prod_of_nonneg (fun p => hold_nonneg p.1 p.2)]
    refine ⟨fun j => (hfib j).summable, ?_⟩
    have : (fun j => ∑' l, hold j l) = fun j => if j = 0 then (0 : ℝ) else 1 / 4 * (3 / 4) ^ (j - 1) :=
      funext fun j => (hfib j).tsum_eq
    rw [this]; refine hout.summable
  have ht := hs.tsum_prod
  have : (fun j => ∑' l, hold j l) = fun j => if j = 0 then (0 : ℝ) else 1 / 4 * (3 / 4) ^ (j - 1) :=
    funext fun j => (hfib j).tsum_eq
  simp only [this, hout.tsum_eq] at ht
  rw [← ht]; refine hs.hasSum

/-- **Lemma 7.6, mean in `j`**: `E j = 4` (`j` has law `Geom(4)`). -/
theorem hasSum_hold_mean_fst : HasSum (fun j : ℕ => (j : ℝ) * ∑' l, hold j l) 4 := by
  refine hasSum_succ_iff (by simp) ?_
  have e : (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * ∑' l, hold (j + 1) l) =
      fun j : ℕ => 1 / 4 * ((j : ℝ) * (3 / 4) ^ j) + 1 / 4 * (3 / 4 : ℝ) ^ j := by
    funext j; rw [(hasSum_hold j).tsum_eq]; push_cast; ring
  rw [e]
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 3 / 4) (by norm_num)).mul_left (1 / 4)
  have h2 := (hasSum_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 4)
  have := h1.add h2
  norm_num at this; refine this

/-- **Lemma 7.6, mean in `l`**: `E b_{[1,j]} = 16`. -/
theorem hasSum_hold_mean_snd : HasSum (fun j : ℕ => ∑' l : ℕ, (l : ℝ) * hold j l) 16 := by
  refine hasSum_succ_iff (by simp [hold_zero]) ?_
  have e : (fun j : ℕ => ∑' l : ℕ, (l : ℝ) * hold (j + 1) l) =
      fun j : ℕ => 3 / 4 * (3 / 4 : ℝ) ^ j + 13 / 12 * ((j : ℝ) * (3 / 4) ^ j) := by
    funext j; rw [(hasSum_mul_hold j).tsum_eq]; ring
  rw [e]
  have h1 := (hasSum_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left (3 / 4)
  have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 3 / 4) (by norm_num)).mul_left (13 / 12)
  have := h1.add h2
  norm_num at this; refine this

/-- **Lemma 7.6, exponential tail**: `E (21/20)^{j + l} < ∞`. -/
theorem summable_hold_mul_exp : Summable (fun p : ℕ × ℕ => hold p.1 p.2 * (21 / 20 : ℝ) ^ (p.1 + p.2)) := by
  set y : ℝ := 21 / 20
  have hy0 : 0 ≤ y := by norm_num [y]
  have hy2 : y < 2 := by norm_num [y]
  have hρ : y * R y < 1 := by norm_num [y, R]
  have hR0 : 0 ≤ R y := by norm_num [y, R]
  have hfib : ∀ j, HasSum (fun l => hold j l * y ^ (j + l))
      (if j = 0 then 0 else y ^ j * (y ^ 3 / 4 * R y ^ (j - 1))) := by
    intro j; rcases j with _ | j
    · simp only [hold_zero, zero_mul, if_true]; refine hasSum_zero
    · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      have := (hasSum_hold_mul_pow hy0 hy2 j).mul_left (y ^ (j + 1))
      have e : (fun l => hold (j + 1) l * y ^ (j + 1 + l)) = fun l => y ^ (j + 1) * (hold (j + 1) l * y ^ l) := by
        funext l; rw [pow_add]; ring
      rw [e]; refine this
  rw [summable_prod_of_nonneg (fun p => mul_nonneg (hold_nonneg p.1 p.2) (pow_nonneg hy0 _))]
  refine ⟨fun j => (hfib j).summable, ?_⟩
  have : (fun j => ∑' l, hold j l * y ^ (j + l)) =
      fun j => if j = 0 then (0 : ℝ) else y ^ j * (y ^ 3 / 4 * R y ^ (j - 1)) :=
    funext fun j => (hfib j).tsum_eq
  rw [this]
  refine (summable_nat_add_iff 1).mp ?_
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  have hg := (summable_geometric_of_lt_one (mul_nonneg hy0 hR0) hρ).mul_left (y * (y ^ 3 / 4))
  refine hg.congr fun j => ?_
  rw [mul_pow, pow_succ]; ring

/-- **Lemma 7.6, non-degeneracy**: the law charges `(1,3)`, `(2,5)`, `(2,7)`, `(2,8)`. The differences `(1,2)` and `(0,1)`
generate `ℤ²`. -/
theorem hold_pos : 0 < hold 1 3 ∧ 0 < hold 2 5 ∧ 0 < hold 2 7 ∧ 0 < hold 2 8 := by
  refine ⟨by norm_num [hold], ?_, ?_, ?_⟩ <;>
    simp [hold, Finset.Nat.antidiagonal_succ, pascal', pascal]

end Riemann.Collatz.Tao.Hold
