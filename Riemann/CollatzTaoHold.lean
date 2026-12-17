import Mathlib
import Riemann.CollatzTaoBlack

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

`469`: **`QG_renewal`**, Tao's (7.35) at finite horizon. It rewrites the grid recursion `QG` (`SESSION 467`) as a sum over the first `b = 3`
step, with kernel `Pascal'^{∗m}` (`pk`). **`hold_succ_eq`** identifies that kernel with `Hold`. Supporting lemmas:
`QG_succ_split`, `QG_bounds`, `tsum_mul_tsum_conv`, `hasSum_pk`.

`470`: **`pc_succ`**: `Pascal^{∗(m+1)}(L) = C(L−1, 2m+1)/2^L`, via `sum_antidiagonal_mul_choose` (Vandermonde with a moving upper
index). **`pc_succ_le`**: `P(b_{[1,m+1]} = L) ≤ 1/(2√(2m+2))`, through `centralBinom_sq_le`, `(2k+1)(C(2k,k)/4^k)² ≤ 1`. This is the
uniform half of Tao's Lemma 2.2 for the `l`-coordinate, with no Fourier analysis. The Green's function of the `Hold` renewal at
`(j, s)` is `P(b_j = 3, b_{[1,j]} = s) = ¼ P(b_{[1,j−1]} = s − 3)`.

`471`: **`nbw_le_gauss`**: `C(n,k)/2^n ≤ (2/√(k+1))(e^{−(n−2k)²/(8k)} + e^{−|n−2k|/8})`. This is Tao's `n^{−1/2} G_n` shape, from the ratio
identity `nbw_ratio` and the one-sided products `nbw_above` and `nbw_below`. **`pc_succ_le_gauss`** applies it to `b_{[1,m+1]}`.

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

/-! ## The renewal identity (7.35) (`SESSION 469`) -/

open Finset Riemann.Collatz.Tao Riemann.Collatz.Tao.Black

/-- `Pascal'^{∗k}`: the law of `k` consecutive non-`3` pair sums (sub-probability, mass `(3/4)^k`). -/
noncomputable def pk : ℕ → ℕ → ℝ
  | 0, L => if L = 0 then 1 else 0
  | k + 1, L => ∑ kl ∈ antidiagonal L, pascal' kl.1 * pk k kl.2

theorem pk_nonneg : ∀ k L, 0 ≤ pk k L
  | 0, L => by unfold pk; split_ifs <;> norm_num
  | k + 1, L => Finset.sum_nonneg fun kl _ => mul_nonneg (pascal'_nonneg _) (pk_nonneg k _)

theorem hasSum_pascal' : HasSum pascal' (3 / 4) := by
  have := hasSum_pascal'_mul_pow (y := 1) (by norm_num) (by norm_num)
  simp only [one_pow, mul_one] at this
  have hR : R 1 = 3 / 4 := by norm_num [R]
  rwa [hR] at this

theorem hasSum_pk : ∀ k, HasSum (pk k) ((3 / 4) ^ k)
  | 0 => by
    have e : pk 0 = fun L => if L = 0 then (1 : ℝ) else 0 := funext fun L => rfl
    rw [e, pow_zero]; refine hasSum_ite_eq 0 1
  | k + 1 => by
    have h := hasSum_antidiagonal pascal'_nonneg (pk_nonneg k) hasSum_pascal' (hasSum_pk k)
    rw [show ((3 : ℝ) / 4) ^ (k + 1) = 3 / 4 * (3 / 4) ^ k by ring]; refine h

/-- Convolution against a bounded function: `Σ_b f(b) Σ_L g(L) F(b+L) = Σ_N (f∗g)(N) F(N)`. -/
theorem tsum_mul_tsum_conv {f g F : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n)
    (hf : Summable f) (hg : Summable g) (hF : ∀ n, |F n| ≤ 1) :
    ∑' b, f b * ∑' L, g L * F (b + L) = ∑' N, (∑ kl ∈ antidiagonal N, f kl.1 * g kl.2) * F N := by
  set H : ℕ × ℕ → ℝ := fun p => f p.1 * (g p.2 * F (p.1 + p.2))
  have hfg : Summable fun p : ℕ × ℕ => f p.1 * g p.2 := hf.mul_of_nonneg hg hf0 hg0
  have hH : Summable H := by
    refine Summable.of_norm_bounded hfg fun p => ?_
    simp only [H, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 _), abs_of_nonneg (hg0 _)]
    calc f p.1 * (g p.2 * |F (p.1 + p.2)|) ≤ f p.1 * (g p.2 * 1) := by
          gcongr; · refine hf0 _
          · refine hg0 _
          · refine hF _
      _ = _ := by ring
  have hrow : ∀ b, Summable fun L => H (b, L) := fun b => by
    refine Summable.of_norm_bounded (hg.mul_left (f b)) fun L => ?_
    simp only [H, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 _), abs_of_nonneg (hg0 _)]
    calc f b * (g L * |F (b + L)|) ≤ f b * (g L * 1) := by
          gcongr; · refine hf0 _
          · refine hg0 _
          · refine hF _
      _ = _ := by ring
  have h1 : ∑' b, f b * ∑' L, g L * F (b + L) = ∑' p, H p := by
    rw [hH.tsum_prod' hrow]
    refine tsum_congr fun b => ?_
    rw [← tsum_mul_left]
  rw [h1, tsum_eq_tsum_antidiagonal hH]
  refine tsum_congr fun N => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  simp only [H, hkl]; ring


theorem wG_nonneg {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) (j l : ℤ) (s : ℕ) : 0 ≤ wG ε φ j l s := by
  unfold wG; split_ifs <;> nlinarith [sq_nonneg ε, abs_nonneg ε]

theorem wG_le {ε : ℝ} (φ : ℤ → ℤ → ℝ) (j l : ℤ) (s : ℕ) : wG ε φ j l s ≤ s + 1 := by
  unfold wG; split_ifs with h
  · rw [h.1]; push_cast; nlinarith [sq_nonneg ε]
  · refine le_rfl

theorem QG_bounds {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) :
    ∀ K j l, 0 ≤ QG ε φ K j l ∧ QG ε φ K j l ≤ 1
  | 0, _, _ => by simp [QG]
  | K + 1, j, l => by
    have ih := QG_bounds hε hε1 φ K
    have hle : ∀ s : ℕ, ((1 : ℝ) / 2) ^ (s + 2) * wG ε φ j l s * QG ε φ K (j + 1) (l + (s + 2 : ℕ)) ≤
        ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) := by
      intro s
      calc _ ≤ ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) * 1 := by
            gcongr <;> first | refine (ih _ _).1 | refine (ih _ _).2 | refine wG_nonneg hε hε1 _ _ _ _ | refine wG_le _ _ _ _
        _ = _ := mul_one _
    have h0 : ∀ s : ℕ, 0 ≤ ((1 : ℝ) / 2) ^ (s + 2) * wG ε φ j l s * QG ε φ K (j + 1) (l + (s + 2 : ℕ)) :=
      fun s => mul_nonneg (mul_nonneg (by positivity) (wG_nonneg hε hε1 _ _ _ _)) (ih _ _).1
    refine ⟨tsum_nonneg h0, ?_⟩
    simp only [QG]
    calc _ ≤ ∑' s : ℕ, ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) :=
          Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le h0 hle summable_pascal) summable_pascal
      _ = 1 := Riemann.Collatz.Tao.hasSum_pascal.tsum_eq

open Classical in
/-- The factor of a `b = 3` step at `(j, l)`: `1 − 2ε²` if `(j, l)` is white, else `1`. -/
noncomputable def cw (ε : ℝ) (φ : ℤ → ℤ → ℝ) (j l : ℤ) : ℝ := if ε < |φ j l| then 1 - 2 * ε ^ 2 else 1

theorem cw_bounds {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) (j l : ℤ) : 0 ≤ cw ε φ j l ∧ cw ε φ j l ≤ 1 := by
  unfold cw; split_ifs <;> constructor <;> nlinarith [sq_nonneg ε, abs_nonneg ε]

theorem pascal'_zero : pascal' 0 = 0 := by norm_num [pascal', pascal]
theorem pascal'_one : pascal' 1 = 0 := by norm_num [pascal', pascal]

/-- One step of `QG`, split at `b = 3`: `Q_{K+1}(j,l) = ¼ c(j,l) Q_K(j+1,l+3) + Σ_b P'(b) Q_K(j+1,l+b)`. -/
theorem QG_succ_split {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) (K : ℕ) (j l : ℤ) :
    QG ε φ (K + 1) j l = 1 / 4 * cw ε φ j l * QG ε φ K (j + 1) (l + 3) +
      ∑' b : ℕ, pascal' b * QG ε φ K (j + 1) (l + b) := by
  set X : ℕ → ℝ := fun b => QG ε φ K (j + 1) (l + b)
  have hX := fun b : ℕ => QG_bounds hε hε1 φ K (j + 1) (l + b)
  have hsX : Summable fun b => pascal' b * X b :=
    Summable.of_nonneg_of_le (fun b => mul_nonneg (pascal'_nonneg b) (hX b).1)
      (fun b => by simpa using mul_le_mul_of_nonneg_left (hX b).2 (pascal'_nonneg b)) hasSum_pascal'.summable
  have hA : HasSum (fun s => pascal' (s + 2) * X (s + 2)) (∑' b, pascal' b * X b) := by
    have := (hasSum_nat_add_iff' 2).mpr hsX.hasSum
    simpa [Finset.sum_range_succ, pascal'_zero, pascal'_one] using this
  have hB := hasSum_ite_eq 1 (1 / 4 * cw ε φ j l * X 3)
  have e : (fun s : ℕ => ((1 : ℝ) / 2) ^ (s + 2) * wG ε φ j l s * QG ε φ K (j + 1) (l + (s + 2 : ℕ))) =
      fun s => pascal' (s + 2) * X (s + 2) + if s = 1 then 1 / 4 * cw ε φ j l * X 3 else 0 := by
    funext s
    simp only [X, wG, cw, pascal', pascal]
    rcases eq_or_ne s 1 with rfl | hs
    · norm_num; split_ifs <;> ring
    · have h3 : s + 2 ≠ 3 := by omega
      simp only [hs, false_and, if_false, h3, add_zero]
      rw [show s + 2 - 1 = s + 1 by omega]; push_cast; simp only [one_div, inv_pow]; ring
  simp only [QG]
  rw [e, (hA.add hB).tsum_eq, add_comm]
  simp only [X]; push_cast; ring


theorem summable_pk_mul {m : ℕ} {F : ℕ → ℝ} (hF : ∀ n, |F n| ≤ 1) : Summable fun L => pk m L * F L :=
  Summable.of_norm_bounded (hasSum_pk m).summable fun L => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pk_nonneg m L)]
    simpa using mul_le_mul_of_nonneg_left (hF L) (pk_nonneg m L)

theorem abs_tsum_pk_mul_le {m : ℕ} {F : ℕ → ℝ} (hF : ∀ n, |F n| ≤ 1) : |∑' L, pk m L * F L| ≤ 1 := by
  have hs := summable_pk_mul (m := m) hF
  have hn : Summable fun L => ‖pk m L * F L‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun L => ?_) (hasSum_pk m).summable
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pk_nonneg m L)]
    simpa using mul_le_mul_of_nonneg_left (hF L) (pk_nonneg m L)
  calc |∑' L, pk m L * F L| = ‖∑' L, pk m L * F L‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' L, ‖pk m L * F L‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' L, pk m L := by
        refine Summable.tsum_le_tsum (fun L => ?_) hn (hasSum_pk m).summable
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pk_nonneg m L)]
        simpa using mul_le_mul_of_nonneg_left (hF L) (pk_nonneg m L)
    _ = (3 / 4) ^ m := (hasSum_pk m).tsum_eq
    _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

/-- **Tao's renewal identity (7.35)**, at finite horizon: walking from `(j, l)`, sum over the number `m` of non-`3` pair
steps before the first `b = 3` and over their total `L`. Then the first `b = 3` step happens at `(j+m, l+L)` with factor
`¼ c(j+m, l+L)` and lands at `(j+m+1, l+L+3)`. The last term is the mass of walks with no `b = 3` in `K` steps.
Since `hold (m+1) (L+3) = ¼ Pascal'^{∗m}(L)`, this is `Q(j,l)` written over the holding time. -/
theorem QG_renewal {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) :
    ∀ (K : ℕ) (j l : ℤ), QG ε φ K j l =
      (∑ m ∈ range K, 1 / 4 * ∑' L : ℕ, pk m L * (cw ε φ (j + m) (l + L) * QG ε φ (K - 1 - m) (j + m + 1) (l + L + 3))) +
        ∑' L : ℕ, pk K L
  | 0, j, l => by simp [QG, (hasSum_pk 0).tsum_eq]
  | K + 1, j, l => by
    rw [QG_succ_split hε hε1]
    set F : ℕ → ℕ → ℝ := fun m N =>
      cw ε φ (j + ((m + 1 : ℕ) : ℤ)) (l + (N : ℤ)) * QG ε φ (K + 1 - 1 - (m + 1)) (j + ((m + 1 : ℕ) : ℤ) + 1) (l + (N : ℤ) + 3)
      with hFdef
    have hF : ∀ m N, |F m N| ≤ 1 := fun m N => by
      simp only [F, abs_mul]
      have h1 := cw_bounds hε hε1 φ (j + ((m + 1 : ℕ) : ℤ)) (l + (N : ℤ))
      have h2 := QG_bounds hε hε1 φ (K + 1 - 1 - (m + 1)) (j + ((m + 1 : ℕ) : ℤ) + 1) (l + (N : ℤ) + 3)
      rw [abs_of_nonneg h1.1, abs_of_nonneg h2.1]
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    -- the inner identity from the induction hypothesis
    have hIH : ∀ b : ℕ, QG ε φ K (j + 1) (l + b) =
        (∑ m ∈ range K, 1 / 4 * ∑' L : ℕ, pk m L * F m (b + L)) + ∑' L : ℕ, pk K L := by
      intro b
      rw [QG_renewal hε hε1 φ K (j + 1) (l + b)]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      congr 2; funext L; congr 1
      simp only [F]
      congr 1
      · congr 1 <;> push_cast <;> ring
      · rw [show K + 1 - 1 - (m + 1) = K - 1 - m by omega]; congr 1 <;> push_cast <;> ring
    have hterm : ∀ m b, |1 / 4 * ∑' L : ℕ, pk m L * F m (b + L)| ≤ 1 := fun m b => by
      rw [abs_mul]; have := abs_tsum_pk_mul_le (m := m) (F := fun L => F m (b + L)) (fun L => hF m (b + L))
      norm_num; linarith
    have hsm : ∀ m, Summable fun b : ℕ => pascal' b * (1 / 4 * ∑' L : ℕ, pk m L * F m (b + L)) := fun m =>
      Summable.of_norm_bounded hasSum_pascal'.summable fun b => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pascal'_nonneg b)]
        simpa using mul_le_mul_of_nonneg_left (hterm m b) (pascal'_nonneg b)
    have hsT : Summable fun b : ℕ => pascal' b * ∑' L : ℕ, pk K L := hasSum_pascal'.summable.mul_right _
    have hsum : ∑' b : ℕ, pascal' b * QG ε φ K (j + 1) (l + b) =
        (∑ m ∈ range K, 1 / 4 * ∑' N : ℕ, pk (m + 1) N * F m N) + ∑' L : ℕ, pk (K + 1) L := by
      simp only [hIH, mul_add, Finset.mul_sum]
      rw [Summable.tsum_add (summable_sum fun m _ => hsm m) hsT, Summable.tsum_finsetSum fun m _ => hsm m]
      congr 1
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hc := tsum_mul_tsum_conv pascal'_nonneg (pk_nonneg m) hasSum_pascal'.summable (hasSum_pk m).summable
          (hF m)
        have hpk : ∀ N, pk (m + 1) N = ∑ kl ∈ antidiagonal N, pascal' kl.1 * pk m kl.2 := fun N => rfl
        simp only [hpk]
        rw [← hc, ← tsum_mul_left]
        refine tsum_congr fun b => ?_
        ring
      · rw [tsum_mul_right, hasSum_pascal'.tsum_eq, (hasSum_pk K).tsum_eq, (hasSum_pk (K + 1)).tsum_eq]; ring
    rw [hsum, Finset.sum_range_succ', add_assoc]
    have h0 : ∑' L : ℕ, pk 0 L * (cw ε φ (j + ((0 : ℕ) : ℤ)) (l + L) *
        QG ε φ (K + 1 - 1 - 0) (j + ((0 : ℕ) : ℤ) + 1) (l + L + 3)) = cw ε φ j l * QG ε φ K (j + 1) (l + 3) := by
      have e : (fun L : ℕ => pk 0 L * (cw ε φ (j + ((0 : ℕ) : ℤ)) (l + L) *
          QG ε φ (K + 1 - 1 - 0) (j + ((0 : ℕ) : ℤ) + 1) (l + L + 3))) =
          fun L => if L = 0 then cw ε φ j l * QG ε φ K (j + 1) (l + 3) else 0 := by
        funext L; simp only [pk]; split_ifs with h
        · subst h; simp
        · simp
      rw [e, tsum_ite_eq]
    rw [h0]
    ring


/-- The renewal kernel is `Hold`: `hold (m+1) N = ¼ Pascal'^{∗m}(N − 3)` for `N ≥ 3` (and `0` below). -/
theorem hold_succ_eq : ∀ m N, hold (m + 1) N = if 3 ≤ N then 1 / 4 * pk m (N - 3) else 0
  | 0, N => by
    simp only [hold, pk]
    by_cases h : N = 3
    · subst h; norm_num
    · by_cases h3 : 3 ≤ N
      · have : N - 3 ≠ 0 := by omega
        simp [h, h3, this]
      · simp [h, h3]
  | m + 1, N => by
    have ih := hold_succ_eq m
    show (∑ kl ∈ antidiagonal N, pascal' kl.1 * hold (m + 1) kl.2) = _
    simp only [ih]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => pascal' a * if 3 ≤ c then 1 / 4 * pk m (c - 3) else 0)]
    split_ifs with hN
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 3 := ⟨N - 3, by omega⟩
      rw [show (M + 3).succ = (M + 1) + 3 by omega, Finset.sum_range_add]
      have h2 : ∑ k ∈ range 3, pascal' (M + 1 + k) * (if 3 ≤ M + 3 - (M + 1 + k) then 1 / 4 * pk m (M + 3 - (M + 1 + k) - 3) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [if_neg (by omega), mul_zero]
      rw [h2, add_zero, Nat.add_sub_cancel]
      show _ = 1 / 4 * ∑ kl ∈ antidiagonal M, pascal' kl.1 * pk m kl.2
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => pascal' a * pk m c), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [if_pos (by omega), show M + 3 - k - 3 = M - k by omega]; ring
    · refine Finset.sum_eq_zero fun k hk => ?_
      rw [if_neg (by omega), mul_zero]

/-! ## `b_{[1,m]}` is negative binomial; a uniform local bound (`SESSION 470`) -/

/-- Hockey stick along the antidiagonal: `Σ_{i+j=N} C(j,q) = C(N+1, q+1)`. -/
theorem sum_antidiagonal_choose_snd (q : ℕ) : ∀ N, ∑ ij ∈ antidiagonal N, ij.2.choose q = (N + 1).choose (q + 1)
  | 0 => by rcases q with _ | q <;> simp [Nat.choose_eq_zero_of_lt]
  | N + 1 => by
    rw [Finset.Nat.sum_antidiagonal_succ, sum_antidiagonal_choose_snd q N, Nat.choose_succ_succ' (N + 1) q]

/-- Vandermonde with a moving upper index: `Σ_{i+j=N} i·C(j,q) = C(N+1, q+2)`. -/
theorem sum_antidiagonal_mul_choose (q : ℕ) : ∀ N, ∑ ij ∈ antidiagonal N, ij.1 * ij.2.choose q = (N + 1).choose (q + 2)
  | 0 => by simp [Nat.choose_eq_zero_of_lt (show 1 < q + 2 by omega)]
  | N + 1 => by
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [zero_mul, zero_add, add_mul, one_mul, Finset.sum_add_distrib]
    rw [sum_antidiagonal_mul_choose q N, sum_antidiagonal_choose_snd q N, Nat.choose_succ_succ' (N + 1) (q + 1)]
    ring

/-- `Pascal^{∗m}`, the law of `b_{[1,m]}`. -/
noncomputable def pc : ℕ → ℕ → ℝ
  | 0, L => if L = 0 then 1 else 0
  | m + 1, L => ∑ kl ∈ antidiagonal L, pascal kl.1 * pc m kl.2

/-- **`b_{[1,m+1]}` is negative binomial**: `Pascal^{∗(m+1)}(L) = C(L−1, 2m+1)/2^L`. It is the law of a sum of `2m+2`
independent `Geom(2)` variables. -/
theorem pc_succ : ∀ m L, pc (m + 1) L = ((L - 1).choose (2 * m + 1) : ℝ) / 2 ^ L
  | 0, L => by
    simp only [pc]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single L]
    · simp [pascal]
    · intro b hb hbL
      rw [Finset.mem_range] at hb
      simp [show L - b ≠ 0 by omega]
    · intro h; simp at h
  | m + 1, L => by
    show (∑ kl ∈ antidiagonal L, pascal kl.1 * pc (m + 1) kl.2) = _
    simp only [pc_succ m]
    rcases L with _ | _ | N
    · simp
    · simp [Finset.Nat.antidiagonal_succ, pascal]
    · rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
      simp only [pascal, Nat.zero_sub, Nat.cast_zero, zero_div, zero_mul, zero_add, Nat.choose_zero_succ,
        mul_zero, Nat.add_sub_cancel]
      have h := congrArg (fun x : ℕ => (x : ℝ)) (sum_antidiagonal_mul_choose (2 * m + 1) N)
      simp only [Nat.cast_sum, Nat.cast_mul] at h
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, ← h, Finset.sum_div]
      refine Finset.sum_congr rfl fun ij hij => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [← hij, pow_succ, pow_succ, pow_add]; field_simp; rw [pow_succ, pow_add]; ring


/-- `(2k+1) (C(2k,k)/4^k)² ≤ 1`, from `(2k+1)(2k+3) ≤ (2k+2)²`. -/
theorem centralBinom_sq_le : ∀ k : ℕ, (2 * k + 1 : ℝ) * ((k.centralBinom : ℝ) / 4 ^ k) ^ 2 ≤ 1
  | 0 => by simp
  | k + 1 => by
    have ih := centralBinom_sq_le k
    have hrec := Nat.succ_mul_centralBinom_succ k
    have hr : ((k + 1).centralBinom : ℝ) = 2 * (2 * k + 1) / (k + 1) * k.centralBinom := by
      have : ((k + 1 : ℕ) : ℝ) * ((k + 1).centralBinom : ℝ) = 2 * (2 * k + 1) * k.centralBinom := by
        exact_mod_cast hrec
      field_simp; push_cast at this; linarith
    rw [hr]
    set c := (k.centralBinom : ℝ) / 4 ^ k
    have e : 2 * (2 * k + 1) / (k + 1) * (k.centralBinom : ℝ) / 4 ^ (k + 1) = (2 * k + 1) / (2 * k + 2) * c := by
      simp only [c, pow_succ]; field_simp; ring
    rw [e]
    have hc : 0 ≤ c ^ 2 := sq_nonneg c
    have key : (2 * ((k + 1 : ℕ) : ℝ) + 1) * ((2 * k + 1) / (2 * k + 2)) ^ 2 ≤ 2 * k + 1 := by
      push_cast
      rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc (2 * ((k + 1 : ℕ) : ℝ) + 1) * ((2 * k + 1) / (2 * k + 2) * c) ^ 2
        = ((2 * ((k + 1 : ℕ) : ℝ) + 1) * ((2 * k + 1) / (2 * k + 2)) ^ 2) * c ^ 2 := by ring
      _ ≤ (2 * k + 1) * c ^ 2 := by gcongr
      _ ≤ 1 := ih

theorem le_inv_sqrt_of_mul_sq_le {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (h : a * c ^ 2 ≤ 1) : c ≤ 1 / Real.sqrt a := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  rw [le_div_iff₀ hs]
  have h2 : (c * Real.sqrt a) ^ 2 ≤ 1 := by rw [mul_pow, Real.sq_sqrt ha.le]; linarith
  refine (sq_le_one_iff₀ (mul_nonneg hc hs.le)).mp h2

/-- `C(n, ⌊n/2⌋)/2^n ≤ 1/√(n+1)`. -/
theorem choose_half_div_le (n : ℕ) : ((n.choose (n / 2) : ℕ) : ℝ) / 2 ^ n ≤ 1 / Real.sqrt (n + 1) := by
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · rw [show 2 * t / 2 = t by omega, ← Nat.centralBinom_eq_two_mul_choose, pow_mul,
      show ((2 : ℝ) ^ 2) = 4 by norm_num]
    have h := le_inv_sqrt_of_mul_sq_le (a := 2 * (t : ℝ) + 1) (by positivity) (by positivity) (centralBinom_sq_le t)
    push_cast; refine h
  · rw [show (2 * t + 1) / 2 = t by omega]
    have hc : ((2 * t + 1).choose t : ℝ) * 2 = (t + 1).centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (t + 1) = (2 * t + 1) + 1 by ring,
        Nat.choose_succ_succ', ← Nat.choose_symm_half t]
      push_cast; ring
    have e : ((2 * t + 1).choose t : ℝ) / 2 ^ (2 * t + 1) = (t + 1).centralBinom / 4 ^ (t + 1) := by
      rw [← hc, show (4 : ℝ) ^ (t + 1) = 2 ^ (2 * t + 1) * 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring]
      field_simp
    rw [e]
    have h1 := centralBinom_sq_le (t + 1)
    have h2 := le_inv_sqrt_of_mul_sq_le (a := 2 * ((t + 1 : ℕ) : ℝ) + 1) (by positivity) (by positivity) h1
    refine h2.trans ?_
    gcongr
    push_cast; linarith

/-- **Uniform local bound**: `C(n,k)/2^n ≤ 1/√(k+1)`. -/
theorem choose_div_two_pow_le (n k : ℕ) : ((n.choose k : ℕ) : ℝ) / 2 ^ n ≤ 1 / Real.sqrt (k + 1) := by
  rcases lt_or_ge n k with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; simp
  · calc ((n.choose k : ℕ) : ℝ) / 2 ^ n ≤ ((n.choose (n / 2) : ℕ) : ℝ) / 2 ^ n := by
          gcongr; exact_mod_cast Nat.choose_le_middle k n
      _ ≤ 1 / Real.sqrt (n + 1) := choose_half_div_le n
      _ ≤ 1 / Real.sqrt (k + 1) := by
          gcongr

/-- **Tao's Lemma 2.2 for `b_{[1,m+1]}`, uniform form**: `P(b_{[1,m+1]} = L) ≤ 1/(2√(2m+2))`. -/
theorem pc_succ_le (m L : ℕ) : pc (m + 1) L ≤ 1 / (2 * Real.sqrt (2 * m + 2)) := by
  rw [pc_succ]
  rcases L with _ | L
  · simp
  · rw [Nat.add_sub_cancel, pow_succ, ← div_div]
    have := choose_div_two_pow_le L (2 * m + 1)
    push_cast at this
    rw [show (2 * (m : ℝ) + 1 + 1) = 2 * m + 2 by ring] at this
    calc _ ≤ 1 / Real.sqrt (2 * m + 2) / 2 := by gcongr
      _ = _ := by rw [div_div, mul_comm]

/-! ## Gaussian localisation of the negative binomial (`SESSION 471`) -/

section Gauss

open Real

/-- `f(n) = C(n,k)/2^n`, the negative binomial weight. -/
noncomputable def nbw (k n : ℕ) : ℝ := ((n.choose k : ℕ) : ℝ) / 2 ^ n

theorem nbw_nonneg (k n : ℕ) : 0 ≤ nbw k n := by unfold nbw; positivity

/-- The ratio identity: `2(n+1−k) f(n+1) = (n+1) f(n)`. -/
theorem nbw_ratio (k n : ℕ) :
    2 * ((n + 1 - k : ℕ) : ℝ) * nbw k (n + 1) = (n + 1) * nbw k n := by
  have h := Nat.choose_mul_succ_eq n k
  have h' : ((n.choose k : ℕ) : ℝ) * (n + 1) = ((n + 1).choose k : ℕ) * ((n + 1 - k : ℕ) : ℝ) := by
    exact_mod_cast h
  unfold nbw; rw [pow_succ]; field_simp; linarith

theorem one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ exp (-x) := by linarith [add_one_le_exp (-x)]

/-- Above the mode: `f(2k+T) ≤ f(2k) exp(−T(T+1)/(4(k+T)))`. -/
theorem nbw_above (k : ℕ) (hk : 1 ≤ k) : ∀ T : ℕ,
    nbw k (2 * k + T) ≤ nbw k (2 * k) * exp (-((T : ℝ) * (T + 1) / (4 * (k + T))))
  | 0 => by simp
  | T + 1 => by
    have ih := nbw_above k hk T
    have hr := nbw_ratio k (2 * k + T)
    have hpos : (0 : ℝ) < 2 * ((2 * k + T + 1 - k : ℕ) : ℝ) := by
      have : 0 < 2 * k + T + 1 - k := by omega
      positivity
    have hcast : ((2 * k + T + 1 - k : ℕ) : ℝ) = k + T + 1 := by
      rw [show 2 * k + T + 1 - k = k + T + 1 by omega]; push_cast; ring
    rw [hcast] at hr hpos
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    -- f(2k+T+1) = r f(2k+T), r = (2k+T+1)/(2(k+T+1)) = 1 - (T+1)/(2(k+T+1))
    have hf : nbw k (2 * k + (T + 1)) = (1 - (T + 1) / (2 * (k + T + 1))) * nbw k (2 * k + T) := by
      rw [show 2 * k + (T + 1) = 2 * k + T + 1 by ring]
      field_simp
      push_cast at hr ⊢
      linarith
    rw [hf]
    have hr1 : 0 ≤ 1 - ((T : ℝ) + 1) / (2 * (k + T + 1)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    calc (1 - ((T : ℝ) + 1) / (2 * (k + T + 1))) * nbw k (2 * k + T)
        ≤ exp (-(((T : ℝ) + 1) / (2 * (k + T + 1)))) * (nbw k (2 * k) * exp (-((T : ℝ) * (T + 1) / (4 * (k + T))))) :=
          mul_le_mul (one_sub_le_exp_neg _) ih (nbw_nonneg _ _) (exp_pos _).le
      _ = nbw k (2 * k) * exp (-(((T : ℝ) + 1) / (2 * (k + T + 1)) + (T : ℝ) * (T + 1) / (4 * (k + T)))) := by
          rw [neg_add, exp_add]; ring
      _ ≤ nbw k (2 * k) * exp (-(((T + 1 : ℕ) : ℝ) * ((T + 1 : ℕ) + 1) / (4 * (k + (T + 1 : ℕ))))) := by
          refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ?_)) (nbw_nonneg k _)
          push_cast
          have h1 : (T : ℝ) * (T + 1) / (4 * (k + T + 1)) ≤ (T : ℝ) * (T + 1) / (4 * (k + T)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          have h2 : ((T : ℝ) + 1) * (T + 1 + 1) / (4 * (k + (T + 1))) =
              (T : ℝ) * (T + 1) / (4 * (k + T + 1)) + ((T : ℝ) + 1) / (2 * (k + T + 1)) := by
            field_simp; ring
          rw [h2]; linarith

/-- Below the mode: `f(2k−T) ≤ f(2k) exp(−T(T−1)/(4k))` for `T ≤ k`. -/
theorem nbw_below (k : ℕ) (hk : 1 ≤ k) : ∀ T : ℕ, T ≤ k →
    nbw k (2 * k - T) ≤ nbw k (2 * k) * exp (-((T : ℝ) * (T - 1) / (4 * k)))
  | 0, _ => by simp
  | T + 1, hT => by
    have ih := nbw_below k hk T (by omega)
    -- with n + 1 = 2k − T: 2(n+1−k) f(n+1) = (n+1) f(n)
    have hr := nbw_ratio k (2 * k - (T + 1))
    rw [show 2 * k - (T + 1) + 1 = 2 * k - T by omega] at hr
    have hcast : ((2 * k - T - k : ℕ) : ℝ) = k - T := by
      rw [show 2 * k - T - k = k - T by omega, Nat.cast_sub (by omega)]
    have hcast2 : ((2 * k - (T + 1) : ℕ) : ℝ) + 1 = 2 * k - T := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast, hcast2] at hr
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hTk : (T : ℝ) + 1 ≤ k := by exact_mod_cast hT
    have hden : (0 : ℝ) < 2 * k - T := by linarith
    have hf : nbw k (2 * k - (T + 1)) = (1 - T / (2 * k - T)) * nbw k (2 * k - T) := by
      field_simp; linarith
    rw [hf]
    have hq0 : 0 ≤ 1 - (T : ℝ) / (2 * k - T) := by
      rw [sub_nonneg, div_le_one hden]; linarith
    have hq : 1 - (T : ℝ) / (2 * k - T) ≤ exp (-((T : ℝ) / (2 * k))) := by
      refine le_trans ?_ (one_sub_le_exp_neg _)
      have : (T : ℝ) / (2 * k) ≤ T / (2 * k - T) := div_le_div_of_nonneg_left (by positivity) hden (by linarith)
      linarith
    calc (1 - (T : ℝ) / (2 * k - T)) * nbw k (2 * k - T)
        ≤ exp (-((T : ℝ) / (2 * k))) * (nbw k (2 * k) * exp (-((T : ℝ) * (T - 1) / (4 * k)))) :=
          mul_le_mul hq ih (nbw_nonneg _ _) (exp_pos _).le
      _ = nbw k (2 * k) * exp (-(((T + 1 : ℕ) : ℝ) * ((T + 1 : ℕ) - 1) / (4 * k))) := by
          rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]
          congr 2; push_cast; field_simp; ring


theorem exp_eighth_le_two : exp (1 / 8) ≤ 2 := by
  have h : exp (1 / 8) ^ 8 = exp 1 := by rw [← exp_nat_mul]; norm_num
  have h1 : exp 1 ≤ 2 ^ 8 := by linarith [exp_one_lt_d9]
  refine (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by norm_num : (8 : ℕ) ≠ 0)).mp (h ▸ h1)

/-- **Tao's Lemma 2.2 shape for the negative binomial**: `C(n,k)/2^n ≤ (2/√(k+1)) (e^{−(n−2k)²/(8k)} + e^{−|n−2k|/8})`. -/
theorem nbw_le_gauss (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    nbw k n ≤ 2 / Real.sqrt (k + 1) * (exp (-(((n : ℝ) - 2 * k) ^ 2 / (8 * k))) + exp (-(|(n : ℝ) - 2 * k| / 8))) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hmode : nbw k (2 * k) ≤ 1 / Real.sqrt (k + 1) := choose_div_two_pow_le (2 * k) k
  have hs : 0 < Real.sqrt (k + 1) := Real.sqrt_pos.mpr (by positivity)
  have hE : 0 ≤ exp (-(((n : ℝ) - 2 * k) ^ 2 / (8 * k))) + exp (-(|(n : ℝ) - 2 * k| / 8)) := by positivity
  rcases le_or_gt (2 * k) n with h2 | h2
  · obtain ⟨T, rfl⟩ : ∃ T, n = 2 * k + T := ⟨n - 2 * k, by omega⟩
    have hb := nbw_above k hk T
    have hT : ((2 * k + T : ℕ) : ℝ) - 2 * k = T := by push_cast; ring
    rw [hT, abs_of_nonneg (by positivity)]
    have key : exp (-((T : ℝ) * (T + 1) / (4 * (k + T)))) ≤
        exp (-((T : ℝ) ^ 2 / (8 * k))) + exp (-((T : ℝ) / 8)) := by
      rcases le_or_gt (T : ℝ) k with hTk | hTk
      · have : (T : ℝ) ^ 2 / (8 * k) ≤ (T : ℝ) * (T + 1) / (4 * (k + T)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (T : ℝ)]
        linarith [exp_le_exp.mpr (neg_le_neg this), exp_pos (-((T : ℝ) / 8))]
      · have : (T : ℝ) / 8 ≤ (T : ℝ) * (T + 1) / (4 * (k + T)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith [exp_le_exp.mpr (neg_le_neg this), exp_pos (-((T : ℝ) ^ 2 / (8 * k)))]
    calc nbw k (2 * k + T) ≤ nbw k (2 * k) * exp (-((T : ℝ) * (T + 1) / (4 * (k + T)))) := hb
      _ ≤ 1 / Real.sqrt (k + 1) * (exp (-((T : ℝ) ^ 2 / (8 * k))) + exp (-((T : ℝ) / 8))) :=
          mul_le_mul hmode key (exp_pos _).le (by positivity)
      _ ≤ 2 / Real.sqrt (k + 1) * (exp (-((T : ℝ) ^ 2 / (8 * k))) + exp (-((T : ℝ) / 8))) := by
          gcongr; norm_num
  · rcases lt_or_ge n k with h1 | h1
    · have : nbw k n = 0 := by simp [nbw, Nat.choose_eq_zero_of_lt h1]
      rw [this]; positivity
    · obtain ⟨T, hTk, rfl⟩ : ∃ T, T ≤ k ∧ n = 2 * k - T := ⟨2 * k - n, by omega, by omega⟩
      have hb := nbw_below k hk T hTk
      have hT : ((2 * k - T : ℕ) : ℝ) - 2 * k = -T := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hT, abs_neg, abs_of_nonneg (by positivity), neg_sq]
      have key : exp (-((T : ℝ) * (T - 1) / (4 * k))) ≤ 2 * exp (-((T : ℝ) ^ 2 / (8 * k))) := by
        have he : -((T : ℝ) * (T - 1) / (4 * k)) ≤ 1 / 8 + -((T : ℝ) ^ 2 / (8 * k)) := by
          have : (T : ℝ) ^ 2 / (8 * k) - (T : ℝ) * (T - 1) / (4 * k) ≤ 1 / 8 := by
            rw [div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
            nlinarith [sq_nonneg ((T : ℝ) - 1)]
          linarith
        calc exp (-((T : ℝ) * (T - 1) / (4 * k))) ≤ exp (1 / 8 + -((T : ℝ) ^ 2 / (8 * k))) := exp_le_exp.mpr he
          _ = exp (1 / 8) * exp (-((T : ℝ) ^ 2 / (8 * k))) := exp_add _ _
          _ ≤ 2 * exp (-((T : ℝ) ^ 2 / (8 * k))) := by gcongr; refine exp_eighth_le_two
      calc nbw k (2 * k - T) ≤ nbw k (2 * k) * exp (-((T : ℝ) * (T - 1) / (4 * k))) := hb
        _ ≤ 1 / Real.sqrt (k + 1) * (2 * exp (-((T : ℝ) ^ 2 / (8 * k)))) :=
            mul_le_mul hmode key (exp_pos _).le (by positivity)
        _ ≤ 2 / Real.sqrt (k + 1) * (exp (-((T : ℝ) ^ 2 / (8 * k))) + exp (-((T : ℝ) / 8))) := by
            rw [div_eq_mul_one_div 2]
            have := exp_pos (-((T : ℝ) / 8))
            have h0 : 0 ≤ 1 / Real.sqrt (k + 1) := by positivity
            nlinarith [mul_nonneg h0 this.le]

/-- **The `l`-coordinate's local law, Tao-shaped**: with `k = 2m+1`,
`P(b_{[1,m+1]} = L+1) ≤ (1/√(2m+2)) (e^{−(L−2k)²/(8k)} + e^{−|L−2k|/8})`. -/
theorem pc_succ_le_gauss (m L : ℕ) :
    pc (m + 1) (L + 1) ≤ 1 / Real.sqrt (2 * m + 2) *
      (exp (-(((L : ℝ) - 2 * (2 * m + 1)) ^ 2 / (8 * (2 * m + 1)))) + exp (-(|(L : ℝ) - 2 * (2 * m + 1)| / 8))) := by
  have h := nbw_le_gauss (2 * m + 1) (by omega) L
  have e : pc (m + 1) (L + 1) = nbw (2 * m + 1) L / 2 := by
    rw [pc_succ, Nat.add_sub_cancel, nbw, pow_succ]; field_simp
  rw [e]
  push_cast at h
  rw [show (2 * (m : ℝ) + 1 + 1) = 2 * m + 2 by ring] at h
  calc nbw (2 * m + 1) L / 2 ≤ (2 / Real.sqrt (2 * m + 2) * (exp (-(((L : ℝ) - 2 * (2 * m + 1)) ^ 2 / (8 * (2 * m + 1)))) +
      exp (-(|(L : ℝ) - 2 * (2 * m + 1)| / 8)))) / 2 := by gcongr
    _ = _ := by ring

end Gauss

end Riemann.Collatz.Tao.Hold
