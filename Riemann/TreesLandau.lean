/-
# Landau: `ζ_K(s) ≠ 0` on `Re s = 1`, every number field (`SESSION 453`)

`TOOLKIT.md` §1.5, T4, last part (`LEADS.md` 452(a)). A continuation `Z` of `ζ_K` (OpenAI's
`IsDedekindZeta`) satisfies `Z s ≠ 0` whenever `Re s ≥ 1` and `s ≠ 1`.
With `Cyclotomic.dedekindZeta_continuation_ne_zero` this closes T4: under ERH, `Z s ≠ 0` for
`Re s > ½`, `s ≠ 1`.

**Route.** The classical `3-4-1` argument, which needs only the trivial character:
* Local (`one_le_norm_euler_comb`): for `0 ≤ a < 1` and `‖z‖ = 1`,
  `‖(1 - a)⁻³ (1 - a z)⁻⁴ (1 - a z²)⁻¹‖ ≥ 1`. The positivity lemma `re_neg_log_comb_nonneg` is
  Mathlib's private `re_log_comb_nonneg'` (`Mathlib/NumberTheory/LSeries/Nonvanishing.lean`,
  Apache-2.0), restated public.
* Global (`one_le_norm_dedekindZeta_comb`): the Euler product `Cyclotomic.euler` multiplies the
  local bound over all primes, for `σ > 1`.
* Endgame (`continuation_ne_zero_of_re_eq_one`): if `Z (1 + t i) = 0` with `t ≠ 0`, then near
  `σ = 1⁺` we have `ζ_K(σ) = O(1/(σ - 1))` (Mathlib's class number formula,
  `tendsto_sub_one_mul_dedekindZeta_nhdsGT`), `Z(σ + t i) = O(σ - 1)` and `Z(σ + 2 t i) = O(1)`.
  The product is `O(σ - 1)` and at least `1`: contradiction.

The structure follows Alpöge's `GroundTheory/GlobalFields/TateThesis/NonvanishingPrimes.lean` and
`Nonvanishing.lean` (`one_le_norm_dedekindZeta_pow_mul`, `continuation_ne_zero_of_not_sq`), which
state it for Hecke characters. That release states no licence (`trees.json`), so the proofs here
were written for this file, specialised to the trivial character, where the ramified case and
the continuation of `L(χ²)` disappear: `Z` itself serves at `1 + 2 t i`.

Every theorem here has `#print axioms` = `[propext, Classical.choice, Quot.sound]`
(`audit/PrintAxioms.lean`).
-/
import Riemann.TreesCyclotomic

namespace Riemann.Trees.Landau

open Complex Filter Topology Asymptotics NumberField IsDedekindDomain
open Riemann.Trees.Cyclotomic

/-- Mathlib's private `re_log_comb_nonneg'`, restated: the real part of
`3 log(1-a)⁻¹ + 4 log(1-az)⁻¹ + log(1-az²)⁻¹` is nonnegative, by the series of `-log(1 - x)` and
`3 + 4 cos θ + cos 2θ = 2 (1 + cos θ)² ≥ 0`. -/
theorem re_neg_log_comb_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re + (-log (1 - a * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by
    simp only [Complex.norm_of_nonneg ha₀, ha₁]
  have hac₁ : ‖a * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have hac₂ : ‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
    ((hasSum_re <| hasSum_taylorSeries_neg_log hac₁).mul_left 4) |>.add
    (hasSum_re <| hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
    sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, hz]
    convert! (show 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 by positivity) using 1
    ring

/-- **The local `3-4-1` bound**: `‖(1 - a)⁻³ (1 - a z)⁻⁴ (1 - a z²)⁻¹‖ ≥ 1`. -/
theorem one_le_norm_euler_comb {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    1 ≤ ‖(1 - (a : ℂ))⁻¹ ^ 3 * (1 - a * z)⁻¹ ^ 4 * (1 - a * z ^ 2)⁻¹‖ := by
  have ha : ‖(a : ℂ)‖ = a := Complex.norm_of_nonneg ha₀
  have hpos : ∀ u : ℂ, ‖u‖ = 1 → 0 < ‖1 - (a : ℂ) * u‖ := fun u hu ↦ by
    refine norm_pos_iff.2 fun h0 ↦ ?_
    have h1 : ‖(a : ℂ) * u‖ = 1 := by rw [← sub_eq_zero.1 h0, norm_one]
    rw [norm_mul, ha, hu, mul_one] at h1
    linarith
  have h0 : ‖(1 : ℂ) - a‖ = 1 - a := by
    rw [← ofReal_one, ← ofReal_sub, Complex.norm_of_nonneg (by linarith)]
  have hA : 0 < ‖(1 : ℂ) - a‖ := by rw [h0]; linarith
  have hB := hpos z hz
  have hC := hpos (z ^ 2) (by rw [norm_pow, hz, one_pow])
  set P := ‖(1 : ℂ) - a‖ ^ 3 * ‖1 - (a : ℂ) * z‖ ^ 4 * ‖1 - (a : ℂ) * z ^ 2‖ with hP
  have hP0 : 0 < P := by positivity
  have hc := re_neg_log_comb_nonneg ha₀ ha₁ hz
  simp only [neg_re, log_re] at hc
  have hlog : Real.log P ≤ 0 := by
    rw [hP, Real.log_mul (by positivity) hC.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hP1 : P ≤ 1 := (Real.log_nonpos_iff hP0.le).1 hlog
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_inv, norm_inv, inv_pow, inv_pow,
    ← mul_inv, ← mul_inv]
  refine one_le_inv_iff₀.2 ⟨hP0, hP1⟩

variable {K : Type} [Field K] [NumberField K]

theorem one_lt_absNorm (v : HeightOneSpectrum (𝓞 K)) : 1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h ↦ v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

/-- **The global `3-4-1` bound**: `|ζ_K(σ)³ ζ_K(σ + t i)⁴ ζ_K(σ + 2 t i)| ≥ 1` for `σ > 1`. -/
theorem one_le_norm_dedekindZeta_comb {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖dedekindZeta K σ ^ 3 * dedekindZeta K (σ + t * I) ^ 4 *
      dedekindZeta K (σ + 2 * t * I)‖ := by
  have h0 : 1 < (σ : ℂ).re := by simpa using hσ
  have h1 : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  have h2 : 1 < ((σ : ℂ) + 2 * t * I).re := by simpa using hσ
  have P := (((euler K h0).pow 3).mul ((euler K h1).pow 4)).mul (euler K h2)
  have hcl : IsClosed {x : ℂ | 1 ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
  refine hcl.mem_of_tendsto (show Tendsto _ _ _ from P) (Eventually.of_forall fun S ↦ ?_)
  simp only [Set.mem_ofPred_eq, norm_prod]
  refine Finset.one_le_prod fun v _ ↦ ?_
  have hN1 := one_lt_absNorm v
  have hNpos : (0 : ℝ) < Ideal.absNorm v.asIdeal := Nat.cast_pos.2 (zero_lt_one.trans hN1)
  set N : ℕ := Ideal.absNorm v.asIdeal with hN
  set a : ℝ := (N : ℝ) ^ (-σ) with ha
  have ha₀ : 0 ≤ a := Real.rpow_nonneg hNpos.le _
  have ha₁ : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hN1) (by linarith)
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hac : (N : ℂ) ^ (-(σ : ℂ)) = a := by
    rw [ha, ofReal_cpow hNpos.le, ofReal_natCast, ofReal_neg]
  set u : ℂ := (N : ℂ) ^ (-((t : ℂ) * I)) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_natCast_cpow_of_pos (zero_lt_one.trans hN1)]
    simp
  have e1 : (N : ℂ) ^ (-((σ : ℂ) + t * I)) = a * u := by
    rw [neg_add, cpow_add _ _ hNc, hac]
  have e2 : (N : ℂ) ^ (-((σ : ℂ) + 2 * t * I)) = a * u ^ 2 := by
    rw [show -((σ : ℂ) + 2 * t * I) = -(σ : ℂ) + (2 : ℕ) * (-((t : ℂ) * I)) by push_cast; ring,
      cpow_add _ _ hNc, cpow_nat_mul, hac]
  simp only [weight, ← hN, hac, e1, e2]
  refine one_le_norm_euler_comb ha₀ ha₁ hu1

/-- **Landau's theorem for `ζ_K`**: a continuation of `ζ_K` does not vanish on `Re s = 1`,
`s ≠ 1`. -/
theorem continuation_ne_zero_of_re_eq_one {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z) {s : ℂ}
    (hs : s.re = 1) (hs1 : s ≠ 1) : Z s ≠ 0 := by
  intro h0
  set t : ℝ := s.im with ht
  have hst : s = 1 + t * I := by
    apply Complex.ext <;> simp [hs, ht]
  have ht0 : t ≠ 0 := by
    rintro h
    apply hs1
    rw [hst, h]; simp
  set p : ℂ := 1 + t * I with hp
  set q : ℂ := 1 + 2 * t * I with hq
  rw [hst] at h0
  have hgL : ∀ w : ℂ, 1 < w.re → Z w = dedekindZeta K w := hZ.2
  have hdiff : ∀ w : ℂ, w ≠ 1 → DifferentiableAt ℂ Z w := fun w hw ↦
    hZ.1.differentiableAt (isOpen_compl_singleton.mem_nhds hw)
  have hp1 : p ≠ 1 := by
    intro h; apply ht0; have := congrArg im h; simpa [hp] using this
  have hq1 : q ≠ 1 := by
    intro h; apply ht0; have := congrArg im h; simpa [hq] using this
  have hφ : ∀ c : ℂ, Tendsto (fun x : ℝ ↦ (x : ℂ) + c) (𝓝 0) (𝓝 c) := fun c ↦ by
    have : Tendsto (fun x : ℝ ↦ (x : ℂ) + c) (𝓝 0) (𝓝 ((0 : ℝ) + c)) :=
      ((continuous_ofReal.add continuous_const).tendsto 0)
    rwa [ofReal_zero, zero_add] at this
  have H₀ : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] 0] fun x : ℝ ↦
      dedekindZeta K ((1 + x : ℝ) : ℂ) ^ 3 * Z (x + p) ^ 4 * Z (x + q) := by
    refine IsBigO.of_bound' ?_
    filter_upwards [self_mem_nhdsWithin] with x hxpos
    have hxpos' : 0 < x := hxpos
    have e1 : ((1 + x : ℝ) : ℂ) + t * I = x + p := by rw [hp]; push_cast; ring
    have e2 : ((1 + x : ℝ) : ℂ) + 2 * t * I = x + q := by rw [hq]; push_cast; ring
    have hre1 : 1 < ((x : ℂ) + p).re := by simp [hp, hxpos']
    have hre2 : 1 < ((x : ℂ) + q).re := by simp [hq, hxpos']
    have := one_le_norm_dedekindZeta_comb (K := K) (σ := 1 + x) (by linarith) t
    rw [e1, e2] at this
    rw [norm_one, hgL _ hre1, hgL _ hre2]
    refine this
  have HZ : (fun x : ℝ ↦ dedekindZeta K ((1 + x : ℝ) : ℂ)) =O[𝓝[>] 0] fun x ↦ (1 : ℂ) / x := by
    have hmap : Tendsto (fun x : ℝ ↦ 1 + x) (𝓝[>] 0) (𝓝[>] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun x : ℝ ↦ 1 + x) (𝓝 0) (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_id
        rw [add_zero] at this
        refine this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using hx
    have h := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp hmap
    have hb : (fun x : ℝ ↦ (x : ℂ) * dedekindZeta K ((1 + x : ℝ) : ℂ)) =O[𝓝[>] 0]
        fun _ ↦ (1 : ℂ) := by
      refine (h.isBigO_one ℂ).congr_left fun x ↦ ?_
      simp only [Function.comp_apply]
      push_cast
      ring
    refine (isBigO_mul_iff_isBigO_div ?_).1 hb
    filter_upwards [self_mem_nhdsWithin] with x hx
    refine ofReal_ne_zero.2 (ne_of_gt hx)
  have HL : (fun x : ℝ ↦ Z (x + p)) =O[𝓝[>] 0] fun x : ℝ ↦ (x : ℂ) := by
    have hd : DifferentiableAt ℂ (fun z ↦ Z (z + p)) 0 := by
      have : DifferentiableAt ℂ Z (0 + p) := by rw [zero_add]; refine hdiff p hp1
      refine this.comp (0 : ℂ) (differentiableAt_id.add_const p)
    have h1 := hd.isBigO_sub
    rw [← ofReal_zero] at h1
    have h2 := (isBigO_comp_ofReal_nhds h1).mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [ofReal_zero, zero_add, h0, sub_zero] using h2
  have H₂ : (fun x : ℝ ↦ Z (x + q)) =O[𝓝[>] 0] fun _ ↦ (1 : ℂ) :=
    (((hdiff q hq1).continuousAt.tendsto.comp (hφ q)).isBigO_one ℂ).mono nhdsWithin_le_nhds
  have help (x : ℝ) : ((1 / x) ^ 3 * x ^ 4 * 1 : ℂ) = x := by
    rcases eq_or_ne x 0 with rfl | h
    · rw [ofReal_zero, zero_pow (by norm_num), mul_zero, mul_one]
    · rw [one_div, inv_pow, pow_succ _ 3, ← mul_assoc,
        inv_mul_cancel₀ <| pow_ne_zero 3 (ofReal_ne_zero.mpr h), one_mul, mul_one]
  have H := ((HZ.pow 3).mul (HL.pow 4)).mul H₂
  simp only [help] at H
  replace H := (H₀.trans H).norm_right
  simp only [norm_real] at H
  refine isLittleO_irrefl (.of_forall (fun _ ↦ one_ne_zero)) <|
    H.of_norm_right.trans_isLittleO <| isLittleO_id_one.mono nhdsWithin_le_nhds

/-- **T4's last part, unconditional**: `Z s ≠ 0` for `Re s ≥ 1`, `s ≠ 1`. -/
theorem continuation_ne_zero_of_one_le_re {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z) {s : ℂ}
    (hs : 1 ≤ s.re) (hs1 : s ≠ 1) : Z s ≠ 0 := by
  rcases hs.lt_or_eq with h | h
  · rw [hZ.2 s h]
    refine dedekindZeta_ne_zero_of_one_lt_re h
  · refine continuation_ne_zero_of_re_eq_one hZ h.symm hs1

/-- **T4 in full**: under ERH, a continuation `Z` of `ζ_K` satisfies `Z s ≠ 0` whenever `Re s > ½` and `s ≠ 1`. -/
theorem dedekindZeta_continuation_ne_zero_of_erh (hE : ExtendedRiemannHypothesis K)
    {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    Z s ≠ 0 := by
  by_cases h : s.re = 1
  · refine continuation_ne_zero_of_re_eq_one hZ h hs1
  · refine dedekindZeta_continuation_ne_zero hE hZ hs h

/-- T4 in full from OpenAI's top statement. -/
theorem dedekindZeta_continuation_ne_zero_of_criticalLine (h : CriticalLine)
    (K : Type) [Field K] [NumberField K] {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : Z s ≠ 0 :=
  dedekindZeta_continuation_ne_zero_of_erh (extendedRiemannHypothesis_of_criticalLine h K) hZ hs hs1

end Riemann.Trees.Landau
