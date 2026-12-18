import Riemann.CollatzTaoWalk

/-!
# Tao §6: fine-scale mixing from Fourier decay (`SESSION 539`)

Tao, *Almost all orbits of the Collatz map attain almost bounded values* (arXiv:1909.03562), §6, derives Proposition 1.14 (fine-scale
mixing of `Syrac(ℤ/3^n)`) from Proposition 1.17 (`syracFourierDecay`, `CollatzTaoWalk.lean`, `538`) by `L²` Fourier analysis on
`ℤ/3^n`, the injectivity of the offset map (Lemma 6.2, Corollary 6.3), and a Chernoff bound for sums of `Geom(2)` (Lemma 2.2).

* `539`: `eChar_eq_one_iff`, **`sum_eChar_mul`** (character orthogonality `Σ_Y e(ξY) = 3^n·[ξ = 0]`, by shift invariance),
  `conj_eChar`, `fhat` (Tao's normalisation `ĝ(ξ) = Σ_Y g(Y) e(ξY)`), and **`plancherel`**: `Σ_ξ |ĝ(ξ)|² = 3^n Σ_Y g(Y)²`.
-/

open Finset

namespace Riemann.Collatz.Tao.Mix

open Riemann.Collatz.Tao

theorem eChar_eq_one_iff (n : ℕ) (z : ZMod (3 ^ n)) : eChar n z = 1 ↔ z = 0 := by
  constructor
  · intro h
    unfold eChar at h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    have hv := ZMod.val_lt z
    have h3 : (0 : ℝ) < 3 ^ n := by positivity
    -- `−v/3^n = k`, with `0 ≤ v < 3^n`, forces `k = 0` and `v = 0`
    have hre : -(z.val : ℝ) / 3 ^ n = k := by
      have := congrArg (fun w : ℂ => w / (2 * Real.pi * Complex.I)) hk
      have hπ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [mul_div_cancel_right₀ _ hπ] at this
      have e : -2 * (Real.pi : ℂ) * Complex.I * (z.val : ℂ) / 3 ^ n / (2 * Real.pi * Complex.I) =
          ((-(z.val : ℝ) / 3 ^ n : ℝ) : ℂ) := by
        push_cast; field_simp
      rw [e] at this
      exact_mod_cast this
    have hvr : (z.val : ℝ) < 3 ^ n := by exact_mod_cast hv
    have hk0 : k = 0 := by
      have h1 : (k : ℝ) ≤ 0 := by
        rw [← hre]; refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) h3.le
      have h2 : (-1 : ℝ) < k := by
        rw [← hre, lt_div_iff₀ h3]; linarith
      have : (k : ℝ) = 0 := by
        have a1 : k ≤ 0 := by exact_mod_cast h1
        have a2 : -1 < k := by exact_mod_cast h2
        have : k = 0 := by omega
        rw [this]; simp
      exact_mod_cast this
    rw [hk0] at hre
    simp only [Int.cast_zero, neg_div, neg_eq_zero, div_eq_zero_iff, Nat.cast_eq_zero] at hre
    rcases hre with h | h
    · refine (ZMod.val_eq_zero z).mp h
    · refine absurd h (by positivity)
  · rintro rfl; refine eChar_zero n

/-- **Character orthogonality on `ℤ/3^n`**: `Σ_Y e(ξY) = 3^n·[ξ = 0]`. -/
theorem sum_eChar_mul (n : ℕ) (ξ : ZMod (3 ^ n)) :
    ∑ Y : ZMod (3 ^ n), eChar n (ξ * Y) = if ξ = 0 then (3 ^ n : ℂ) else 0 := by
  split_ifs with hξ
  · subst hξ
    simp only [zero_mul, eChar_zero, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    push_cast; ring
  · set S := ∑ Y : ZMod (3 ^ n), eChar n (ξ * Y) with hS
    have hshift : S = eChar n ξ * S := by
      rw [hS, mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (-1 : ZMod (3 ^ n))) _ _ fun Y => ?_
      simp only [Equiv.coe_addRight]
      rw [← eChar_add]; congr 1; ring
    have hne : eChar n ξ ≠ 1 := fun h => hξ ((eChar_eq_one_iff n ξ).mp h)
    have : (eChar n ξ - 1) * S = 0 := by rw [sub_mul, ← hshift]; ring
    rcases mul_eq_zero.mp this with h | h
    · refine absurd (sub_eq_zero.mp h) hne
    · refine h

theorem conj_eChar (n : ℕ) (z : ZMod (3 ^ n)) : (starRingEnd ℂ) (eChar n z) = eChar n (-z) := by
  have h1 : eChar n z * eChar n (-z) = 1 := by rw [← eChar_add, add_neg_cancel, eChar_zero]
  have hn : ‖eChar n z‖ = 1 := by
    unfold eChar
    have e : -2 * (Real.pi : ℂ) * Complex.I * (z.val : ℂ) / 3 ^ n =
        ((-2 * Real.pi * z.val / 3 ^ n : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.norm_exp_ofReal_mul_I]
  have h2 : eChar n z * (starRingEnd ℂ) (eChar n z) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  have hz : eChar n z ≠ 0 := by intro h; rw [h, zero_mul] at h1; refine zero_ne_one h1
  refine mul_left_cancel₀ hz (h2.trans h1.symm)

/-- The Fourier transform on `ℤ/3^n` in Tao's normalisation: `ĝ(ξ) = Σ_Y g(Y) e(ξY)`. -/
noncomputable def fhat (n : ℕ) (g : ZMod (3 ^ n) → ℝ) (ξ : ZMod (3 ^ n)) : ℂ :=
  ∑ Y : ZMod (3 ^ n), (g Y : ℂ) * eChar n (ξ * Y)

/-- **Plancherel on `ℤ/3^n`**: `Σ_ξ |ĝ(ξ)|² = 3^n Σ_Y g(Y)²`. -/
theorem plancherel (n : ℕ) (g : ZMod (3 ^ n) → ℝ) :
    ∑ ξ : ZMod (3 ^ n), ‖fhat n g ξ‖ ^ 2 = 3 ^ n * ∑ Y : ZMod (3 ^ n), g Y ^ 2 := by
  have key : ∀ ξ, ((‖fhat n g ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ Y : ZMod (3 ^ n), ∑ Y' : ZMod (3 ^ n), (g Y : ℂ) * g Y' * eChar n (ξ * (Y - Y')) := by
    intro ξ
    rw [Complex.ofReal_pow, ← Complex.mul_conj', fhat, map_sum, sum_mul_sum]
    refine sum_congr rfl fun Y _ => sum_congr rfl fun Y' _ => ?_
    rw [map_mul, Complex.conj_ofReal, conj_eChar, mul_sub, sub_eq_add_neg, eChar_add, ← mul_neg]
    ring
  have hY : ∀ Y Y' : ZMod (3 ^ n), ∑ ξ : ZMod (3 ^ n), (g Y : ℂ) * g Y' * eChar n (ξ * (Y - Y')) =
      if Y = Y' then (3 ^ n : ℂ) * (g Y : ℂ) ^ 2 else 0 := by
    intro Y Y'
    rw [← mul_sum]
    have hs : ∑ ξ : ZMod (3 ^ n), eChar n (ξ * (Y - Y')) = ∑ ξ : ZMod (3 ^ n), eChar n ((Y - Y') * ξ) :=
      sum_congr rfl fun ξ _ => by rw [mul_comm]
    rw [hs, sum_eChar_mul]
    by_cases h : Y = Y'
    · subst h; simp only [sub_self, if_true]; ring
    · have h' : Y - Y' ≠ 0 := sub_ne_zero.mpr h
      simp only [h', h, if_false, mul_zero]
  have h : ((∑ ξ : ZMod (3 ^ n), ‖fhat n g ξ‖ ^ 2 : ℝ) : ℂ) = ((3 ^ n * ∑ Y : ZMod (3 ^ n), g Y ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, sum_congr rfl fun ξ _ => key ξ, sum_comm]
    rw [sum_congr rfl fun Y _ => (sum_comm.trans (sum_congr rfl fun Y' _ => hY Y Y'))]
    simp only [sum_ite_eq, mem_univ, if_true]
    push_cast
    rw [mul_sum]
  exact_mod_cast h

end Riemann.Collatz.Tao.Mix
