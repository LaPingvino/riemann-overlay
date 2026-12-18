import Riemann.CollatzTaoWalk

/-!
# Tao §6: fine-scale mixing from Fourier decay (`SESSION 539`)

Tao, *Almost all orbits of the Collatz map attain almost bounded values* (arXiv:1909.03562), §6, derives Proposition 1.14 (fine-scale
mixing of `Syrac(ℤ/3^n)`) from Proposition 1.17 (`syracFourierDecay`, `CollatzTaoWalk.lean`, `538`) by `L²` Fourier analysis on
`ℤ/3^n`, the injectivity of the offset map (Lemma 6.2, Corollary 6.3), and a Chernoff bound for sums of `Geom(2)` (Lemma 2.2).

* `539`: `eChar_eq_one_iff`, **`sum_eChar_mul`** (character orthogonality `Σ_Y e(ξY) = 3^n·[ξ = 0]`, by shift invariance),
  `conj_eChar`, `fhat` (Tao's normalisation `ĝ(ξ) = Σ_Y g(Y) e(ξY)`), and **`plancherel`**: `Σ_ξ |ĝ(ξ)|² = 3^n Σ_Y g(Y)²`.
* `540`: `redm` (reduction `ℤ/3^n → ℤ/3^m`), `kap` (kernel size, `3^m·κ = 3^n`, `kap_mul`), `ker_sum` (the character sum over the
  kernel is `κ·[ξ·3^m = 0]`), `avgm` and `osc` (Tao's (1.27)), **`fhat_avgm`** (`(avg g)^ = ĝ·[ξ·3^m = 0]`), and **`osc_sq_le`**:
  `Osc_{m,n}(g)² ≤ Σ_{ξ·3^m ≠ 0} |ĝ(ξ)|²`, Tao's (6.10) step, by Cauchy–Schwarz and `plancherel`.
* `541`: `xsN N p a` (Tao's `X_p = Σ_{j<p} 3^j 2^{−a_{[1,j+1]}}` in `ℤ/3^N`, by the recursion `X_{p+1} = 2^{−(a_0+1)}(1 + 3X_p(a_{·+1}))`),
  **`xsN_add`** (the splitting `X_{p+q}(a) = X_p(a) + 3^p 2^{−a_{[1,p]}} X_q(a_{p+·})`), `redm_xsN`, `three_mul_val_red`,
  **`xsN_eq_tval`** (`X_n(a) = tval n (a ∘ rev)`), `weight_comp_rev`, and **`chiT_eq_xsN`** (`χ_n(ζ) = Σ_a w(a) e(ζ X_n(a))`).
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

/-! ## Coset averages and the `L²` bound for the oscillation (`SESSION 540`) -/

variable {m n : ℕ}

/-- Reduction `ℤ/3^n → ℤ/3^m` for `m ≤ n`. -/
noncomputable def redm (h : m ≤ n) : ZMod (3 ^ n) →+* ZMod (3 ^ m) := ZMod.castHom (pow_dvd_pow 3 h) _

theorem redm_natCast (h : m ≤ n) (k : ℕ) : redm h (k : ZMod (3 ^ n)) = (k : ZMod (3 ^ m)) := map_natCast _ k

theorem redm_eq_zero_iff (h : m ≤ n) (Y : ZMod (3 ^ n)) : redm h Y = 0 ↔ 3 ^ m ∣ Y.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val Y, redm_natCast]
  refine ZMod.natCast_eq_zero_iff _ _

theorem redm_pow (h : m ≤ n) : redm h ((3 : ZMod (3 ^ n)) ^ m) = 0 := by
  rw [map_pow, map_ofNat]
  have : ((3 ^ m : ℕ) : ZMod (3 ^ m)) = 0 := ZMod.natCast_self _
  push_cast at this; refine this

/-- The size of the kernel of `redm`, as a sum. -/
noncomputable def kap (h : m ≤ n) : ℝ := ∑ Y : ZMod (3 ^ n), if redm h Y = 0 then (1 : ℝ) else 0

theorem fiber_count (h : m ≤ n) (c : ZMod (3 ^ m)) :
    (∑ Y : ZMod (3 ^ n), if redm h Y = c then (1 : ℝ) else 0) = kap h := by
  unfold kap
  refine Fintype.sum_equiv (Equiv.addRight (-(c.val : ZMod (3 ^ n)))) _ _ fun Y => ?_
  simp only [Equiv.coe_addRight, map_add, map_neg, redm_natCast, ZMod.natCast_zmod_val]
  congr 1
  refine propext ⟨fun hY => by rw [hY]; ring, fun hY => by linear_combination hY⟩

theorem kap_mul (h : m ≤ n) : (3 : ℝ) ^ m * kap h = 3 ^ n := by
  have htot : (∑ Y : ZMod (3 ^ n), (1 : ℝ)) = 3 ^ n := by
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]; push_cast; ring
  have hsplit : (∑ Y : ZMod (3 ^ n), (1 : ℝ)) =
      ∑ c : ZMod (3 ^ m), ∑ Y : ZMod (3 ^ n), if redm h Y = c then (1 : ℝ) else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun Y _ => ?_
    rw [sum_ite_eq]; simp
  rw [← htot, hsplit, sum_congr rfl fun c _ => fiber_count h c]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; push_cast; ring

theorem kap_pos (h : m ≤ n) : 0 < kap h := by
  have := kap_mul h
  have h3 : (0 : ℝ) < 3 ^ m := by positivity
  by_contra hk; push Not at hk
  have : (3 : ℝ) ^ m * kap h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h3.le hk
  have : (0 : ℝ) < 3 ^ n := by positivity
  linarith

/-- The character sum over the kernel of `redm`: `κ` at low frequencies (`ξ·3^m = 0`), else `0`. -/
theorem ker_sum (h : m ≤ n) (ξ : ZMod (3 ^ n)) :
    (∑ Y : ZMod (3 ^ n), if redm h Y = 0 then eChar n (ξ * Y) else 0) =
      if ξ * 3 ^ m = 0 then (kap h : ℂ) else 0 := by
  split_ifs with hξ
  · unfold kap; push_cast
    refine sum_congr rfl fun Y _ => ?_
    split_ifs with hY
    · obtain ⟨t, ht⟩ := (redm_eq_zero_iff h Y).mp hY
      have : ξ * Y = ξ * 3 ^ m * (t : ZMod (3 ^ n)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val Y, ht]
        push_cast; ring
      rw [this, hξ, zero_mul, eChar_zero]; simp
    · rfl
  · set S := ∑ Y : ZMod (3 ^ n), if redm h Y = 0 then eChar n (ξ * Y) else 0 with hS
    have hshift : S = eChar n (ξ * 3 ^ m) * S := by
      rw [hS, mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (-(3 : ZMod (3 ^ n)) ^ m)) _ _ fun Y => ?_
      simp only [Equiv.coe_addRight]
      have hr : redm h (Y + -(3 : ZMod (3 ^ n)) ^ m) = redm h Y := by
        rw [map_add, map_neg, redm_pow, neg_zero, add_zero]
      simp only [hr]
      split_ifs
      · rw [← eChar_add]; congr 1; ring
      · simp
    have hne : eChar n (ξ * 3 ^ m) ≠ 1 := fun h1 => hξ ((eChar_eq_one_iff n _).mp h1)
    have : (eChar n (ξ * 3 ^ m) - 1) * S = 0 := by rw [sub_mul, ← hshift]; ring
    rcases mul_eq_zero.mp this with h1 | h1
    · refine absurd (sub_eq_zero.mp h1) hne
    · refine h1

/-- Tao's average over the `3^m`-coset: `avg g(Y) = 3^{m−n} Σ_{Y' ≡ Y (3^m)} g(Y')`. -/
noncomputable def avgm (h : m ≤ n) (g : ZMod (3 ^ n) → ℝ) (Y : ZMod (3 ^ n)) : ℝ :=
  (3 : ℝ) ^ m / 3 ^ n * ∑ Y' : ZMod (3 ^ n), if redm h Y' = redm h Y then g Y' else 0

/-- Tao's oscillation (1.27): `Osc_{m,n}(g) = Σ_Y |g(Y) − avg g(Y)|`. -/
noncomputable def osc (h : m ≤ n) (g : ZMod (3 ^ n) → ℝ) : ℝ := ∑ Y : ZMod (3 ^ n), |g Y - avgm h g Y|

/-- The transform of the coset average: `(avg g)^(ξ) = ĝ(ξ)·[ξ·3^m = 0]`. -/
theorem fhat_avgm (h : m ≤ n) (g : ZMod (3 ^ n) → ℝ) (ξ : ZMod (3 ^ n)) :
    fhat n (avgm h g) ξ = if ξ * 3 ^ m = 0 then fhat n g ξ else 0 := by
  have inner : ∀ Y' : ZMod (3 ^ n), (∑ Y : ZMod (3 ^ n), if redm h Y' = redm h Y then eChar n (ξ * Y) else 0) =
      eChar n (ξ * Y') * (if ξ * 3 ^ m = 0 then (kap h : ℂ) else 0) := by
    intro Y'
    rw [← ker_sum h ξ, mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (-Y')) _ _ fun Y => ?_
    simp only [Equiv.coe_addRight, map_add, map_neg]
    have : (redm h Y' = redm h Y) ↔ (redm h Y + -redm h Y' = 0) :=
      ⟨fun e => by rw [e]; ring, fun e => by linear_combination -e⟩
    by_cases hY : redm h Y' = redm h Y
    · rw [if_pos hY, if_pos (this.mp hY), ← eChar_add]; congr 1; ring
    · rw [if_neg hY, if_neg (fun e => hY (this.mpr e)), mul_zero]
  unfold fhat avgm
  push_cast
  have e1 : ∀ Y : ZMod (3 ^ n), (3 : ℂ) ^ m / 3 ^ n * (∑ Y' : ZMod (3 ^ n),
      ((if redm h Y' = redm h Y then g Y' else 0 : ℝ) : ℂ)) * eChar n (ξ * Y) =
      ∑ Y' : ZMod (3 ^ n), (3 : ℂ) ^ m / 3 ^ n * (g Y' : ℂ) *
        (if redm h Y' = redm h Y then eChar n (ξ * Y) else 0) := by
    intro Y
    rw [mul_assoc, sum_mul, mul_sum]
    refine sum_congr rfl fun Y' _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [sum_congr rfl fun Y _ => e1 Y, sum_comm]
  simp_rw [← mul_sum, inner]
  have hk : (3 : ℂ) ^ m * kap h = 3 ^ n := by exact_mod_cast kap_mul h
  have h3 : (3 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  split_ifs with hξ
  · refine sum_congr rfl fun Y _ => ?_
    field_simp
    linear_combination (g Y : ℂ) * eChar n (ξ * Y) * hk
  · simp

theorem fhat_sub (g g' : ZMod (3 ^ n) → ℝ) (ξ : ZMod (3 ^ n)) :
    fhat n (fun Y => g Y - g' Y) ξ = fhat n g ξ - fhat n g' ξ := by
  unfold fhat; rw [← sum_sub_distrib]; refine sum_congr rfl fun Y _ => ?_; push_cast; ring

/-- **Tao's (6.10) reduction**: `Osc_{m,n}(g)² ≤ Σ_{ξ·3^m ≠ 0} |ĝ(ξ)|²`, by Cauchy–Schwarz and Plancherel. -/
theorem osc_sq_le (h : m ≤ n) (g : ZMod (3 ^ n) → ℝ) :
    osc h g ^ 2 ≤ ∑ ξ : ZMod (3 ^ n), if ξ * 3 ^ m = 0 then 0 else ‖fhat n g ξ‖ ^ 2 := by
  set d : ZMod (3 ^ n) → ℝ := fun Y => g Y - avgm h g Y with hd
  have hcs : osc h g ^ 2 ≤ 3 ^ n * ∑ Y : ZMod (3 ^ n), d Y ^ 2 := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod (3 ^ n) => (1 : ℝ)) (fun Y => |d Y|)
    simp only [one_mul, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one, sq_abs] at hc
    unfold osc; push_cast at hc; refine hc
  have hp := plancherel n d
  have hf : ∀ ξ, fhat n d ξ = if ξ * 3 ^ m = 0 then 0 else fhat n g ξ := by
    intro ξ
    rw [hd, fhat_sub, fhat_avgm]
    split_ifs <;> ring
  rw [← hp] at hcs
  refine hcs.trans (le_of_eq (sum_congr rfl fun ξ _ => ?_))
  rw [hf]; split_ifs <;> simp

/-! ## Tao's offset `X_n` and its splitting formula (`SESSION 541`) -/

/-- Tao's offset `Σ_{j<p} 3^j 2^{−(a_0+1)−…−(a_j+1)}`, computed in `ℤ/3^N`, by its cons recursion. -/
noncomputable def xsN (N : ℕ) : ℕ → (ℕ → ℕ) → ZMod (3 ^ N)
  | 0, _ => 0
  | p + 1, a => twoInv N ^ (a 0 + 1) * (1 + 3 * xsN N p (fun i => a (i + 1)))

theorem xsN_congr (N : ℕ) : ∀ (p : ℕ) {a b : ℕ → ℕ}, (∀ i < p, a i = b i) → xsN N p a = xsN N p b
  | 0, _, _, _ => rfl
  | p + 1, a, b, h => by
    simp only [xsN, h 0 (by omega)]
    rw [xsN_congr N p fun i hi => h (i + 1) (by omega)]

/-- **The splitting formula** (Tao §6): `X_{p+q}(a) = X_p(a) + 3^p 2^{−Σ_{i<p}(a_i+1)} X_q(a_{p+·})`. -/
theorem xsN_add (N : ℕ) : ∀ (p q : ℕ) (a : ℕ → ℕ),
    xsN N (p + q) a = xsN N p a + 3 ^ p * twoInv N ^ (∑ i ∈ range p, (a i + 1)) * xsN N q (fun i => a (p + i))
  | 0, q, a => by simp [xsN]
  | p + 1, q, a => by
    rw [show p + 1 + q = (p + q) + 1 by omega, xsN, xsN, xsN_add N p q (fun i => a (i + 1)), sum_range_succ']
    have e2 : (fun i => a (p + 1 + i)) = fun i => (fun j => a (j + 1)) (p + i) := by
      funext i; congr 1; omega
    rw [e2, pow_add]
    ring

/-- `X` commutes with reduction `ℤ/3^N → ℤ/3^M`. -/
theorem redm_xsN {M N : ℕ} (h : M ≤ N) : ∀ (p : ℕ) (a : ℕ → ℕ), redm h (xsN N p a) = xsN M p a
  | 0, _ => by simp [xsN]
  | p + 1, a => by
    have h2 : redm h (twoInv N) = twoInv M := by
      refine eq_twoInv ?_
      rw [← map_ofNat (redm h) 2, ← map_mul, two_mul_twoInv, map_one]
    simp only [xsN, map_mul, map_pow, map_add, map_one, map_ofNat, h2, redm_xsN h p]

/-- Multiplying by `3` only sees the class mod `3^n`. -/
theorem three_mul_val_red (n : ℕ) (y : ZMod (3 ^ (n + 1))) :
    3 * (((redm (Nat.le_succ n) y).val : ℕ) : ZMod (3 ^ (n + 1))) = 3 * y := by
  have h1 : redm (Nat.le_succ n) y = ((y.val : ℕ) : ZMod (3 ^ n)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    rw [redm_natCast]
  rw [h1, ZMod.val_natCast]
  have hy := ZMod.natCast_zmod_val y
  set v := y.val with hv
  rw [← hy]
  have hd := Nat.div_add_mod v (3 ^ n)
  have : (3 : ZMod (3 ^ (n + 1))) * 3 ^ n = 0 := by
    have : ((3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 1))) = 0 := ZMod.natCast_self _
    push_cast at this; rw [← pow_succ']; refine this
  conv_rhs => rw [← hd]
  push_cast
  linear_combination (-((v / 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))) * this

theorem redm_eq_red (n : ℕ) : redm (Nat.le_succ n) = red n := by
  ext y
  conv_lhs => rw [← ZMod.natCast_zmod_val y]
  conv_rhs => rw [← ZMod.natCast_zmod_val y]
  rw [redm_natCast, map_natCast]

/-- Extend a tuple by zeros. -/
def ext {n : ℕ} (a : Fin n → ℕ) (i : ℕ) : ℕ := if h : i < n then a ⟨i, h⟩ else 0

/-- **Tao's offset `xsN` is `tval` read backwards**: `X_n(a) = tval n (a ∘ rev)`. -/
theorem xsN_eq_tval : ∀ (n : ℕ) (a : Fin n → ℕ), xsN n n (ext a) = tval n (a ∘ Fin.rev)
  | 0, _ => by simp [xsN, tval]
  | n + 1, a => by
    rw [xsN, tval]
    have hl : (a ∘ Fin.rev) (Fin.last n) = ext a 0 := by
      simp [ext, Fin.rev_last]
    have hi : Fin.init (a ∘ Fin.rev) = Fin.tail a ∘ Fin.rev := by
      funext i; simp [Fin.init, Fin.tail, Fin.rev_castSucc]
    rw [hl, hi, ← xsN_eq_tval n (Fin.tail a)]
    have hx : xsN n n (ext (Fin.tail a)) = redm (Nat.le_succ n) (xsN (n + 1) n (fun i => ext a (i + 1))) := by
      rw [redm_xsN]
      refine xsN_congr n n fun i hi => ?_
      simp [ext, Fin.tail, hi, show i + 1 < n + 1 by omega]
    rw [hx, three_mul_val_red]
    ring

theorem weight_comp_rev (n : ℕ) (a : Fin n → ℕ) : weight n (a ∘ Fin.rev) = weight n a := by
  unfold weight
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  simp [Fin.revPerm]

/-- `χ_n` in Tao's indexing: `χ_n(ζ) = Σ_a w(a) e(ζ X_n(a))`. -/
theorem chiT_eq_xsN (n : ℕ) (ζ : ZMod (3 ^ n)) :
    chiT n ζ = ∑' a : Fin n → ℕ, (weight n a : ℂ) * eChar n (ζ * xsN n n (ext a)) := by
  unfold chiT
  let e : (Fin n → ℕ) ≃ (Fin n → ℕ) := Equiv.arrowCongr Fin.revPerm (Equiv.refl ℕ)
  rw [← e.tsum_eq]
  refine tsum_congr fun a => ?_
  have he : e a = a ∘ Fin.rev := by
    funext i; simp [e, Equiv.arrowCongr, Fin.revPerm]
  rw [xsN_eq_tval, he, weight_comp_rev]

end Riemann.Collatz.Tao.Mix
