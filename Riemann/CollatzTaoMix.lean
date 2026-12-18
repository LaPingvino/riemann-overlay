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
* `542`: `glaw n Ev` (`Y ↦ P(X_n = Y ∧ Ev)`), **`fhat_glaw`** (`ĝ(ξ) = E[1_{Ev} e(ξX_n)]`), `eChar_pow_mul` (`e(3^p w) = e(w mod 3^q)`),
  `weight_append`, `ext_append_left/right`, `sum_ext`, and **`fhat_glaw_split`**: for an event reading only `a_1..a_p` and fixing
  `a_{[1,p]} = l`, `ĝ(ξ) = (Σ_u w(u) 1_{Ev}(u) e(ξX_p(u))) · χ_q((ξ mod 3^q)·2^{−l})`.
* `543`: `Ssum` (partial sums `S_j`), `xsN_eq_sum` (`X_p = Σ_{j<p} 3^j 2^{−S_j}`), `Fsum` (`F_l = Σ_{j<p} 3^j 2^{l−S_j} ∈ ℕ`),
  `two_pow_mul_xsN` (`2^l X_p = F_l` in `ℤ/3^N`), `Fsum_factor`, `Fsum_odd`, `two_pow_mul_odd_inj`, **`Fsum_inj`** (Tao's Lemma 6.2:
  `S_p(a) = S_p(b) = l` and `F_l(a) = F_l(b)` give `a_i = b_i` for `i ≤ p`, by peeling the last gap through its 2-adic valuation), and
  **`xsN_inj`** (Corollary 6.3, abstract: with `F_l < 3^N` on both sides, equal residues of `X_{p+1}` mod `3^N` give equal tuples).
* `544`: `glawP` (law of `X_p` in `ℤ/3^N` on an event), `fhat_glawP`, `weight_eq_pow` (`w(u) = 2^{−S_p}`), `sum_glawP_le`,
  **`glawP_le`** (on `Ev ⊆ {S_p = l, F_l < 3^N}`, `P(X_{p+1} = Y ∧ Ev) ≤ 2^{−l}`, by `xsN_inj`), **`sum_norm_fhat_glawP_le`**
  (collision bound `Σ_ξ |ĥ|² ≤ 3^N 2^{−l}`), and **`high_mass_le`** (Tao's (6.11): high-frequency mass `≤ B²·3^n·2^{−l}` when
  `|χ_q| ≤ B` at the high frequencies).
* `545`: `eChar_pow_mul'`, `xsN_mod` (`X_{r+j} ≡ X_r` mod `3^r`), **`chiT_three_pow_mul`** (`χ_{r+j}(3^j y) = χ_r(y mod 3^r)`, Tao's
  consistency (1.23) on the Fourier side, by marginalising the last `j` coordinates), and **`chi_high_le`**: `ξ·3^m ≠ 0` and
  `n − m ≤ q ≤ n` give `(q − (n−m) + 1)^A·|χ_q((ξ mod 3^q)·2^{−l})| ≤ C`, from `chiT_decay`. Here `ξ mod 3^q = 3^j·t` with `3 ∤ t` and
  `j < n − m`.
* `546`: `Pr n Ev` (probability on `n` i.i.d. `Geom(2)` coordinates), `Pr_nonneg`, `Pr_mono`, `Pr_le_one`, `Pr_or_le`, `Pr_exists_le`
  (union bound), **`hasSum_weight_mul_prod`** (`E Π_i t_i^{a_i+1} = Π_i t_i/(2 − t_i)`), `Pr_le_moment` (Markov), and `Pr_castAdd`
  (an event on the first `p` coordinates has the same probability on `p + q`).
* `547`: `prod_fin_ite_le`, `pow_Ssum_eq_prod`, **`hasSum_pow_Ssum`** (`E u^{S_j} = (u/(2−u))^{j+1}`), `Pr_Ssum_le` (Chernoff lower tail
  `P(S_j ≤ L) ≤ (u/(2−u))^{j+1}/u^L`), **`Pr_E1_fail`** (`P(M·2^{S_j} < 3^{j+1}) ≤ 1/M`), and **`Pr_gap_large`**
  (`P(M < (3/2)^{a_i+1}) ≤ 3/M`).
* `548`: `avgm_add`, `osc_add_le`, `osc_sum_le` (subadditivity), `sum_abs_avgm_le`, `osc_le_two_sum` (`Osc g ≤ 2Σ|g|`), `glaw_nonneg`,
  `sum_glaw` (total mass is `Pr`), `glaw_or`, `glaw_exists` (additivity over disjoint events), and **`osc_decomp`**:
  `Osc(law) ≤ Σ_i Osc(g_i) + 2·P(none of the Ev i)` for pairwise disjoint events.
* `549`: `osc_nonneg` and **`piece_osc_le`**: `∀ A, ∃ C ≥ 0`. An event on the first `p + 1` coordinates with `S_p = l` and
  `F_l < 3^n` (`n = p + 1 + q`, `n − m ≤ q`) has `Osc ≤ C·(q − (n−m) + 1)^{−A}·(3^n 2^{−l})^{1/2}`. This chains `osc_sq_le`,
  `high_mass_le` and `chi_high_le`.
* `550`: `Ssum_le_of_le`, `gap_le_Ssum`, `Fsum_lt_of_crossing`, `two_pow_le_sq_three_halves`, the crossing event **`Gev`**
  (first `p` with `M·2^{S_p} ≥ 3^N`, `S_p = l`, and the regularity bounds `3^{j+1} ≤ D·2^{S_j}`, `(3/2)^{a_i+1} ≤ K` up to `p`),
  `Ssum_congr`, `Gev_congr`, `Gev_disjoint`, `Gev_Fsum_lt` (`F_l < 3^N`), `Gev_mass_le` (`3^N 2^{−l} ≤ M`), `Gev_l_lt`, and
  **`not_Gev_imp`** (outside every crossing event, a regularity bound fails before `P` or there is no crossing by `P − 1`).
* `551`: **`osc_law_le`** (`∀ A, ∃ C ≥ 0`. Given `M < 3^n`, `(P+1)DK² ≤ M` and `0 < P ≤ m ≤ n`,
  `Osc_{m,n}(law) ≤ P·L·C·√M/(m − P + 1)^A + 2·P(bad)`) and **`Pr_bad_le`** (given `P ≤ n`, `K²3^n < M2^L` and
  `3^n ≤ M2^{L₀+1}`, `P(bad) ≤ P/D + 3P/K + (u/(2−u))^P/u^{L₀}`).
* `552`: `uc = √2/2`, `chern_sq_le`, `chern_pow_le` (`T^{100} ≤ ((3/10)^{49}3^{50})^n` when `100P ≥ 98n`), `poly_mul_geom_bdd`,
  `osc_law_le_two`, `le_max_one_of_pow_le`, and **`prop114_high`**: `∀ A, ∃ C, ∀ n m, m ≤ n → 99n ≤ 100m →
  n^A·Osc_{m,n}(law of X_n) ≤ C`. This is Tao's (1.28) for `0.99n ≤ m ≤ n`, with parameters `P = m − ⌊n/100⌋`, `D = K = n^{A+2}`,
  `M = (P+1)DK²`, `L = 2n+1`, `L₀ = ⌊log₂ 3^n⌋`, `u = √2/2`.
* `553`: `push` (fiber sums), `avgm_eq_push`, `sum_comp_redm`, `redm_trans`, `push_push`, **`osc_chain`**
  (`Osc_{m,n}(g) ≤ Osc_{n',n}(g) + Osc_{m,n'}(push g)` for `m ≤ n' ≤ n`), and **`push_glaw`** (Tao's consistency (1.23): the law of
  `X_n` pushed to `ℤ/3^{n'}` is the law of `X_{n'}`).
* `554`: `osc_telescope` (strong induction on `n`, stepping `n → n − ⌊n/100⌋`) and **`prop114`**: Tao's Proposition 1.14,
  `∀ A, ∃ K, ∀ 1 ≤ m ≤ n, m^A·Osc_{m,n}(Syrac(ℤ/3^n)) ≤ K`.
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

/-! ## Restricted laws and Tao's factorization (`SESSION 542`) -/

open Classical in
/-- The law of `xsN n n` restricted to an event `Ev` on the tuple: `g(Y) = P(X_n = Y ∧ Ev)`. -/
noncomputable def glaw (n : ℕ) (Ev : (Fin n → ℕ) → Prop) (Y : ZMod (3 ^ n)) : ℝ :=
  ∑' a : Fin n → ℕ, weight n a * if xsN n n (ext a) = Y ∧ Ev a then 1 else 0

theorem summable_weight_mul {n : ℕ} {c : (Fin n → ℕ) → ℂ} (hc : ∀ a, ‖c a‖ ≤ 1) :
    Summable fun a => (weight n a : ℂ) * c a := by
  refine Summable.of_norm_bounded (hasSum_weight n).summable fun a => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg n a)]
  have := weight_nonneg n a
  nlinarith [hc a, norm_nonneg (c a)]

open Classical in
/-- `ĝ(ξ) = E[1_{Ev} e(ξ X_n)]`. -/
theorem fhat_glaw (n : ℕ) (Ev : (Fin n → ℕ) → Prop) (ξ : ZMod (3 ^ n)) :
    fhat n (glaw n Ev) ξ = ∑' a : Fin n → ℕ, (weight n a : ℂ) * if Ev a then eChar n (ξ * xsN n n (ext a)) else 0 := by
  unfold fhat glaw
  have hS : ∀ Y : ZMod (3 ^ n), Summable fun a : Fin n → ℕ =>
      (weight n a : ℂ) * ((if xsN n n (ext a) = Y ∧ Ev a then (1 : ℂ) else 0) * eChar n (ξ * Y)) := by
    intro Y
    refine summable_weight_mul fun a => ?_
    split_ifs <;> simp [norm_eChar]
  have e1 : ∀ Y : ZMod (3 ^ n), (((∑' a : Fin n → ℕ, weight n a * if xsN n n (ext a) = Y ∧ Ev a then (1 : ℝ) else 0) : ℝ) : ℂ) *
      eChar n (ξ * Y) = ∑' a : Fin n → ℕ,
        (weight n a : ℂ) * ((if xsN n n (ext a) = Y ∧ Ev a then (1 : ℂ) else 0) * eChar n (ξ * Y)) := by
    intro Y
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun a => ?_
    split_ifs <;> push_cast <;> ring
  rw [sum_congr rfl fun Y _ => e1 Y, ← Summable.tsum_finsetSum fun Y _ => hS Y]
  refine tsum_congr fun a => ?_
  rw [← mul_sum]
  congr 1
  by_cases hE : Ev a
  · simp only [hE, and_true, if_true, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ]
  · simp [hE]

/-- `e(3^p w)` on `ℤ/3^{p+q}` is `e(w mod 3^q)` on `ℤ/3^q`. -/
theorem eChar_pow_mul (p q : ℕ) (w : ZMod (3 ^ (p + q))) :
    eChar (p + q) (3 ^ p * w) = eChar q (redm (Nat.le_add_left q p) w) := by
  have hw := ZMod.natCast_zmod_val w
  have h1 : (3 : ZMod (3 ^ (p + q))) ^ p * w = ((3 ^ p * w.val : ℕ) : ZMod (3 ^ (p + q))) := by
    conv_lhs => rw [← hw]
    push_cast; ring
  have h2 : redm (Nat.le_add_left q p) w = ((w.val : ℕ) : ZMod (3 ^ q)) := by
    conv_lhs => rw [← hw]
    rw [redm_natCast]
  rw [h1, h2, eChar_natCast, eChar_natCast]
  congr 1
  push_cast
  field_simp
  ring

theorem weight_append (p q : ℕ) (u : Fin p → ℕ) (v : Fin q → ℕ) :
    weight (p + q) (Fin.append u v) = weight p u * weight q v := by
  unfold weight
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem ext_append_left {p q : ℕ} (u : Fin p → ℕ) (v : Fin q → ℕ) {i : ℕ} (hi : i < p) :
    ext (Fin.append u v) i = ext u i := by
  have h' : i < p + q := by omega
  simp only [ext, h', hi, dite_true]
  rw [show (⟨i, h'⟩ : Fin (p + q)) = Fin.castAdd q ⟨i, hi⟩ from rfl, Fin.append_left]

theorem ext_append_right {p q : ℕ} (u : Fin p → ℕ) (v : Fin q → ℕ) {i : ℕ} (hi : i < q) :
    ext (Fin.append u v) (p + i) = ext v i := by
  have h' : p + i < p + q := by omega
  simp only [ext, h', hi, dite_true]
  rw [show (⟨p + i, h'⟩ : Fin (p + q)) = Fin.natAdd p ⟨i, hi⟩ from rfl, Fin.append_right]

theorem sum_ext (p : ℕ) (u : Fin p → ℕ) : ∑ i ∈ range p, (ext u i + 1) = ∑ i : Fin p, (u i + 1) := by
  rw [Finset.sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp [ext]

open Classical in
/-- **Tao's factorization** (§6): if the event only reads the first `p` coordinates and fixes `a_{[1,p]} = l`, the transform of the
restricted law of `X_{p+q}` is a `p`-coordinate sum times `χ_q` at the frequency `(ξ mod 3^q)·2^{−l}`. -/
theorem fhat_glaw_split (p q l : ℕ) (Ev : (Fin p → ℕ) → Prop) (hl : ∀ u, Ev u → ∑ i : Fin p, (u i + 1) = l)
    (ξ : ZMod (3 ^ (p + q))) :
    fhat (p + q) (glaw (p + q) fun a => Ev fun i => a (Fin.castAdd q i)) ξ =
      (∑' u : Fin p → ℕ, (weight p u : ℂ) * if Ev u then eChar (p + q) (ξ * xsN (p + q) p (ext u)) else 0) *
        chiT q (redm (Nat.le_add_left q p) ξ * twoInv q ^ l) := by
  rw [fhat_glaw, chiT_eq_xsN, ← (Fin.appendEquiv p q).tsum_eq]
  have hf : Summable fun u : Fin p → ℕ =>
      ‖(weight p u : ℂ) * if Ev u then eChar (p + q) (ξ * xsN (p + q) p (ext u)) else 0‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => ?_) (hasSum_weight p).summable
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg p u)]
    have := weight_nonneg p u
    split_ifs <;> simp [norm_eChar, this]
  have hg : Summable fun v : Fin q → ℕ =>
      ‖(weight q v : ℂ) * eChar q (redm (Nat.le_add_left q p) ξ * twoInv q ^ l * xsN q q (ext v))‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_) (hasSum_weight q).summable
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg q v), norm_eChar, mul_one]
  rw [tsum_mul_tsum_of_summable_norm hf hg]
  refine tsum_congr fun ⟨u, v⟩ => ?_
  have hA : (Fin.appendEquiv p q) (u, v) = Fin.append u v := rfl
  simp only [hA, Fin.append_left]
  rw [weight_append]
  by_cases hE : Ev u
  · simp only [hE, if_true]
    have hX : xsN (p + q) (p + q) (ext (Fin.append u v)) =
        xsN (p + q) p (ext u) + 3 ^ p * twoInv (p + q) ^ l * xsN (p + q) q (ext v) := by
      rw [xsN_add, xsN_congr (p + q) p fun i hi => ext_append_left u v hi,
        xsN_congr (p + q) q (b := ext v) fun i hi => ext_append_right u v hi]
      congr 3
      rw [sum_congr rfl fun i hi => by rw [ext_append_left u v (mem_range.mp hi)], sum_ext, hl u hE]
    have hred : redm (Nat.le_add_left q p) (ξ * twoInv (p + q) ^ l * xsN (p + q) q (ext v)) =
        redm (Nat.le_add_left q p) ξ * twoInv q ^ l * xsN q q (ext v) := by
      have h2 : redm (Nat.le_add_left q p) (twoInv (p + q)) = twoInv q := by
        refine eq_twoInv ?_
        rw [← map_ofNat (redm (Nat.le_add_left q p)) 2, ← map_mul, two_mul_twoInv, map_one]
      rw [map_mul, map_mul, map_pow, h2, redm_xsN]
    rw [hX, mul_add, eChar_add, show ξ * (3 ^ p * twoInv (p + q) ^ l * xsN (p + q) q (ext v)) =
      3 ^ p * (ξ * twoInv (p + q) ^ l * xsN (p + q) q (ext v)) by ring, eChar_pow_mul, hred]
    push_cast; ring
  · simp [hE]

/-! ## Injectivity of offsets: Tao's Lemma 6.2 and Corollary 6.3 (`SESSION 543`) -/

/-- Partial sums `S_j(a) = Σ_{i ≤ j} (a_i + 1)`. -/
def Ssum (a : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range (j + 1), (a i + 1)

theorem Ssum_succ (a : ℕ → ℕ) (j : ℕ) : Ssum a (j + 1) = Ssum a j + (a (j + 1) + 1) := by
  unfold Ssum; rw [sum_range_succ]

theorem Ssum_shift (a : ℕ → ℕ) (j : ℕ) : Ssum a (j + 1) = (a 0 + 1) + Ssum (fun i => a (i + 1)) j := by
  unfold Ssum; rw [sum_range_succ']; ring

theorem Ssum_mono (a : ℕ → ℕ) {i j : ℕ} (h : i < j) : Ssum a i + 1 ≤ Ssum a j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [Ssum_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · have := ih h'; omega
    · subst h'; omega

/-- Closed form: `X_p(a) = Σ_{j<p} 3^j 2^{−S_j(a)}`. -/
theorem xsN_eq_sum (N : ℕ) : ∀ (p : ℕ) (a : ℕ → ℕ), xsN N p a = ∑ j ∈ range p, 3 ^ j * twoInv N ^ Ssum a j
  | 0, _ => by simp [xsN]
  | p + 1, a => by
    rw [xsN, xsN_eq_sum N p, sum_range_succ']
    have h0 : Ssum a 0 = a 0 + 1 := by simp [Ssum]
    simp only [Ssum_shift, h0, pow_zero, one_mul]
    rw [mul_add, mul_one, mul_sum, mul_sum, add_comm]
    congr 1
    refine sum_congr rfl fun j _ => by ring

/-- Tao's offset as a natural number: `F_l(a) = Σ_{j<p} 3^j 2^{l − S_j(a)}`. -/
def Fsum (p : ℕ) (a : ℕ → ℕ) (l : ℕ) : ℕ := ∑ j ∈ range p, 3 ^ j * 2 ^ (l - Ssum a j)

theorem two_pow_mul_twoInv_pow (N : ℕ) {s l : ℕ} (h : s ≤ l) :
    (2 : ZMod (3 ^ N)) ^ l * twoInv N ^ s = 2 ^ (l - s) := by
  conv_lhs => rw [show l = (l - s) + s by omega, pow_add, mul_assoc, ← mul_pow, two_mul_twoInv, one_pow, mul_one]

/-- `2^l X_p(a) = F_l(a)` in `ℤ/3^N` when `S_{p−1}(a) ≤ l`. -/
theorem two_pow_mul_xsN (N p : ℕ) (a : ℕ → ℕ) (l : ℕ) (hl : ∀ j < p, Ssum a j ≤ l) :
    (2 : ZMod (3 ^ N)) ^ l * xsN N p a = (Fsum p a l : ZMod (3 ^ N)) := by
  rw [xsN_eq_sum, Fsum, mul_sum]; push_cast
  refine sum_congr rfl fun j hj => ?_
  rw [mul_left_comm, two_pow_mul_twoInv_pow N (hl j (mem_range.mp hj))]

theorem Fsum_congr (p : ℕ) {a b : ℕ → ℕ} (h : ∀ i < p, a i = b i) (l : ℕ) : Fsum p a l = Fsum p b l := by
  unfold Fsum
  refine sum_congr rfl fun j hj => ?_
  have : Ssum a j = Ssum b j := by
    unfold Ssum; refine sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hi hj
    rw [h i (by omega)]
  rw [this]

/-- Pulling out the last gap: `F_l(a) = 2^{l − S_{p−1}} F_{S_{p−1}}(a)` on `p` terms. -/
theorem Fsum_factor (p : ℕ) (a : ℕ → ℕ) {l : ℕ} (hl : Ssum a p ≤ l) :
    Fsum (p + 1) a l = 2 ^ (l - Ssum a p) * Fsum (p + 1) a (Ssum a p) := by
  unfold Fsum; rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hm : Ssum a j ≤ Ssum a p := by
    rcases Nat.lt_or_ge j p with h | h
    · have := Ssum_mono a h; omega
    · rw [show j = p by omega]
  rw [mul_left_comm, ← pow_add]; congr 2; omega

theorem Fsum_odd (p : ℕ) (a : ℕ → ℕ) : Fsum (p + 1) a (Ssum a p) % 2 = 1 := by
  unfold Fsum
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.add_mod]
  have hev : (∑ j ∈ range p, 3 ^ j * 2 ^ (Ssum a p - Ssum a j)) % 2 = 0 := by
    have hterm : ∀ j ∈ range p, (3 ^ j * 2 ^ (Ssum a p - Ssum a j)) % 2 = 0 := by
      intro j hj
      have := Ssum_mono a (mem_range.mp hj)
      rw [show Ssum a p - Ssum a j = (Ssum a p - Ssum a j - 1) + 1 by omega, pow_succ]
      simp [Nat.mul_mod, Nat.pow_mod]
    rw [Finset.sum_nat_mod, Finset.sum_eq_zero hterm, Nat.zero_mod]
  rw [hev, Nat.pow_mod]; norm_num

theorem two_pow_mul_odd_inj : ∀ {s t x y : ℕ}, x % 2 = 1 → y % 2 = 1 → 2 ^ s * x = 2 ^ t * y → s = t ∧ x = y
  | 0, 0, x, y, _, _, h => by simpa using h
  | s + 1, 0, x, y, _, hy, h => by
    exfalso; have := congrArg (· % 2) h; simp [pow_succ, Nat.mul_mod, hy] at this
  | 0, t + 1, x, y, hx, _, h => by
    exfalso; have := congrArg (· % 2) h; simp [pow_succ, Nat.mul_mod, hx] at this
  | s + 1, t + 1, x, y, hx, hy, h => by
    have h' : 2 ^ s * x = 2 ^ t * y := by
      rw [pow_succ, pow_succ] at h
      have : 2 * (2 ^ s * x) = 2 * (2 ^ t * y) := by linarith
      omega
    obtain ⟨h1, h2⟩ := two_pow_mul_odd_inj hx hy h'
    refine ⟨by omega, h2⟩

/-- **Tao's Lemma 6.2** (injectivity of offsets), in integer form: two tuples with `S_p = l` and the same `Fsum p a l` agree on `i ≤ p`. -/
theorem Fsum_inj : ∀ (p : ℕ) {a b : ℕ → ℕ} {l : ℕ}, Ssum a p = l → Ssum b p = l →
    Fsum (p + 1) a l = Fsum (p + 1) b l → ∀ i ≤ p, a i = b i
  | 0, a, b, l, ha, hb, _ => by
    intro i hi
    have : i = 0 := by omega
    subst this
    simp only [Ssum, zero_add, sum_range_one] at ha hb; omega
  | p + 1, a, b, l, ha, hb, hF => by
    rw [Ssum_succ] at ha hb
    have hFa : Fsum (p + 1 + 1) a l = Fsum (p + 1) a l + 3 ^ (p + 1) := by
      unfold Fsum; rw [sum_range_succ, show l - Ssum a (p + 1) = 0 by rw [Ssum_succ]; omega, pow_zero, mul_one]
    have hFb : Fsum (p + 1 + 1) b l = Fsum (p + 1) b l + 3 ^ (p + 1) := by
      unfold Fsum; rw [sum_range_succ, show l - Ssum b (p + 1) = 0 by rw [Ssum_succ]; omega, pow_zero, mul_one]
    have h1 : Fsum (p + 1) a l = Fsum (p + 1) b l := by omega
    rw [Fsum_factor p a (by omega), Fsum_factor p b (by omega)] at h1
    obtain ⟨hs, hx⟩ := two_pow_mul_odd_inj (Fsum_odd p a) (Fsum_odd p b) h1
    have hS : Ssum a p = Ssum b p := by omega
    have ih := Fsum_inj p rfl hS.symm (by rw [hS] at hx ⊢; refine hx)
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_iff.mpr hi) with h | h
    · refine ih i (by omega)
    · subst h; omega

/-- **Tao's Corollary 6.3**, abstract form: if `S_p(a) = S_p(b) = l` and both `F_l < 3^N`, then `X_{p+1}(a) = X_{p+1}(b)` in `ℤ/3^N`
forces `a_i = b_i` for `i ≤ p`. -/
theorem xsN_inj (N p : ℕ) {a b : ℕ → ℕ} {l : ℕ} (ha : Ssum a p = l) (hb : Ssum b p = l)
    (hFa : Fsum (p + 1) a l < 3 ^ N) (hFb : Fsum (p + 1) b l < 3 ^ N) (h : xsN N (p + 1) a = xsN N (p + 1) b) :
    ∀ i ≤ p, a i = b i := by
  have hle : ∀ (c : ℕ → ℕ), Ssum c p = l → ∀ j < p + 1, Ssum c j ≤ l := by
    intro c hc j hj
    rcases Nat.lt_or_ge j p with h' | h'
    · have := Ssum_mono c h'; omega
    · rw [show j = p by omega, hc]
  have e := congrArg ((2 : ZMod (3 ^ N)) ^ l * ·) h
  rw [two_pow_mul_xsN N (p + 1) a l (hle a ha), two_pow_mul_xsN N (p + 1) b l (hle b hb),
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hFa, Nat.mod_eq_of_lt hFb] at e
  refine Fsum_inj p ha hb e

/-! ## The collision bound and Tao's (6.11) (`SESSION 544`) -/

open Classical in
/-- The law of the `p`-coordinate offset `xsN N p` in `ℤ/3^N`, restricted to `Ev`. -/
noncomputable def glawP (N p : ℕ) (Ev : (Fin p → ℕ) → Prop) (Y : ZMod (3 ^ N)) : ℝ :=
  ∑' u : Fin p → ℕ, weight p u * if xsN N p (ext u) = Y ∧ Ev u then 1 else 0

theorem summable_weight_ite {p : ℕ} (P : (Fin p → ℕ) → Prop) [DecidablePred P] :
    Summable fun u : Fin p → ℕ => weight p u * if P u then (1 : ℝ) else 0 :=
  Summable.of_nonneg_of_le (fun u => mul_nonneg (weight_nonneg p u) (by split_ifs <;> norm_num))
    (fun u => by have := weight_nonneg p u; split_ifs <;> simp [this]) (hasSum_weight p).summable

open Classical in
theorem fhat_glawP (N p : ℕ) (Ev : (Fin p → ℕ) → Prop) (ξ : ZMod (3 ^ N)) :
    fhat N (glawP N p Ev) ξ = ∑' u : Fin p → ℕ, (weight p u : ℂ) * if Ev u then eChar N (ξ * xsN N p (ext u)) else 0 := by
  unfold fhat glawP
  have hS : ∀ Y : ZMod (3 ^ N), Summable fun u : Fin p → ℕ =>
      (weight p u : ℂ) * ((if xsN N p (ext u) = Y ∧ Ev u then (1 : ℂ) else 0) * eChar N (ξ * Y)) := by
    intro Y
    refine summable_weight_mul fun u => ?_
    split_ifs <;> simp [norm_eChar]
  have e1 : ∀ Y : ZMod (3 ^ N), (((∑' u : Fin p → ℕ, weight p u * if xsN N p (ext u) = Y ∧ Ev u then (1 : ℝ) else 0) : ℝ) : ℂ) *
      eChar N (ξ * Y) = ∑' u : Fin p → ℕ,
        (weight p u : ℂ) * ((if xsN N p (ext u) = Y ∧ Ev u then (1 : ℂ) else 0) * eChar N (ξ * Y)) := by
    intro Y
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun u => ?_
    split_ifs <;> push_cast <;> ring
  rw [sum_congr rfl fun Y _ => e1 Y, ← Summable.tsum_finsetSum fun Y _ => hS Y]
  refine tsum_congr fun u => ?_
  rw [← mul_sum]
  congr 1
  by_cases hE : Ev u
  · simp only [hE, and_true, if_true, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ]
  · simp [hE]

theorem weight_eq_pow (p : ℕ) (u : Fin (p + 1) → ℕ) : weight (p + 1) u = (1 / 2 : ℝ) ^ Ssum (ext u) p := by
  unfold weight Ssum
  rw [prod_pow_eq_pow_sum, sum_ext]

open Classical in
theorem glawP_nonneg (N p : ℕ) (Ev : (Fin p → ℕ) → Prop) (Y : ZMod (3 ^ N)) : 0 ≤ glawP N p Ev Y :=
  tsum_nonneg fun u => mul_nonneg (weight_nonneg p u) (by split_ifs <;> norm_num)

open Classical in
theorem sum_glawP_le (N p : ℕ) (Ev : (Fin p → ℕ) → Prop) : ∑ Y : ZMod (3 ^ N), glawP N p Ev Y ≤ 1 := by
  unfold glawP
  rw [← Summable.tsum_finsetSum fun Y _ => summable_weight_ite _]
  calc ∑' u : Fin p → ℕ, ∑ Y : ZMod (3 ^ N), weight p u * (if xsN N p (ext u) = Y ∧ Ev u then (1 : ℝ) else 0)
      ≤ ∑' u : Fin p → ℕ, weight p u := by
        refine Summable.tsum_le_tsum (fun u => ?_)
          (Summable.of_nonneg_of_le (fun u => sum_nonneg fun Y _ =>
            mul_nonneg (weight_nonneg p u) (by split_ifs <;> norm_num)) (fun u => ?_) (hasSum_weight p).summable)
          (hasSum_weight p).summable
        · rw [← mul_sum]
          have hw := weight_nonneg p u
          have : ∑ Y : ZMod (3 ^ N), (if xsN N p (ext u) = Y ∧ Ev u then (1 : ℝ) else 0) ≤ 1 := by
            by_cases hE : Ev u
            · simp [hE]
            · simp [hE]
          nlinarith
        · rw [← mul_sum]
          have hw := weight_nonneg p u
          have : ∑ Y : ZMod (3 ^ N), (if xsN N p (ext u) = Y ∧ Ev u then (1 : ℝ) else 0) ≤ 1 := by
            by_cases hE : Ev u
            · simp [hE]
            · simp [hE]
          nlinarith
    _ = 1 := (hasSum_weight p).tsum_eq

open Classical in
/-- **Each residue carries at most one admissible tuple** (Tao, after Corollary 6.3): on `Ev ⊆ {S_p = l, F_l < 3^N}`,
`P(X_{p+1} = Y ∧ Ev) ≤ 2^{−l}`. -/
theorem glawP_le (N p l : ℕ) (Ev : (Fin (p + 1) → ℕ) → Prop)
    (hEv : ∀ u, Ev u → Ssum (ext u) p = l ∧ Fsum (p + 1) (ext u) l < 3 ^ N) (Y : ZMod (3 ^ N)) :
    glawP N (p + 1) Ev Y ≤ (1 / 2 : ℝ) ^ l := by
  unfold glawP
  by_cases hex : ∃ u0, xsN N (p + 1) (ext u0) = Y ∧ Ev u0
  · obtain ⟨u0, hu0⟩ := hex
    rw [tsum_eq_single u0]
    · rw [if_pos hu0, mul_one, weight_eq_pow, (hEv u0 hu0.2).1]
    · intro u hu
      rw [if_neg, mul_zero]
      intro hY
      refine hu ?_
      obtain ⟨hs, hF⟩ := hEv u hY.2
      obtain ⟨hs0, hF0⟩ := hEv u0 hu0.2
      have hag := xsN_inj N p hs hs0 hF hF0 (hY.1.trans hu0.1.symm)
      funext i
      have := hag i (by omega)
      simpa [ext, i.isLt] using this
  · push Not at hex
    have hz : (fun u : Fin (p + 1) → ℕ => weight (p + 1) u * if xsN N (p + 1) (ext u) = Y ∧ Ev u then (1 : ℝ) else 0) =
        fun _ => 0 := by
      funext u; rw [if_neg (fun h => hex u h.1 h.2), mul_zero]
    rw [hz, tsum_zero]; positivity

open Classical in
/-- **The collision bound**: `Σ_ξ |ĥ(ξ)|² = 3^N Σ_Y h(Y)² ≤ 3^N 2^{−l}` for `h = P(X_{p+1} = · ∧ Ev)`. -/
theorem sum_norm_fhat_glawP_le (N p l : ℕ) (Ev : (Fin (p + 1) → ℕ) → Prop)
    (hEv : ∀ u, Ev u → Ssum (ext u) p = l ∧ Fsum (p + 1) (ext u) l < 3 ^ N) :
    ∑ ξ : ZMod (3 ^ N), ‖fhat N (glawP N (p + 1) Ev) ξ‖ ^ 2 ≤ 3 ^ N * (1 / 2 : ℝ) ^ l := by
  rw [plancherel]
  have h3 : (0 : ℝ) ≤ 3 ^ N := by positivity
  refine mul_le_mul_of_nonneg_left ?_ h3
  calc ∑ Y : ZMod (3 ^ N), glawP N (p + 1) Ev Y ^ 2 ≤ ∑ Y : ZMod (3 ^ N), (1 / 2 : ℝ) ^ l * glawP N (p + 1) Ev Y := by
        refine sum_le_sum fun Y _ => ?_
        have h0 := glawP_nonneg N (p + 1) Ev Y
        have h1 := glawP_le N p l Ev hEv Y
        nlinarith
    _ = (1 / 2 : ℝ) ^ l * ∑ Y : ZMod (3 ^ N), glawP N (p + 1) Ev Y := by rw [mul_sum]
    _ ≤ (1 / 2 : ℝ) ^ l * 1 := by gcongr; refine sum_glawP_le N (p + 1) Ev
    _ = (1 / 2 : ℝ) ^ l := mul_one _

open Classical in
/-- **Tao's (6.11) bound**: for an event on `a_1..a_{p+1}` inside `{S_p = l, F_l < 3^n}`, and `|χ_q| ≤ B` at the high frequencies,
the high-frequency mass of the restricted law of `X_{p+1+q}` is at most `B²·3^{p+1+q}·2^{−l}`. -/
theorem high_mass_le (p q l m : ℕ) (Ev : (Fin (p + 1) → ℕ) → Prop)
    (hEv : ∀ u, Ev u → Ssum (ext u) p = l ∧ Fsum (p + 1) (ext u) l < 3 ^ (p + 1 + q)) {B : ℝ}
    (hB : ∀ ξ : ZMod (3 ^ (p + 1 + q)), ξ * 3 ^ m ≠ 0 → ‖chiT q (redm (Nat.le_add_left q (p + 1)) ξ * twoInv q ^ l)‖ ≤ B) :
    ∑ ξ : ZMod (3 ^ (p + 1 + q)), (if ξ * 3 ^ m = 0 then 0 else
      ‖fhat (p + 1 + q) (glaw (p + 1 + q) fun a => Ev fun i => a (Fin.castAdd q i)) ξ‖ ^ 2) ≤
      B ^ 2 * (3 ^ (p + 1 + q) * (1 / 2 : ℝ) ^ l) := by
  have hl : ∀ u, Ev u → ∑ i : Fin (p + 1), (u i + 1) = l := by
    intro u hu; rw [← sum_ext]; refine (hEv u hu).1
  have hsplit := fun ξ => fhat_glaw_split (p + 1) q l Ev hl ξ
  rw [mul_comm]
  have key := sum_norm_fhat_glawP_le (p + 1 + q) p l Ev hEv
  calc ∑ ξ : ZMod (3 ^ (p + 1 + q)), (if ξ * 3 ^ m = 0 then 0 else
        ‖fhat (p + 1 + q) (glaw (p + 1 + q) fun a => Ev fun i => a (Fin.castAdd q i)) ξ‖ ^ 2)
      ≤ ∑ ξ : ZMod (3 ^ (p + 1 + q)), ‖fhat (p + 1 + q) (glawP (p + 1 + q) (p + 1) Ev) ξ‖ ^ 2 * B ^ 2 := by
        refine sum_le_sum fun ξ _ => ?_
        split_ifs with hξ
        · positivity
        · rw [hsplit ξ, ← fhat_glawP, norm_mul, mul_pow]
          gcongr
          refine hB ξ hξ
    _ = (∑ ξ : ZMod (3 ^ (p + 1 + q)), ‖fhat (p + 1 + q) (glawP (p + 1 + q) (p + 1) Ev) ξ‖ ^ 2) * B ^ 2 := by
        rw [sum_mul]
    _ ≤ 3 ^ (p + 1 + q) * (1 / 2 : ℝ) ^ l * B ^ 2 := by gcongr

/-! ## Consistency of `χ` and the high-frequency bound (`SESSION 545`) -/

/-- `e(3^j w)` on `ℤ/3^{r+j}` is `e(w mod 3^r)`. -/
theorem eChar_pow_mul' (r j : ℕ) (w : ZMod (3 ^ (r + j))) :
    eChar (r + j) (3 ^ j * w) = eChar r (redm (Nat.le_add_right r j) w) := by
  have hw := ZMod.natCast_zmod_val w
  have h1 : (3 : ZMod (3 ^ (r + j))) ^ j * w = ((3 ^ j * w.val : ℕ) : ZMod (3 ^ (r + j))) := by
    conv_lhs => rw [← hw]
    push_cast; ring
  have h2 : redm (Nat.le_add_right r j) w = ((w.val : ℕ) : ZMod (3 ^ r)) := by
    conv_lhs => rw [← hw]
    rw [redm_natCast]
  rw [h1, h2, eChar_natCast, eChar_natCast]
  congr 1
  push_cast
  field_simp
  ring

/-- Mod `3^r`, `xsN r (r + j)` is `xsN r r`. -/
theorem xsN_mod (r j : ℕ) (a : ℕ → ℕ) : xsN r (r + j) a = xsN r r a := by
  rw [xsN_add]
  have : (3 : ZMod (3 ^ r)) ^ r = 0 := by
    have : ((3 ^ r : ℕ) : ZMod (3 ^ r)) = 0 := ZMod.natCast_self _
    push_cast at this; refine this
  rw [this]; ring

/-- **Consistency (1.23) at the level of characteristic functions**: `χ_{r+j}(3^j y) = χ_r(y mod 3^r)`. -/
theorem chiT_three_pow_mul (r j : ℕ) (y : ZMod (3 ^ (r + j))) :
    chiT (r + j) (3 ^ j * y) = chiT r (redm (Nat.le_add_right r j) y) := by
  rw [chiT_eq_xsN, chiT_eq_xsN, ← (Fin.appendEquiv r j).tsum_eq]
  have hf : Summable fun u : Fin r → ℕ =>
      ‖(weight r u : ℂ) * eChar r (redm (Nat.le_add_right r j) y * xsN r r (ext u))‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => ?_) (hasSum_weight r).summable
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg r u), norm_eChar, mul_one]
  have hg : Summable fun v : Fin j → ℕ => ‖(weight j v : ℂ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_) (hasSum_weight j).summable
    rw [Complex.norm_real, Real.norm_of_nonneg (weight_nonneg j v)]
  have hone : (∑' v : Fin j → ℕ, (weight j v : ℂ)) = 1 := by
    rw [← Complex.ofReal_tsum, (hasSum_weight j).tsum_eq]; simp
  rw [← mul_one (∑' u : Fin r → ℕ, _), ← hone, tsum_mul_tsum_of_summable_norm hf hg]
  refine tsum_congr fun ⟨u, v⟩ => ?_
  have hA : (Fin.appendEquiv r j) (u, v) = Fin.append u v := rfl
  simp only [hA]
  rw [weight_append, mul_assoc, eChar_pow_mul', map_mul, redm_xsN, xsN_mod,
    xsN_congr r r fun i hi => ext_append_left u v hi]
  push_cast; ring

/-- **The high-frequency bound on `χ_q`** (Tao, §6): for every `A` there is `C` such that, when `ξ ∈ ℤ/3^n` has `ξ·3^m ≠ 0` and
`n − m ≤ q ≤ n`, `(q − (n − m) + 1)^A·|χ_q((ξ mod 3^q)·2^{−l})| ≤ C`. -/
theorem chi_high_le (A : ℕ) : ∃ C : ℝ, ∀ (n m q : ℕ) (h : q ≤ n) (ξ : ZMod (3 ^ n)), ξ * 3 ^ m ≠ 0 → n - m ≤ q →
    ∀ l : ℕ, ((q : ℝ) - (n - m : ℕ) + 1) ^ A * ‖chiT q (redm h ξ * twoInv q ^ l)‖ ≤ C := by
  obtain ⟨C, hC⟩ := Riemann.Collatz.Tao.Walk.chiT_decay A
  refine ⟨C, fun n m q h ξ hξ hq l => ?_⟩
  set v := ξ.val with hv
  have hξv : ξ = (v : ZMod (3 ^ n)) := (ZMod.natCast_zmod_val ξ).symm
  have hv0 : v ≠ 0 := by
    intro h0; refine hξ ?_; rw [hξv, h0]; simp
  obtain ⟨j, t, ht3, hvt⟩ := Nat.exists_eq_pow_mul_and_not_dvd hv0 3 (by norm_num)
  have hj : j < n - m := by
    by_contra hjm; push Not at hjm
    refine hξ ?_
    rw [hξv, hvt]
    have : (3 ^ n : ℕ) ∣ 3 ^ j * t * 3 ^ m := by
      have hd : (3 ^ n : ℕ) ∣ 3 ^ j * 3 ^ m := by rw [← pow_add]; refine pow_dvd_pow 3 (by omega)
      refine dvd_trans hd ⟨t, by ring⟩
    have h0 : ((3 ^ j * t * 3 ^ m : ℕ) : ZMod (3 ^ n)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr this
    push_cast at h0 ⊢; refine h0
  obtain ⟨r, rfl⟩ : ∃ r, q = r + j := ⟨q - j, by omega⟩
  have hr1 : 1 ≤ r := by omega
  have hred : redm h ξ * twoInv (r + j) ^ l = 3 ^ j * ((t : ZMod (3 ^ (r + j))) * twoInv (r + j) ^ l) := by
    rw [hξv, redm_natCast, hvt]; push_cast; ring
  rw [hred, chiT_three_pow_mul]
  set ζ := redm (Nat.le_add_right r j) ((t : ZMod (3 ^ (r + j))) * twoInv (r + j) ^ l) with hζ
  have hζ3 : ¬ 3 ∣ ζ.val := by
    intro h3
    have h31 : (3 : ℕ) ^ 1 ∣ ζ.val := by simpa using h3
    have hz := (redm_eq_zero_iff hr1 ζ).mpr h31
    have h2 : redm hr1 (twoInv r) = twoInv 1 := by
      refine eq_twoInv ?_
      rw [← map_ofNat (redm hr1) 2, ← map_mul, two_mul_twoInv, map_one]
    have h2' : redm (Nat.le_add_right r j) (twoInv (r + j)) = twoInv r := by
      refine eq_twoInv ?_
      rw [← map_ofNat (redm (Nat.le_add_right r j)) 2, ← map_mul, two_mul_twoInv, map_one]
    rw [hζ, map_mul, map_pow, h2', redm_natCast, map_mul, map_pow, h2, redm_natCast] at hz
    have hu : (twoInv 1) ^ l * 2 ^ l = 1 := by rw [← mul_pow, mul_comm, two_mul_twoInv, one_pow]
    have ht0 : ((t : ℕ) : ZMod (3 ^ 1)) = 0 := by
      have := congrArg (· * (2 : ZMod (3 ^ 1)) ^ l) hz
      simp only [zero_mul] at this
      rw [mul_assoc, hu, mul_one] at this; refine this
    refine ht3 ?_
    have := (ZMod.natCast_eq_zero_iff t (3 ^ 1)).mp ht0
    simpa using this
  have hb := hC r ζ hζ3
  have hle : ((r + j : ℕ) : ℝ) - ((n - m : ℕ) : ℝ) + 1 ≤ (r : ℝ) + 1 := by
    have : ((n - m : ℕ) : ℝ) ≥ (j : ℝ) + 1 := by
      have : j + 1 ≤ n - m := hj
      exact_mod_cast this
    push_cast; linarith
  have hnn : 0 ≤ ((r + j : ℕ) : ℝ) - ((n - m : ℕ) : ℝ) + 1 := by
    have : ((n - m : ℕ) : ℝ) ≤ ((r + j : ℕ) : ℝ) := by exact_mod_cast hq
    linarith
  calc (((r + j : ℕ) : ℝ) - ((n - m : ℕ) : ℝ) + 1) ^ A * ‖chiT r ζ‖ ≤ ((r : ℝ) + 1) ^ A * ‖chiT r ζ‖ := by
        gcongr
    _ ≤ C := hb

/-! ## Probability on `Geom(2)` tuples: moments, union bounds, marginals (`SESSION 546`) -/

open Classical in
/-- Probability of an event on `n` i.i.d. `Geom(2)` coordinates (`P(a_i = k) = 2^{−(k+1)}`). -/
noncomputable def Pr (n : ℕ) (Ev : (Fin n → ℕ) → Prop) : ℝ := ∑' a : Fin n → ℕ, weight n a * if Ev a then 1 else 0

theorem summable_weight_mul_real {n : ℕ} (c : (Fin n → ℕ) → ℝ) (h0 : ∀ a, 0 ≤ c a) (h1 : ∀ a, c a ≤ 1) :
    Summable fun a => weight n a * c a :=
  Summable.of_nonneg_of_le (fun a => mul_nonneg (weight_nonneg n a) (h0 a))
    (fun a => by have := weight_nonneg n a; nlinarith [h0 a, h1 a]) (hasSum_weight n).summable

theorem Pr_nonneg (n : ℕ) (Ev : (Fin n → ℕ) → Prop) : 0 ≤ Pr n Ev := by
  classical
  refine tsum_nonneg fun a => mul_nonneg (weight_nonneg n a) (by split_ifs <;> norm_num)

theorem Pr_mono (n : ℕ) {Ev Ev' : (Fin n → ℕ) → Prop} (h : ∀ a, Ev a → Ev' a) : Pr n Ev ≤ Pr n Ev' := by
  classical
  unfold Pr
  refine Summable.tsum_le_tsum (fun a => ?_) (summable_weight_ite _) (summable_weight_ite _)
  have := weight_nonneg n a
  by_cases h1 : Ev a
  · rw [if_pos h1, if_pos (h a h1)]
  · rw [if_neg h1]; split_ifs <;> simp [this]

theorem Pr_le_one (n : ℕ) (Ev : (Fin n → ℕ) → Prop) : Pr n Ev ≤ 1 := by
  classical
  unfold Pr
  calc ∑' a : Fin n → ℕ, weight n a * (if Ev a then (1 : ℝ) else 0) ≤ ∑' a : Fin n → ℕ, weight n a :=
        Summable.tsum_le_tsum (fun a => by have := weight_nonneg n a; split_ifs <;> simp [this])
          (summable_weight_ite _) (hasSum_weight n).summable
    _ = 1 := (hasSum_weight n).tsum_eq

theorem Pr_or_le (n : ℕ) (Ev Ev' : (Fin n → ℕ) → Prop) : Pr n (fun a => Ev a ∨ Ev' a) ≤ Pr n Ev + Pr n Ev' := by
  classical
  unfold Pr
  have hS := fun (P : (Fin n → ℕ) → Prop) => summable_weight_mul_real (fun a => if P a then (1 : ℝ) else 0)
    (fun a => by split_ifs <;> norm_num) (fun a => by split_ifs <;> norm_num)
  rw [← Summable.tsum_add (hS Ev) (hS Ev')]
  refine Summable.tsum_le_tsum (fun a => ?_) (hS _) ((hS Ev).add (hS Ev'))
  have := weight_nonneg n a
  by_cases h1 : Ev a <;> by_cases h2 : Ev' a <;> simp [h1, h2, this]

/-- The union bound over a finite index set. -/
theorem Pr_exists_le (n : ℕ) {ι : Type*} (s : Finset ι) (Ev : ι → (Fin n → ℕ) → Prop) :
    Pr n (fun a => ∃ i ∈ s, Ev i a) ≤ ∑ i ∈ s, Pr n (Ev i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Pr]
  | insert x s hx ih =>
    rw [sum_insert hx]
    refine le_trans (Pr_mono n (Ev' := fun a => Ev x a ∨ ∃ i ∈ s, Ev i a) fun a ⟨i, hi, h⟩ => ?_)
      ((Pr_or_le n _ _).trans (by linarith))
    rcases mem_insert.mp hi with rfl | hi'
    · refine Or.inl h
    · refine Or.inr ⟨i, hi', h⟩

theorem hasSum_geom_t {t : ℝ} (h0 : 0 ≤ t) (h2 : t < 2) :
    HasSum (fun k : ℕ => ((1 : ℝ) / 2) ^ (k + 1) * t ^ (k + 1)) (t / (2 - t)) := by
  have hr : t / 2 < 1 := by linarith
  have h := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left (t / 2)
  have e : t / 2 * (1 - t / 2)⁻¹ = t / (2 - t) := by field_simp
  rw [e] at h
  refine h.congr_fun fun k => ?_
  rw [← mul_pow, pow_succ]; ring

/-- **The product moment**: `E Π_i t_i^{a_i+1} = Π_i t_i/(2 − t_i)` for `0 ≤ t_i < 2`. -/
theorem hasSum_weight_mul_prod : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, 0 ≤ t i) → (∀ i, t i < 2) →
    HasSum (fun a : Fin n → ℕ => weight n a * ∏ i, t i ^ (a i + 1)) (∏ i, t i / (2 - t i))
  | 0, t, _, _ => by
    simp only [univ_eq_empty, prod_empty, mul_one]
    refine hasSum_weight 0
  | n + 1, t, h0, h2 => by
    have ih := hasSum_weight_mul_prod n (fun i => t i.succ) (fun i => h0 _) (fun i => h2 _)
    have hg := hasSum_geom_t (h0 0) (h2 0)
    have hn1 : Summable fun k : ℕ => ‖((1 : ℝ) / 2) ^ (k + 1) * t 0 ^ (k + 1)‖ :=
      hg.summable.congr fun k => by rw [Real.norm_eq_abs, abs_of_nonneg (by have := h0 0; positivity)]
    have hn2 : Summable fun a : Fin n → ℕ => ‖weight n a * ∏ i, t i.succ ^ (a i + 1)‖ :=
      ih.summable.congr fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_nonneg n a)
          (prod_nonneg fun i _ => pow_nonneg (h0 _) _))]
    have hs := summable_mul_of_summable_norm (R := ℝ) hn1 hn2
    have hprod := HasSum.mul hg ih hs
    rw [Fin.prod_univ_succ]
    rw [← (Fin.consEquiv fun _ => ℕ).hasSum_iff]
    refine hprod.congr_fun fun x => ?_
    have hx : (Fin.consEquiv fun _ => ℕ) x = Fin.cons x.1 x.2 := rfl
    simp only [Function.comp, hx, weight_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

open Classical in
/-- **Markov's inequality** on tuples: if `f ≥ 1` on the event and `f ≥ 0`, then `P(Ev) ≤ E f`. -/
theorem Pr_le_moment (n : ℕ) (Ev : (Fin n → ℕ) → Prop) {f : (Fin n → ℕ) → ℝ} (hf0 : ∀ a, 0 ≤ f a)
    (hf1 : ∀ a, Ev a → 1 ≤ f a) {E : ℝ} (hE : HasSum (fun a => weight n a * f a) E) : Pr n Ev ≤ E := by
  unfold Pr
  rw [← hE.tsum_eq]
  refine Summable.tsum_le_tsum (fun a => ?_) (summable_weight_ite _) hE.summable
  have := weight_nonneg n a
  split_ifs with h
  · rw [mul_one]; nlinarith [hf1 a h]
  · rw [mul_zero]; refine mul_nonneg this (hf0 a)

open Classical in
/-- **Marginals**: an event reading only the first `p` coordinates has the same probability on `p + q` coordinates. -/
theorem Pr_castAdd (p q : ℕ) (Ev : (Fin p → ℕ) → Prop) :
    Pr (p + q) (fun a => Ev fun i => a (Fin.castAdd q i)) = Pr p Ev := by
  unfold Pr
  rw [← (Fin.appendEquiv p q).tsum_eq]
  have hf : Summable fun u : Fin p → ℕ => ‖weight p u * if Ev u then (1 : ℝ) else 0‖ :=
    (summable_weight_ite Ev).congr fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_nonneg p u) (by split_ifs <;> norm_num))]
  have hg : Summable fun v : Fin q → ℕ => ‖weight q v‖ :=
    (hasSum_weight q).summable.congr fun v => by rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg q v)]
  calc ∑' c : (Fin p → ℕ) × (Fin q → ℕ), weight (p + q) ((Fin.appendEquiv p q) c) *
        (if Ev (fun i => (Fin.appendEquiv p q) c (Fin.castAdd q i)) then (1 : ℝ) else 0)
      = ∑' c : (Fin p → ℕ) × (Fin q → ℕ), (weight p c.1 * if Ev c.1 then (1 : ℝ) else 0) * weight q c.2 := by
        refine tsum_congr fun ⟨u, v⟩ => ?_
        have hA : (Fin.appendEquiv p q) (u, v) = Fin.append u v := rfl
        simp only [hA, Fin.append_left, weight_append]
        ring
    _ = (∑' u : Fin p → ℕ, weight p u * if Ev u then (1 : ℝ) else 0) * ∑' v : Fin q → ℕ, weight q v :=
        (tsum_mul_tsum_of_summable_norm hf hg).symm
    _ = ∑' u : Fin p → ℕ, weight p u * if Ev u then (1 : ℝ) else 0 := by
        rw [(hasSum_weight q).tsum_eq, mul_one]

/-! ## Tail bounds for partial sums and single gaps (`SESSION 547`) -/

theorem prod_fin_ite_le {M : Type*} [CommMonoid M] {n j : ℕ} (hj : j < n) (g : ℕ → M) :
    ∏ i : Fin n, (if (i : ℕ) ≤ j then g i else 1) = ∏ i ∈ range (j + 1), g i := by
  rw [Finset.prod_range (fun i => if i ≤ j then g i else 1) |>.symm, prod_ite, prod_const_one, mul_one]
  congr 1
  ext i; simp only [mem_filter, mem_range]; omega

theorem pow_Ssum_eq_prod {n j : ℕ} (hj : j < n) (u : ℝ) (a : Fin n → ℕ) :
    u ^ Ssum (ext a) j = ∏ i : Fin n, (if (i : ℕ) ≤ j then u else 1) ^ (a i + 1) := by
  have : ∀ i : Fin n, (if (i : ℕ) ≤ j then u else 1) ^ (a i + 1) = if (i : ℕ) ≤ j then u ^ (ext a i + 1) else 1 := by
    intro i; split_ifs <;> simp [ext, i.isLt]
  rw [prod_congr rfl fun i _ => this i, prod_fin_ite_le hj (fun i => u ^ (ext a i + 1)), Ssum, prod_pow_eq_pow_sum]

/-- `E[u^{S_j}] = (u/(2−u))^{j+1}`. -/
theorem hasSum_pow_Ssum {n j : ℕ} (hj : j < n) {u : ℝ} (h0 : 0 ≤ u) (h2 : u < 2) :
    HasSum (fun a : Fin n → ℕ => weight n a * u ^ Ssum (ext a) j) ((u / (2 - u)) ^ (j + 1)) := by
  have h := hasSum_weight_mul_prod n (fun i => if (i : ℕ) ≤ j then u else 1)
    (fun i => by split_ifs <;> linarith) (fun i => by split_ifs <;> linarith)
  have e : ∏ i : Fin n, (if (i : ℕ) ≤ j then u else 1) / (2 - if (i : ℕ) ≤ j then u else 1) = (u / (2 - u)) ^ (j + 1) := by
    have : ∀ i : Fin n, (if (i : ℕ) ≤ j then u else 1) / (2 - if (i : ℕ) ≤ j then u else 1) =
        if (i : ℕ) ≤ j then u / (2 - u) else 1 := by intro i; split_ifs <;> norm_num
    rw [prod_congr rfl fun i _ => this i, prod_fin_ite_le hj (fun _ => u / (2 - u)), prod_const, card_range]
  rw [e] at h
  refine h.congr_fun fun a => by rw [pow_Ssum_eq_prod hj]

/-- **Lower tail of `Ssum (ext a) j`** (Chernoff): `P(S_j ≤ L) ≤ (u/(2−u))^{j+1}/u^L` for `0 < u ≤ 1`. -/
theorem Pr_Ssum_le {n j : ℕ} (hj : j < n) (L : ℕ) {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1) :
    Pr n (fun a => Ssum (ext a) j ≤ L) ≤ (u / (2 - u)) ^ (j + 1) / u ^ L := by
  have hE := (hasSum_pow_Ssum hj h0.le (by linarith)).div_const (u ^ L)
  refine Pr_le_moment n _ (f := fun a => u ^ Ssum (ext a) j / u ^ L) (fun a => by positivity) (fun a ha => ?_)
    (hE.congr_fun fun a => by ring)
  rw [le_div_iff₀ (by positivity), one_mul]
  refine pow_le_pow_of_le_one h0.le h1 ha

/-- **Tao's event E fails rarely, lower side**: `P(M·2^{S_j} < 3^{j+1}) ≤ 1/M`. -/
theorem Pr_E1_fail {n j : ℕ} (hj : j < n) {M : ℝ} (hM : 0 < M) :
    Pr n (fun a => M * 2 ^ Ssum (ext a) j < 3 ^ (j + 1)) ≤ 1 / M := by
  have hE := ((hasSum_pow_Ssum hj (u := 1 / 2) (by norm_num) (by norm_num)).mul_left (3 ^ (j + 1))).div_const M
  have e : (3 : ℝ) ^ (j + 1) * ((1 / 2) / (2 - 1 / 2)) ^ (j + 1) / M = 1 / M := by
    rw [← mul_pow]; norm_num
  rw [e] at hE
  refine Pr_le_moment n _ (f := fun a => 3 ^ (j + 1) * (1 / 2 : ℝ) ^ Ssum (ext a) j / M)
    (fun a => by positivity) (fun a ha => ?_) (hE.congr_fun fun a => by ring)
  rw [le_div_iff₀ hM, one_mul, one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
  linarith

/-- **Large single gaps are rare**: `P(M < (3/2)^{a_i+1}) ≤ 3/M`. -/
theorem Pr_gap_large {n : ℕ} (i : Fin n) {M : ℝ} (hM : 0 < M) :
    Pr n (fun a => M < (3 / 2 : ℝ) ^ (a i + 1)) ≤ 3 / M := by
  have h := hasSum_weight_mul_prod n (fun k => if k = i then 3 / 2 else 1)
    (fun k => by split_ifs <;> norm_num) (fun k => by split_ifs <;> norm_num)
  have e1 : ∏ k : Fin n, (if k = i then (3 / 2 : ℝ) else 1) / (2 - if k = i then 3 / 2 else 1) = 3 := by
    have : ∀ k : Fin n, (if k = i then (3 / 2 : ℝ) else 1) / (2 - if k = i then 3 / 2 else 1) = if k = i then 3 else 1 := by
      intro k; split_ifs <;> norm_num
    rw [prod_congr rfl fun k _ => this k, prod_ite_eq']; simp
  have e2 : ∀ a : Fin n → ℕ, ∏ k : Fin n, (if k = i then (3 / 2 : ℝ) else 1) ^ (a k + 1) = (3 / 2) ^ (a i + 1) := by
    intro a
    have : ∀ k : Fin n, (if k = i then (3 / 2 : ℝ) else 1) ^ (a k + 1) = if k = i then (3 / 2) ^ (a i + 1) else 1 := by
      intro k; split_ifs with hk <;> simp [hk]
    rw [prod_congr rfl fun k _ => this k, prod_ite_eq']; simp
  rw [e1] at h
  have hE := h.div_const M
  refine Pr_le_moment n _ (f := fun a => (3 / 2 : ℝ) ^ (a i + 1) / M) (fun a => by positivity) (fun a ha => ?_)
    (hE.congr_fun fun a => by rw [e2]; ring)
  rw [le_div_iff₀ hM, one_mul]; linarith

/-! ## Oscillation algebra and the decomposition bound (`SESSION 548`) -/


theorem avgm_add (h : m ≤ n) (g g' : ZMod (3 ^ n) → ℝ) (Y : ZMod (3 ^ n)) :
    avgm h (g + g') Y = avgm h g Y + avgm h g' Y := by
  unfold avgm
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun Y' _ => ?_
  split_ifs <;> simp

theorem avgm_zero (h : m ≤ n) (Y : ZMod (3 ^ n)) : avgm h 0 Y = 0 := by
  unfold avgm; simp

/-- The oscillation is subadditive. -/
theorem osc_add_le (h : m ≤ n) (g g' : ZMod (3 ^ n) → ℝ) : osc h (g + g') ≤ osc h g + osc h g' := by
  unfold osc
  rw [← sum_add_distrib]
  refine sum_le_sum fun Y _ => ?_
  rw [avgm_add, Pi.add_apply]
  calc |g Y + g' Y - (avgm h g Y + avgm h g' Y)| = |(g Y - avgm h g Y) + (g' Y - avgm h g' Y)| := by ring_nf
    _ ≤ _ := abs_add_le _ _

theorem osc_sum_le {ι : Type*} (h : m ≤ n) (s : Finset ι) (g : ι → ZMod (3 ^ n) → ℝ) :
    osc h (∑ i ∈ s, g i) ≤ ∑ i ∈ s, osc h (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [osc, avgm_zero]
  | insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx]
    refine (osc_add_le h _ _).trans (by linarith)

/-- The coset average does not increase the `ℓ¹` mass. -/
theorem sum_abs_avgm_le (h : m ≤ n) (g : ZMod (3 ^ n) → ℝ) :
    ∑ Y : ZMod (3 ^ n), |avgm h g Y| ≤ ∑ Y : ZMod (3 ^ n), |g Y| := by
  have h3 : (0 : ℝ) < 3 ^ m / 3 ^ n := by positivity
  calc ∑ Y : ZMod (3 ^ n), |avgm h g Y|
      ≤ ∑ Y : ZMod (3 ^ n), (3 : ℝ) ^ m / 3 ^ n * ∑ Y' : ZMod (3 ^ n), if redm h Y' = redm h Y then |g Y'| else 0 := by
        refine sum_le_sum fun Y _ => ?_
        unfold avgm
        rw [abs_mul, abs_of_pos h3]
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Y' _ => ?_)) h3.le
        split_ifs <;> simp
    _ = (3 : ℝ) ^ m / 3 ^ n * ∑ Y' : ZMod (3 ^ n), |g Y'| * kap h := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun Y' _ => ?_
        rw [← fiber_count h (redm h Y'), mul_sum]
        refine sum_congr rfl fun Y _ => ?_
        by_cases hY : redm h Y' = redm h Y
        · rw [if_pos hY, if_pos hY.symm, mul_one]
        · rw [if_neg hY, if_neg (Ne.symm hY), mul_zero]
    _ = ∑ Y : ZMod (3 ^ n), |g Y| := by
        rw [← sum_mul, mul_comm]
        have hk := kap_mul h
        have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
        field_simp
        rw [← hk]; ring

/-- `Osc(g) ≤ 2·Σ|g|`. -/
theorem osc_le_two_sum (h : m ≤ n) (g : ZMod (3 ^ n) → ℝ) : osc h g ≤ 2 * ∑ Y : ZMod (3 ^ n), |g Y| := by
  unfold osc
  calc ∑ Y : ZMod (3 ^ n), |g Y - avgm h g Y| ≤ ∑ Y : ZMod (3 ^ n), (|g Y| + |avgm h g Y|) :=
        sum_le_sum fun Y _ => abs_sub _ _
    _ ≤ 2 * ∑ Y : ZMod (3 ^ n), |g Y| := by
        rw [sum_add_distrib]; linarith [sum_abs_avgm_le h g]

theorem glaw_nonneg (n : ℕ) (Ev : (Fin n → ℕ) → Prop) (Y : ZMod (3 ^ n)) : 0 ≤ glaw n Ev Y := by
  classical
  refine tsum_nonneg fun a => mul_nonneg (weight_nonneg n a) (by split_ifs <;> norm_num)

open Classical in
/-- The total mass of a restricted law is the probability of the event. -/
theorem sum_glaw (n : ℕ) (Ev : (Fin n → ℕ) → Prop) : ∑ Y : ZMod (3 ^ n), glaw n Ev Y = Pr n Ev := by
  unfold glaw Pr
  rw [← Summable.tsum_finsetSum fun Y _ => summable_weight_ite _]
  refine tsum_congr fun a => ?_
  rw [← mul_sum]
  congr 1
  by_cases hE : Ev a
  · rw [if_pos hE, sum_eq_single (xsN n n (ext a)) (fun Y _ hY => if_neg fun h => hY h.1.symm) (by simp)]
    simp [hE]
  · rw [if_neg hE]; simp [hE]

open Classical in
/-- Restricted laws add over disjoint events. -/
theorem glaw_or (n : ℕ) (Ev Ev' : (Fin n → ℕ) → Prop) (hd : ∀ a, Ev a → ¬Ev' a) :
    glaw n (fun a => Ev a ∨ Ev' a) = glaw n Ev + glaw n Ev' := by
  funext Y
  unfold glaw
  rw [Pi.add_apply, ← Summable.tsum_add (summable_weight_ite _) (summable_weight_ite _)]
  refine tsum_congr fun a => ?_
  rw [← mul_add]
  congr 1
  by_cases h1 : Ev a
  · have h2 := hd a h1; by_cases hY : xsN n n (ext a) = Y <;> simp [h1, h2, hY]
  · by_cases hY : xsN n n (ext a) = Y <;> simp [h1, hY]

open Classical in
/-- Restricted laws add over a finite family of pairwise disjoint events. -/
theorem glaw_exists {ι : Type*} (n : ℕ) (s : Finset ι) (Ev : ι → (Fin n → ℕ) → Prop)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a, Ev i a → ¬Ev j a) :
    glaw n (fun a => ∃ i ∈ s, Ev i a) = ∑ i ∈ s, glaw n (Ev i) := by
  induction s using Finset.induction_on with
  | empty => funext Y; simp [glaw]
  | insert x s hx ih =>
    rw [sum_insert hx, ← ih fun i hi j hj hij => hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij,
      ← glaw_or n _ _ fun a h1 ⟨j, hj, h2⟩ => hd x (mem_insert_self x s) j (mem_insert_of_mem hj)
        (fun e => hx (e ▸ hj)) a h1 h2]
    congr 1
    funext a
    refine propext ⟨fun ⟨i, hi, h⟩ => ?_, fun h => ?_⟩
    · rcases mem_insert.mp hi with rfl | hi'
      · refine Or.inl h
      · refine Or.inr ⟨i, hi', h⟩
    · rcases h with h | ⟨i, hi, h⟩
      · refine ⟨x, mem_insert_self x s, h⟩
      · refine ⟨i, mem_insert_of_mem hi, h⟩

open Classical in
/-- **The decomposition bound**: for pairwise disjoint events `Ev i` covering all but `Bad`,
`Osc(law) ≤ Σ_i Osc(g_i) + 2·P(Bad)`. -/
theorem osc_decomp {ι : Type*} (h : m ≤ n) (s : Finset ι) (Ev : ι → (Fin n → ℕ) → Prop)     (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a, Ev i a → ¬Ev j a) :
    osc h (glaw n fun _ => True) ≤ ∑ i ∈ s, osc h (glaw n (Ev i)) + 2 * Pr n (fun a => ¬∃ i ∈ s, Ev i a) := by
  have hsplit : glaw n (fun _ => True) = glaw n (fun a => ∃ i ∈ s, Ev i a) + glaw n (fun a => ¬∃ i ∈ s, Ev i a) := by
    rw [← glaw_or n _ _ fun a h1 h2 => h2 h1]
    congr 1; funext a; simp only [_root_.em]
  rw [hsplit, glaw_exists n s Ev hd]
  refine (osc_add_le h _ _).trans (add_le_add (osc_sum_le h s _) ((osc_le_two_sum h _).trans ?_))
  rw [← sum_glaw]
  refine le_of_eq (congrArg _ (sum_congr rfl fun Y _ => abs_of_nonneg (glaw_nonneg n _ Y)))

/-! ## One piece of the decomposition (`SESSION 549`) -/

theorem osc_nonneg {m n : ℕ} (h : m ≤ n) (g : ZMod (3 ^ n) → ℝ) : 0 ≤ osc h g :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- **One piece of Tao's decomposition**: an event on the first `p + 1` coordinates, pinned to `S_p = l` with `F_l < 3^n`, has
`Osc ≤ C·(q − (n−m) + 1)^{−A}·(3^n 2^{−l})^{1/2}` where `n = p + 1 + q` and `n − m ≤ q`. -/
theorem piece_osc_le (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n p q l m : ℕ) (hn : p + 1 + q = n) (hm : m ≤ n), n - m ≤ q →
    ∀ Ev : (Fin (p + 1) → ℕ) → Prop,
    (∀ u, Ev u → Ssum (ext u) p = l ∧ Fsum (p + 1) (ext u) l < 3 ^ n) →
    osc hm (glaw n fun a => Ev fun i => a ⟨i, by omega⟩) ≤
      C / ((q : ℝ) - (n - m : ℕ) + 1) ^ A * Real.sqrt (3 ^ n * (1 / 2 : ℝ) ^ l) := by
  obtain ⟨C, hC⟩ := chi_high_le A
  have hC0 : 0 ≤ C := by
    have := hC 1 0 1 le_rfl 1 (by decide) (by omega) 0
    refine le_trans (mul_nonneg (by positivity) (norm_nonneg _)) this
  refine ⟨C, hC0, fun n p q l m hn hm hq Ev hEv => ?_⟩
  subst hn
  have hpos : (0 : ℝ) < (q : ℝ) - (p + 1 + q - m : ℕ) + 1 := by
    have : ((p + 1 + q - m : ℕ) : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  set B := C / ((q : ℝ) - (p + 1 + q - m : ℕ) + 1) ^ A with hBdef
  have hB0 : 0 ≤ B := div_nonneg hC0 (pow_nonneg hpos.le A)
  have hB : ∀ ξ : ZMod (3 ^ (p + 1 + q)), ξ * 3 ^ m ≠ 0 →
      ‖chiT q (redm (Nat.le_add_left q (p + 1)) ξ * twoInv q ^ l)‖ ≤ B := by
    intro ξ hξ
    rw [hBdef, le_div_iff₀ (pow_pos hpos A), mul_comm]
    refine hC (p + 1 + q) m q (Nat.le_add_left q (p + 1)) ξ hξ hq l
  have hsq := (osc_sq_le hm _).trans (high_mass_le p q l m Ev hEv hB)
  have e : (glaw (p + 1 + q) fun a => Ev fun i => a ⟨i, by omega⟩) =
      glaw (p + 1 + q) fun a => Ev fun i => a (Fin.castAdd q i) := rfl
  rw [e]
  calc osc hm _ = Real.sqrt (osc hm (glaw (p + 1 + q) fun a => Ev fun i => a (Fin.castAdd q i)) ^ 2) :=
        (Real.sqrt_sq (osc_nonneg hm _)).symm
    _ ≤ Real.sqrt (B ^ 2 * (3 ^ (p + 1 + q) * (1 / 2 : ℝ) ^ l)) := Real.sqrt_le_sqrt hsq
    _ = B * Real.sqrt (3 ^ (p + 1 + q) * (1 / 2 : ℝ) ^ l) := by
        rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB0]

/-! ## The crossing events and their number facts (`SESSION 550`) -/

theorem Ssum_le_of_le (a : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : Ssum a i ≤ Ssum a j := by
  rcases h.lt_or_eq with h | rfl
  · have := Ssum_mono a h; omega
  · rfl

theorem gap_le_Ssum (a : ℕ → ℕ) (p : ℕ) : a p + 1 ≤ Ssum a p := by
  unfold Ssum
  refine single_le_sum (f := fun i => a i + 1) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))

/-- **`F_l < 3^N` at the crossing.** With `S_p = l`, the bounds `3^{j+1} ≤ D·2^{S_j}` (`j ≤ p`), the pre-crossing bound
`M·2^{S_p − (a_p+1)} < 3^N`, `2^{a_p+1} ≤ K²` and `(p+1)·D·K² ≤ M`, the weight sum `Fsum (p + 1) a l` is below `3^N`. -/
theorem Fsum_lt_of_crossing (a : ℕ → ℕ) (p l N : ℕ) {D K M : ℝ} (hD : 0 ≤ D) (hl : Ssum a p = l)
    (hE1 : ∀ j ≤ p, (3 : ℝ) ^ (j + 1) ≤ D * 2 ^ Ssum a j) (hprev : M * 2 ^ (l - (a p + 1)) < 3 ^ N)
    (hgap : (2 : ℝ) ^ (a p + 1) ≤ K ^ 2) (hM : (p + 1) * D * K ^ 2 ≤ M) : (Fsum (p + 1) a l : ℝ) < 3 ^ N := by
  have hterm : ∀ j ∈ range (p + 1), ((3 ^ j * 2 ^ (l - Ssum a j) : ℕ) : ℝ) ≤ D * 2 ^ l := by
    intro j hj
    have hjp : j ≤ p := by have := mem_range.mp hj; omega
    have hSj : Ssum a j ≤ l := hl ▸ Ssum_le_of_le a hjp
    have h2 : (2 : ℝ) ^ l = 2 ^ (l - Ssum a j) * 2 ^ Ssum a j := by rw [← pow_add, Nat.sub_add_cancel hSj]
    have h3 := hE1 j hjp
    push_cast
    rw [h2, pow_succ] at *
    have h2p : (0 : ℝ) ≤ 2 ^ (l - Ssum a j) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h2p, pow_pos (by norm_num : (0 : ℝ) < 3) j]
  have hsum : (Fsum (p + 1) a l : ℝ) ≤ (p + 1) * (D * 2 ^ l) := by
    unfold Fsum; push_cast
    calc ∑ j ∈ range (p + 1), (3 : ℝ) ^ j * 2 ^ (l - Ssum a j) ≤ ∑ _j ∈ range (p + 1), D * 2 ^ l :=
          sum_le_sum fun j hj => by have := hterm j hj; push_cast at this; refine this
      _ = (p + 1) * (D * 2 ^ l) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hgl : a p + 1 ≤ l := hl ▸ gap_le_Ssum a p
  have h2l : (2 : ℝ) ^ l = 2 ^ (a p + 1) * 2 ^ (l - (a p + 1)) := by rw [← pow_add, Nat.add_sub_cancel' hgl]
  have hq : (0 : ℝ) < 2 ^ (l - (a p + 1)) := by positivity
  have hp1 : (0 : ℝ) ≤ (p + 1) * D := by positivity
  calc (Fsum (p + 1) a l : ℝ) ≤ (p + 1) * D * 2 ^ l := by linarith
    _ ≤ (p + 1) * D * (K ^ 2 * 2 ^ (l - (a p + 1))) := by
        rw [h2l]; refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgap hq.le) hp1
    _ = ((p + 1) * D * K ^ 2) * 2 ^ (l - (a p + 1)) := by ring
    _ ≤ M * 2 ^ (l - (a p + 1)) := mul_le_mul_of_nonneg_right hM hq.le
    _ < 3 ^ N := hprev

/-- `2^{a+1} ≤ ((3/2)^{a+1})²`. -/
theorem two_pow_le_sq_three_halves (k : ℕ) : (2 : ℝ) ^ k ≤ ((3 / 2 : ℝ) ^ k) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]
  refine pow_le_pow_left₀ (by norm_num) (by norm_num) k


/-- Tao's crossing event at index `p` with `S_p = l`: first `p` with `M·2^{S_p} ≥ 3^N`, plus the regularity events
`3^{j+1} ≤ D·2^{S_j}` and `(3/2)^{a_i+1} ≤ K` up to `p`. -/
def Gev (N : ℕ) (M D K : ℝ) (p l : ℕ) (s : ℕ → ℕ) : Prop :=
  (∀ j < p, M * 2 ^ Ssum s j < 3 ^ N) ∧ (3 : ℝ) ^ N ≤ M * 2 ^ Ssum s p ∧ Ssum s p = l ∧
    (∀ j ≤ p, (3 : ℝ) ^ (j + 1) ≤ D * 2 ^ Ssum s j) ∧ ∀ i ≤ p, (3 / 2 : ℝ) ^ (s i + 1) ≤ K

theorem Ssum_congr {s s' : ℕ → ℕ} {j : ℕ} (h : ∀ i ≤ j, s i = s' i) : Ssum s j = Ssum s' j := by
  unfold Ssum
  refine sum_congr rfl fun i hi => by rw [h i (by have := mem_range.mp hi; omega)]

theorem Gev_congr {N : ℕ} {M D K : ℝ} {p l : ℕ} {s s' : ℕ → ℕ} (h : ∀ i ≤ p, s i = s' i) :
    Gev N M D K p l s ↔ Gev N M D K p l s' := by
  have hS : ∀ j ≤ p, Ssum s j = Ssum s' j := fun j hj => Ssum_congr fun i hi => h i (by omega)
  unfold Gev
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨fun j hj => ?_, ?_, ?_, fun j hj => ?_, fun i hi => ?_⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨fun j hj => ?_, ?_, ?_, fun j hj => ?_, fun i hi => ?_⟩⟩
  · rw [← hS j hj.le]; refine h1 j hj
  · rw [← hS p le_rfl]; refine h2
  · rw [← hS p le_rfl]; refine h3
  · rw [← hS j hj]; refine h4 j hj
  · rw [← h i hi]; refine h5 i hi
  · rw [hS j hj.le]; refine h1 j hj
  · rw [hS p le_rfl]; refine h2
  · rw [hS p le_rfl]; refine h3
  · rw [hS j hj]; refine h4 j hj
  · rw [h i hi]; refine h5 i hi

/-- The crossing events are pairwise disjoint. -/
theorem Gev_disjoint {N : ℕ} {M D K : ℝ} {p l p' l' : ℕ} {s : ℕ → ℕ} (h : Gev N M D K p l s)
    (h' : Gev N M D K p' l' s) : p = p' ∧ l = l' := by
  have hp : p = p' := by
    rcases lt_trichotomy p p' with hlt | heq | hgt
    · have := h'.1 p hlt; linarith [h.2.1]
    · refine heq
    · have := h.1 p' hgt; linarith [h'.2.1]
  subst hp
  refine ⟨rfl, h.2.2.1.symm.trans h'.2.2.1⟩

/-- On a crossing event, `F_l < 3^N` (given `M < 3^N` and `(p+1)·D·K² ≤ M`). -/
theorem Gev_Fsum_lt {N : ℕ} {M D K : ℝ} {p l : ℕ} {s : ℕ → ℕ} (hD : 0 ≤ D) (hM3 : M < 3 ^ N)
    (hM : (p + 1) * D * K ^ 2 ≤ M) (h : Gev N M D K p l s) : (Fsum (p + 1) s l : ℝ) < 3 ^ N := by
  obtain ⟨h1, -, h3, h4, h5⟩ := h
  have hK : (2 : ℝ) ^ (s p + 1) ≤ K ^ 2 :=
    (two_pow_le_sq_three_halves _).trans (pow_le_pow_left₀ (by positivity) (h5 p le_rfl) 2)
  refine Fsum_lt_of_crossing s p l N hD h3 h4 ?_ hK hM
  rcases p with _ | j
  · have : l - (s 0 + 1) = 0 := by rw [← h3]; unfold Ssum; simp
    rw [this, pow_zero, mul_one]; refine hM3
  · have : l - (s (j + 1) + 1) = Ssum s j := by rw [← h3, Ssum_succ]; omega
    rw [this]; refine h1 j (by omega)

/-- On a crossing event, `3^N·2^{−l} ≤ M`. -/
theorem Gev_mass_le {N : ℕ} {M D K : ℝ} {p l : ℕ} {s : ℕ → ℕ} (h : Gev N M D K p l s) :
    (3 : ℝ) ^ N * (1 / 2) ^ l ≤ M := by
  obtain ⟨-, h2, h3, -, -⟩ := h
  rw [h3] at h2
  rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]; refine h2

/-- On a crossing event, `2^l ≤ K²·3^N/M`, so `l < L` once `K²·3^N < M·2^L`. -/
theorem Gev_l_lt {N : ℕ} {M D K : ℝ} {p l L : ℕ} {s : ℕ → ℕ} (hM0 : 0 < M) (hM3 : M < 3 ^ N)
    (hL : K ^ 2 * 3 ^ N < M * 2 ^ L) (h : Gev N M D K p l s) : l < L := by
  obtain ⟨h1, -, h3, -, h5⟩ := h
  have hK : (2 : ℝ) ^ (s p + 1) ≤ K ^ 2 :=
    (two_pow_le_sq_three_halves _).trans (pow_le_pow_left₀ (by positivity) (h5 p le_rfl) 2)
  have hprev : M * 2 ^ (l - (s p + 1)) < 3 ^ N := by
    rcases p with _ | j
    · have : l - (s 0 + 1) = 0 := by rw [← h3]; unfold Ssum; simp
      rw [this, pow_zero, mul_one]; refine hM3
    · have : l - (s (j + 1) + 1) = Ssum s j := by rw [← h3, Ssum_succ]; omega
      rw [this]; refine h1 j (by omega)
  have hgl : s p + 1 ≤ l := h3 ▸ gap_le_Ssum s p
  have h2l : (2 : ℝ) ^ l = 2 ^ (s p + 1) * 2 ^ (l - (s p + 1)) := by rw [← pow_add, Nat.add_sub_cancel' hgl]
  by_contra hc; push Not at hc
  have h2L : (2 : ℝ) ^ L ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hc
  have hq : (0 : ℝ) < 2 ^ (l - (s p + 1)) := by positivity
  have : M * 2 ^ l < K ^ 2 * 3 ^ N := by
    rw [h2l]
    calc M * (2 ^ (s p + 1) * 2 ^ (l - (s p + 1))) = 2 ^ (s p + 1) * (M * 2 ^ (l - (s p + 1))) := by ring
      _ ≤ K ^ 2 * (M * 2 ^ (l - (s p + 1))) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ < K ^ 2 * 3 ^ N := by
          have hK0 : 0 < K ^ 2 := lt_of_lt_of_le (by positivity) hK
          refine mul_lt_mul_of_pos_left hprev hK0
  nlinarith [mul_le_mul_of_nonneg_left h2L hM0.le]

/-- **The complement of the crossing events**: if no `Gev p l` holds with `p < P`, `l < L`, then a regularity event fails before
`P`, or there is no crossing by `P − 1`. -/
theorem not_Gev_imp {N : ℕ} {M D K : ℝ} {P L : ℕ} (s : ℕ → ℕ) (hM0 : 0 < M) (hM3 : M < 3 ^ N)
    (hL : K ^ 2 * 3 ^ N < M * 2 ^ L) (hP : 0 < P)
    (h : ¬∃ x ∈ range P ×ˢ range L, Gev N M D K x.1 x.2 s) :
    (∃ j < P, D * 2 ^ Ssum s j < (3 : ℝ) ^ (j + 1)) ∨ (∃ i < P, K < (3 / 2 : ℝ) ^ (s i + 1)) ∨
      M * 2 ^ Ssum s (P - 1) < (3 : ℝ) ^ N := by
  by_contra hc
  push Not at hc
  obtain ⟨hE1, hE3, hcross⟩ := hc
  have hex : ∃ p, (3 : ℝ) ^ N ≤ M * 2 ^ Ssum s p := ⟨P - 1, hcross⟩
  classical
  set p := Nat.find hex with hpdef
  have hpP : p < P := by have := Nat.find_min' hex hcross; omega
  have hG : Gev N M D K p (Ssum s p) s :=
    ⟨fun j hj => by have := Nat.find_min hex hj; push Not at this; refine this, Nat.find_spec hex, rfl,
      fun j hj => hE1 j (by omega), fun i hi => hE3 i (by omega)⟩
  refine h ⟨(p, Ssum s p), mem_product.mpr ⟨mem_range.mpr hpP, mem_range.mpr (Gev_l_lt hM0 hM3 hL hG)⟩, hG⟩

/-! ## Assembly: the structural bound and the bad event (`SESSION 551`) -/

/-- **Prop 1.14, structural form.** With `M < 3^n`, `(P+1)·D·K² ≤ M`, `K²·3^n < M·2^L`, `0 < P ≤ m ≤ n`:
`Osc_{m,n}(law of X_n) ≤ P·L·C·√M/(m − P + 1)^A + 2·P(bad)`, where `bad` is the complement of the crossing events. -/
theorem osc_law_le (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m P L : ℕ) (hm : m ≤ n) {M D K : ℝ}, 0 < M → 0 ≤ D →
    M < 3 ^ n → (P + 1) * D * K ^ 2 ≤ M → 0 < P → P ≤ m →
    osc hm (glaw n fun _ => True) ≤ P * L * (C / ((m : ℝ) - P + 1) ^ A * Real.sqrt M) +
      2 * Pr n (fun a => ¬∃ x ∈ range P ×ˢ range L, Gev n M D K x.1 x.2 (ext a)) := by
  obtain ⟨C, hC0, hC⟩ := piece_osc_le A
  refine ⟨C, hC0, fun n m P L hm M D K hM0 hD hM3 hMK hP hPm => ?_⟩
  have hdisj : ∀ x ∈ range P ×ˢ range L, ∀ y ∈ range P ×ˢ range L, x ≠ y →
      ∀ a : Fin n → ℕ, Gev n M D K x.1 x.2 (ext a) → ¬Gev n M D K y.1 y.2 (ext a) := by
    intro x _ y _ hxy a hx hy
    obtain ⟨h1, h2⟩ := Gev_disjoint hx hy
    refine hxy (Prod.ext h1 h2)
  have hden : ∀ p < P, (0 : ℝ) < (m : ℝ) - P + 1 ∧ (m : ℝ) - P + 1 ≤ ((n - p - 1 : ℕ) : ℝ) - (n - m : ℕ) + 1 := by
    intro p hp
    have e1 : ((n - p - 1 : ℕ) : ℝ) = n - p - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have e2 : ((n - m : ℕ) : ℝ) = n - m := by rw [Nat.cast_sub hm]
    have : (P : ℝ) ≤ m := by exact_mod_cast hPm
    have : (p : ℝ) + 1 ≤ P := by exact_mod_cast hp
    rw [e1, e2]; constructor <;> linarith
  have hpiece : ∀ x ∈ range P ×ˢ range L,
      osc hm (glaw n fun a => Gev n M D K x.1 x.2 (ext a)) ≤ C / ((m : ℝ) - P + 1) ^ A * Real.sqrt M := by
    intro x hx
    obtain ⟨p, l⟩ := x
    have hp : p < P := mem_range.mp (mem_product.mp hx).1
    obtain ⟨hd0, hd1⟩ := hden p hp
    have hrhs : 0 ≤ C / ((m : ℝ) - P + 1) ^ A * Real.sqrt M :=
      mul_nonneg (div_nonneg hC0 (pow_nonneg hd0.le A)) (Real.sqrt_nonneg _)
    by_cases hex : ∃ a : Fin n → ℕ, Gev n M D K p l (ext a)
    swap
    · push Not at hex
      have h0 : (glaw n fun a => Gev n M D K p l (ext a)) = 0 := by
        funext Y; unfold glaw
        refine (tsum_congr fun a => by rw [if_neg fun h => hex a h.2, mul_zero]).trans tsum_zero
      rw [h0]
      refine le_trans (le_of_eq ?_) hrhs
      unfold osc; simp [avgm_zero]
    obtain ⟨a0, ha0⟩ := hex
    have hpn : p + 1 + (n - p - 1) = n := by omega
    have e : (glaw n fun a => Gev n M D K p l (ext a)) =
        glaw n fun a => (fun u : Fin (p + 1) → ℕ => Gev n M D K p l (ext u)) fun i => a ⟨i, by omega⟩ := by
      congr 1; funext a
      refine propext (Gev_congr fun i hi => ?_)
      simp only [ext, dif_pos (show i < n by omega), dif_pos (show i < p + 1 by omega)]
    rw [e]
    have hPp : (p : ℝ) + 1 ≤ P + 1 := by
      have : (p : ℝ) ≤ P := by exact_mod_cast hp.le
      linarith
    have hMp : ((p : ℝ) + 1) * D * K ^ 2 ≤ M :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPp hD) (sq_nonneg K)) hMK
    have hEv : ∀ u : Fin (p + 1) → ℕ, Gev n M D K p l (ext u) →
        Ssum (ext u) p = l ∧ Fsum (p + 1) (ext u) l < 3 ^ n := by
      intro u hu
      have h := Gev_Fsum_lt hD hM3 hMp hu
      refine ⟨hu.2.2.1, by exact_mod_cast h⟩
    refine (hC n p (n - p - 1) l m hpn hm (by omega) _ hEv).trans ?_
    have hmass : Real.sqrt (3 ^ n * (1 / 2 : ℝ) ^ l) ≤ Real.sqrt M := Real.sqrt_le_sqrt (Gev_mass_le ha0)
    have hq0 : 0 < ((n - p - 1 : ℕ) : ℝ) - (n - m : ℕ) + 1 := lt_of_lt_of_le hd0 hd1
    calc C / (((n - p - 1 : ℕ) : ℝ) - (n - m : ℕ) + 1) ^ A * Real.sqrt (3 ^ n * (1 / 2 : ℝ) ^ l)
        ≤ C / ((m : ℝ) - P + 1) ^ A * Real.sqrt (3 ^ n * (1 / 2 : ℝ) ^ l) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC0 (pow_pos hd0 A)
            (pow_le_pow_left₀ hd0.le hd1 A)) (Real.sqrt_nonneg _)
      _ ≤ C / ((m : ℝ) - P + 1) ^ A * Real.sqrt M :=
          mul_le_mul_of_nonneg_left hmass (div_nonneg hC0 (pow_nonneg hd0.le A))
  refine (osc_decomp hm (range P ×ˢ range L) (fun x a => Gev n M D K x.1 x.2 (ext a)) hdisj).trans ?_
  refine add_le_add ((sum_le_sum hpiece).trans (le_of_eq ?_)) le_rfl
  rw [sum_const, card_product, card_range, card_range, nsmul_eq_mul]; push_cast; ring

/-- **The bad event is rare.** With `P ≤ n` and `3^n ≤ M·2^{L₀+1}`, the complement of the crossing events has probability at most
`P/D + 3P/K + (u/(2−u))^P/u^{L₀}` for `0 < u ≤ 1`. -/
theorem Pr_bad_le (n P L L0 : ℕ) {M D K u : ℝ} (hPn : P ≤ n) (hP : 0 < P) (hM0 : 0 < M) (hM3 : M < 3 ^ n)
    (hL : K ^ 2 * 3 ^ n < M * 2 ^ L) (hD : 0 < D) (hK : 0 < K) (hL0 : (3 : ℝ) ^ n ≤ M * 2 ^ (L0 + 1))
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Pr n (fun a => ¬∃ x ∈ range P ×ˢ range L, Gev n M D K x.1 x.2 (ext a)) ≤
      P * (1 / D) + P * (3 / K) + (u / (2 - u)) ^ P / u ^ L0 := by
  have hsub := Pr_mono n (Ev' := fun a => ((∃ j ∈ range P, D * 2 ^ Ssum (ext a) j < (3 : ℝ) ^ (j + 1)) ∨
      (∃ i ∈ range P, K < (3 / 2 : ℝ) ^ (ext a i + 1))) ∨ Ssum (ext a) (P - 1) ≤ L0) fun a ha => by
    rcases not_Gev_imp (ext a) hM0 hM3 hL hP ha with ⟨j, hj, h⟩ | ⟨i, hi, h⟩ | h
    · refine Or.inl (Or.inl ⟨j, mem_range.mpr hj, h⟩)
    · refine Or.inl (Or.inr ⟨i, mem_range.mpr hi, h⟩)
    · refine Or.inr ?_
      by_contra hc; push Not at hc
      have : (2 : ℝ) ^ (L0 + 1) ≤ 2 ^ Ssum (ext a) (P - 1) := pow_le_pow_right₀ (by norm_num) hc
      nlinarith [mul_le_mul_of_nonneg_left this hM0.le]
  refine hsub.trans ((Pr_or_le n _ _).trans (add_le_add ((Pr_or_le n _ _).trans (add_le_add ?_ ?_)) ?_))
  · refine (Pr_exists_le n _ _).trans ?_
    calc ∑ j ∈ range P, Pr n (fun a => D * 2 ^ Ssum (ext a) j < (3 : ℝ) ^ (j + 1))
        ≤ ∑ _j ∈ range P, 1 / D := sum_le_sum fun j hj => Pr_E1_fail (by have := mem_range.mp hj; omega) hD
      _ = P * (1 / D) := by rw [sum_const, card_range, nsmul_eq_mul]
  · refine (Pr_exists_le n _ _).trans ?_
    calc ∑ i ∈ range P, Pr n (fun a => K < (3 / 2 : ℝ) ^ (ext a i + 1))
        ≤ ∑ _i ∈ range P, 3 / K := sum_le_sum fun i hi => by
          have hin : i < n := by have := mem_range.mp hi; omega
          refine le_trans (le_of_eq ?_) (Pr_gap_large ⟨i, hin⟩ hK)
          congr 1; funext a; simp only [ext, dif_pos hin]
      _ = P * (3 / K) := by rw [sum_const, card_range, nsmul_eq_mul]
  · have h := Pr_Ssum_le (n := n) (j := P - 1) (by omega) L0 hu0 hu1
    rw [Nat.sub_add_cancel hP] at h
    refine h

/-! ## Prop 1.14 near the top: parameters and asymptotics (`SESSION 552`) -/

/-- The Chernoff parameter `u = √2/2`. -/
noncomputable def uc : ℝ := Real.sqrt 2 / 2

theorem uc_pos : 0 < uc := by unfold uc; positivity

theorem uc_sq : uc ^ 2 = 1 / 2 := by
  unfold uc; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem uc_le_one : uc ≤ 1 := by
  nlinarith [uc_sq, uc_pos]

theorem two_sub_uc_sq : (5 / 3 : ℝ) ≤ (2 - uc) ^ 2 := by
  have h1 : uc ≤ 709 / 1000 := by nlinarith [uc_sq, uc_pos]
  nlinarith

/-- **The no-crossing term, squared**: with `2^{L₀} ≤ 3^n`, `((u/(2−u))^P/u^{L₀})² ≤ (3/10)^P·3^n` at `u = √2/2`. -/
theorem chern_sq_le (n P L0 : ℕ) (hL0 : (2 : ℝ) ^ L0 ≤ 3 ^ n) :
    ((uc / (2 - uc)) ^ P / uc ^ L0) ^ 2 ≤ (3 / 10 : ℝ) ^ P * 3 ^ n := by
  have hu := uc_pos
  have h2u : 0 < 2 - uc := by linarith [uc_le_one]
  have e : ((uc / (2 - uc)) ^ P / uc ^ L0) ^ 2 = ((1 / 2) / (2 - uc) ^ 2) ^ P * 2 ^ L0 := by
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm P 2, mul_comm L0 2, pow_mul, pow_mul, div_pow, uc_sq]
    field_simp
    rw [← mul_pow]; norm_num
  rw [e]
  have hb : (1 / 2) / (2 - uc) ^ 2 ≤ (3 / 10 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [two_sub_uc_sq]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) hb P) hL0 (by positivity) (by positivity)

/-- `c = (3/10)^{49}·3^{50} < 1`. -/
theorem chern_base_lt : (3 / 10 : ℝ) ^ 49 * 3 ^ 50 < 1 := by norm_num

/-- With `100P ≥ 98n`, the no-crossing term satisfies `T^{100} ≤ c^n`, `c = (3/10)^{49}·3^{50}`. -/
theorem chern_pow_le (n P L0 : ℕ) (hL0 : (2 : ℝ) ^ L0 ≤ 3 ^ n) (hP : 98 * n ≤ 100 * P) :
    ((uc / (2 - uc)) ^ P / uc ^ L0) ^ 100 ≤ ((3 / 10 : ℝ) ^ 49 * 3 ^ 50) ^ n := by
  have h := chern_sq_le n P L0 hL0
  calc ((uc / (2 - uc)) ^ P / uc ^ L0) ^ 100 = (((uc / (2 - uc)) ^ P / uc ^ L0) ^ 2) ^ 50 := by rw [← pow_mul]
    _ ≤ ((3 / 10 : ℝ) ^ P * 3 ^ n) ^ 50 := pow_le_pow_left₀ (sq_nonneg _) h 50
    _ = (3 / 10 : ℝ) ^ (50 * P) * 3 ^ (50 * n) := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm P, mul_comm n]
    _ ≤ (3 / 10 : ℝ) ^ (49 * n) * 3 ^ (50 * n) := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
    _ = ((3 / 10 : ℝ) ^ 49 * 3 ^ 50) ^ n := by rw [mul_pow, ← pow_mul, ← pow_mul]

/-- Polynomial times a decaying exponential is bounded. -/
theorem poly_mul_geom_bdd (k : ℕ) {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) : ∃ C : ℝ, ∀ n : ℕ, (n : ℝ) ^ k * c ^ n ≤ C := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by rw [abs_of_nonneg h0]; refine h1)
  obtain ⟨C, hC⟩ := ht.bddAbove_range
  refine ⟨C, fun n => hC ⟨n, rfl⟩⟩

theorem osc_law_le_two {m n : ℕ} (hm : m ≤ n) : osc hm (glaw n fun _ => True) ≤ 2 := by
  refine (osc_le_two_sum hm _).trans ?_
  have : ∑ Y : ZMod (3 ^ n), |glaw n (fun _ => True) Y| = Pr n fun _ => True := by
    rw [← sum_glaw]; refine sum_congr rfl fun Y _ => abs_of_nonneg (glaw_nonneg n _ Y)
  rw [this]; linarith [Pr_le_one n fun _ => True]

theorem le_max_one_of_pow_le {x Y : ℝ} (h : x ^ 100 ≤ Y) : x ≤ max 1 Y := by
  by_cases h1 : x ≤ 1
  · refine h1.trans (le_max_left _ _)
  · push Not at h1
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ h
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 100 := pow_le_pow_right₀ h1.le (by norm_num)

set_option maxHeartbeats 1000000 in
/-- **Tao's Proposition 1.14 near the top** (his (1.28) for `0.99n ≤ m ≤ n`): `Osc_{m,n}(Syrac(ℤ/3^n)) ≪_A n^{−A}`. -/
theorem prop114_high (A : ℕ) : ∃ C : ℝ, ∀ (n m : ℕ) (hm : m ≤ n), 99 * n ≤ 100 * m →
    (n : ℝ) ^ A * osc hm (glaw n fun _ => True) ≤ C := by
  obtain ⟨B, hB⟩ : ∃ B, B = A + 2 := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = 2 * B + 2 + A := ⟨_, rfl⟩
  obtain ⟨C1, hC10, hC1⟩ := osc_law_le A'
  obtain ⟨C2, hC2⟩ := poly_mul_geom_bdd (100 * A) (c := (3 / 10 : ℝ) ^ 49 * 3 ^ 50) (by positivity) chern_base_lt
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (4 * B) * (1 / 3 : ℝ) ^ n < 1 / 2 :=
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one (4 * B) (by norm_num : |(1 / 3 : ℝ)| < 1)).eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨n1, hn1⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨n0, hn0⟩ : ∃ n0, n0 = max n1 1 := ⟨_, rfl⟩
  refine ⟨max (2 * (n0 : ℝ) ^ A) (6 * C1 * 100 ^ A' + 2 + 6 + 2 * max 1 C2), fun n m hm h99 => ?_⟩
  by_cases hsmall : n < n0
  · refine le_trans ?_ (le_max_left _ _)
    have hn : (n : ℝ) ^ A ≤ (n0 : ℝ) ^ A := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hsmall.le) A
    have := osc_law_le_two hm
    have h0 := osc_nonneg hm (glaw n fun _ => True)
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) A]
  push Not at hsmall
  refine le_trans ?_ (le_max_right _ _)
  have hn1' : n1 ≤ n := by rw [hn0] at hsmall; omega
  have hnpos : 1 ≤ n := by rw [hn0] at hsmall; omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  have hn0R : (0 : ℝ) < n := by linarith
  -- parameters
  obtain ⟨P, hPdef⟩ : ∃ P, P = m - n / 100 := ⟨_, rfl⟩
  have hP100 : 98 * n ≤ 100 * P := by omega
  have hPm : P ≤ m := by omega
  have hPn : P ≤ n := by omega
  have hP0 : 0 < P := by omega
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * n + 1 := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ : ∃ L0, L0 = Nat.log 2 (3 ^ n) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (n : ℝ) ^ B := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (P + 1) * D * D ^ 2 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := hD ▸ one_le_pow₀ hnR
  have hPR : (P : ℝ) ≤ n := by exact_mod_cast hPn
  have hP1R : (1 : ℝ) ≤ P := by exact_mod_cast hP0
  have hM0 : 0 < M := by rw [hM]; positivity
  have hMD : D ^ 2 ≤ M := by
    have h1 : 1 ≤ ((P : ℝ) + 1) * D := by nlinarith
    rw [hM]; nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg D)]
  have hM1 : 1 ≤ M := le_trans (one_le_pow₀ hD1) hMD
  have hMle : M ≤ 2 * (n : ℝ) ^ (4 * B) := by
    have e : (n : ℝ) ^ (4 * B) = n * (n ^ B * (n ^ B) ^ 2) * n ^ (B - 1) := by
      rw [show 4 * B = 1 + B + B * 2 + (B - 1) by omega, pow_add, pow_add, pow_add, pow_one, pow_mul]; ring
    have hB1 : (1 : ℝ) ≤ (n : ℝ) ^ (B - 1) := one_le_pow₀ hnR
    rw [hM, hD, e]
    have hDp : (0 : ℝ) ≤ (n : ℝ) ^ B * ((n : ℝ) ^ B) ^ 2 := by positivity
    have hP2 : (P : ℝ) + 1 ≤ 2 * n := by linarith
    calc ((P : ℝ) + 1) * (n : ℝ) ^ B * ((n : ℝ) ^ B) ^ 2 = ((P : ℝ) + 1) * ((n : ℝ) ^ B * ((n : ℝ) ^ B) ^ 2) := by ring
      _ ≤ (2 * n) * ((n : ℝ) ^ B * ((n : ℝ) ^ B) ^ 2) := mul_le_mul_of_nonneg_right hP2 hDp
      _ = 2 * (n * ((n : ℝ) ^ B * ((n : ℝ) ^ B) ^ 2)) * 1 := by ring
      _ ≤ 2 * (n * ((n : ℝ) ^ B * ((n : ℝ) ^ B) ^ 2)) * (n : ℝ) ^ (B - 1) :=
          mul_le_mul_of_nonneg_left hB1 (by positivity)
      _ = _ := by ring
  have hM3 : M < 3 ^ n := by
    have h := hn1 n hn1'
    have h3 : (0 : ℝ) < 3 ^ n := by positivity
    have e : (1 / 3 : ℝ) ^ n * 3 ^ n = 1 := by rw [← mul_pow]; norm_num
    nlinarith [mul_lt_mul_of_pos_right h h3]
  have h3L : (3 : ℝ) ^ n < 2 ^ L := by
    have : (3 : ℝ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have e : (2 : ℝ) ^ L = 2 * 4 ^ n := by rw [hL, pow_succ, pow_mul]; norm_num; ring
    rw [e]; have : (0 : ℝ) < 4 ^ n := by positivity
    linarith
  have hLc : D ^ 2 * 3 ^ n < M * 2 ^ L := by
    calc D ^ 2 * 3 ^ n < D ^ 2 * 2 ^ L := mul_lt_mul_of_pos_left h3L (by positivity)
      _ ≤ M * 2 ^ L := mul_le_mul_of_nonneg_right hMD (by positivity)
  have hL0a : (2 : ℝ) ^ L0 ≤ 3 ^ n := by
    rw [hL0]; exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero n (by norm_num : (3 : ℕ) ≠ 0))
  have hL0b : (3 : ℝ) ^ n ≤ M * 2 ^ (L0 + 1) := by
    have : (3 : ℝ) ^ n < 2 ^ (L0 + 1) := by rw [hL0]; exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : (0 : ℝ) < 2 ^ (L0 + 1) := by positivity
    calc (3 : ℝ) ^ n ≤ 1 * 2 ^ (L0 + 1) := by linarith
      _ ≤ M * 2 ^ (L0 + 1) := mul_le_mul_of_nonneg_right hM1 h2.le
  -- the two bounds
  have hosc := hC1 n m P L hm (M := M) (D := D) (K := D) hM0 (by linarith) hM3 (le_of_eq hM.symm) hP0 hPm
  have hbad := Pr_bad_le n P L L0 (D := D) (K := D) hPn hP0 hM0 hM3 hLc (by linarith) (by linarith) hL0b uc_pos uc_le_one
  obtain ⟨T, hT⟩ : ∃ T, T = (uc / (2 - uc)) ^ P / uc ^ L0 := ⟨_, rfl⟩
  rw [← hT] at hbad
  have hT0 : 0 ≤ T := by
    have : 0 < 2 - uc := by linarith [uc_le_one]
    have := uc_pos; rw [hT]; positivity
  -- term (i)
  have hgap : (n : ℝ) / 100 ≤ (m : ℝ) - P + 1 := by
    have e : (m : ℝ) - P = ((n / 100 : ℕ) : ℝ) := by
      rw [hPdef, Nat.cast_sub (by omega)]; ring
    have : (n : ℝ) < 100 * (((n / 100 : ℕ) : ℝ) + 1) := by exact_mod_cast (by omega : n < 100 * (n / 100 + 1))
    rw [e]; linarith
  have hgap0 : (0 : ℝ) < (n : ℝ) / 100 := by positivity
  have hsqrtM : Real.sqrt M ≤ 2 * (n : ℝ) ^ (2 * B) := by
    have hMsq : M ≤ (2 * (n : ℝ) ^ (2 * B)) ^ 2 := by
      have : (2 * (n : ℝ) ^ (2 * B)) ^ 2 = 4 * (n : ℝ) ^ (4 * B) := by rw [mul_pow, ← pow_mul]; ring_nf
      rw [this]; nlinarith [pow_pos hn0R (4 * B)]
    calc Real.sqrt M ≤ Real.sqrt ((2 * (n : ℝ) ^ (2 * B)) ^ 2) := Real.sqrt_le_sqrt hMsq
      _ = 2 * (n : ℝ) ^ (2 * B) := Real.sqrt_sq (by positivity)
  have hterm1 : (n : ℝ) ^ A * (P * L * (C1 / ((m : ℝ) - P + 1) ^ A' * Real.sqrt M)) ≤ 6 * C1 * 100 ^ A' := by
    have hLR : (L : ℝ) ≤ 3 * n := by rw [hL]; push_cast; linarith
    have hden : C1 / ((m : ℝ) - P + 1) ^ A' ≤ C1 * 100 ^ A' / (n : ℝ) ^ A' := by
      rw [div_le_div_iff₀ (pow_pos (lt_of_lt_of_le hgap0 hgap) _) (pow_pos hn0R _)]
      have := pow_le_pow_left₀ hgap0.le hgap A'
      rw [div_pow] at this
      have h100 : (0 : ℝ) < 100 ^ A' := by positivity
      rw [div_le_iff₀ h100] at this
      nlinarith [mul_le_mul_of_nonneg_left this hC10]
    have hnA' : (n : ℝ) ^ A' = n ^ A * (n * n * (n : ℝ) ^ (2 * B)) := by
      rw [hA', show 2 * B + 2 + A = A + (1 + 1 + 2 * B) by ring, pow_add, pow_add, pow_add, pow_one]
    have hpos : 0 ≤ C1 / ((m : ℝ) - P + 1) ^ A' * Real.sqrt M :=
      mul_nonneg (div_nonneg hC10 (pow_nonneg (by linarith) _)) (Real.sqrt_nonneg _)
    calc (n : ℝ) ^ A * (P * L * (C1 / ((m : ℝ) - P + 1) ^ A' * Real.sqrt M))
        ≤ (n : ℝ) ^ A * (n * (3 * n) * (C1 * 100 ^ A' / (n : ℝ) ^ A' * (2 * (n : ℝ) ^ (2 * B)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hPR hLR (by positivity) (by positivity))
            (mul_le_mul hden hsqrtM (Real.sqrt_nonneg _) (by positivity)) hpos (by positivity)) (by positivity)
      _ = 6 * C1 * 100 ^ A' := by
          rw [hnA']
          have hne : (n : ℝ) ^ A * (n * n * (n : ℝ) ^ (2 * B)) ≠ 0 := by positivity
          field_simp
          ring
  -- bad terms
  have hterm2 : (n : ℝ) ^ A * (2 * (P * (1 / D) + P * (3 / D) + T)) ≤ 2 + 6 + 2 * max 1 C2 := by
    have hDn : (n : ℝ) ^ A * P / D ≤ 1 := by
      rw [div_le_one (by linarith), hD, hB, pow_add, pow_two]
      have : (P : ℝ) ≤ n * n := by nlinarith
      have hA0 : (0 : ℝ) ≤ (n : ℝ) ^ A := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this hA0]
    have hTn : (n : ℝ) ^ A * T ≤ max 1 C2 := by
      refine le_max_one_of_pow_le ?_
      rw [mul_pow, ← pow_mul]
      calc (n : ℝ) ^ (A * 100) * T ^ 100 ≤ (n : ℝ) ^ (100 * A) * ((3 / 10 : ℝ) ^ 49 * 3 ^ 50) ^ n := by
            rw [mul_comm A, hT]; refine mul_le_mul_of_nonneg_left (chern_pow_le n P L0 hL0a hP100) (by positivity)
        _ ≤ C2 := hC2 n
    have e : (n : ℝ) ^ A * (2 * (P * (1 / D) + P * (3 / D) + T)) =
        2 * ((n : ℝ) ^ A * P / D) + 6 * ((n : ℝ) ^ A * P / D) + 2 * ((n : ℝ) ^ A * T) := by ring
    rw [e]; linarith
  have hfin : (n : ℝ) ^ A * osc hm (glaw n fun _ => True) ≤
      (n : ℝ) ^ A * (P * L * (C1 / ((m : ℝ) - P + 1) ^ A' * Real.sqrt M)) +
        (n : ℝ) ^ A * (2 * (P * (1 / D) + P * (3 / D) + T)) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left (hosc.trans (add_le_add le_rfl ?_)) (by positivity)
    linarith
  linarith

/-! ## Pushforwards, the chain inequality, and consistency of the laws (`SESSION 553`) -/

/-- Pushforward of a function on `ℤ/3^n` to `ℤ/3^m` (fiber sums). -/
noncomputable def push {m n : ℕ} (h : m ≤ n) (g : ZMod (3 ^ n) → ℝ) (c : ZMod (3 ^ m)) : ℝ :=
  ∑ Y : ZMod (3 ^ n), if redm h Y = c then g Y else 0

theorem avgm_eq_push {m n : ℕ} (h : m ≤ n) (g : ZMod (3 ^ n) → ℝ) (Y : ZMod (3 ^ n)) :
    avgm h g Y = (3 : ℝ) ^ m / 3 ^ n * push h g (redm h Y) := rfl

theorem sum_comp_redm {m n : ℕ} (h : m ≤ n) (F : ZMod (3 ^ m) → ℝ) :
    ∑ Y : ZMod (3 ^ n), F (redm h Y) = kap h * ∑ c : ZMod (3 ^ m), F c := by
  rw [mul_sum]
  calc ∑ Y : ZMod (3 ^ n), F (redm h Y) = ∑ Y : ZMod (3 ^ n), ∑ c : ZMod (3 ^ m), if redm h Y = c then F c else 0 := by
        refine sum_congr rfl fun Y _ => ?_
        rw [sum_ite_eq]; simp
    _ = ∑ c : ZMod (3 ^ m), ∑ Y : ZMod (3 ^ n), if redm h Y = c then F c else 0 := sum_comm
    _ = ∑ c : ZMod (3 ^ m), kap h * F c := by
        refine sum_congr rfl fun c _ => ?_
        rw [← fiber_count h c, sum_mul]
        refine sum_congr rfl fun Y _ => by split_ifs <;> simp

theorem redm_trans {k m n : ℕ} (h1 : k ≤ m) (h2 : m ≤ n) (Y : ZMod (3 ^ n)) :
    redm (h1.trans h2) Y = redm h1 (redm h2 Y) := by
  have : redm (h1.trans h2) = (redm h1).comp (redm h2) := Subsingleton.elim _ _
  rw [this, RingHom.comp_apply]

theorem push_push {k m n : ℕ} (h1 : k ≤ m) (h2 : m ≤ n) (g : ZMod (3 ^ n) → ℝ) :
    push h1 (push h2 g) = push (h1.trans h2) g := by
  funext c
  unfold push
  simp_rw [ite_sum_zero (redm h1 _ = c)] at *
  rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  rw [redm_trans h1 h2, sum_eq_single (redm h2 Y)]
  · simp
  · intro b _ hb; rw [if_neg (Ne.symm hb)]; simp
  · simp

/-- **The chain inequality for oscillations**: `Osc_{m,n}(g) ≤ Osc_{n',n}(g) + Osc_{m,n'}(push g)` for `m ≤ n' ≤ n`. -/
theorem osc_chain {m n' n : ℕ} (h1 : m ≤ n') (h2 : n' ≤ n) (g : ZMod (3 ^ n) → ℝ) :
    osc (h1.trans h2) g ≤ osc h2 g + osc h1 (push h2 g) := by
  have key : ∀ Y : ZMod (3 ^ n), avgm (h1.trans h2) g Y =
      (3 : ℝ) ^ n' / 3 ^ n * avgm h1 (push h2 g) (redm h2 Y) := by
    intro Y
    rw [avgm_eq_push, avgm_eq_push, push_push, ← redm_trans]
    have : (3 : ℝ) ^ n' ≠ 0 := by positivity
    field_simp
  have hF : ∑ Y : ZMod (3 ^ n), (3 : ℝ) ^ n' / 3 ^ n * |push h2 g (redm h2 Y) - avgm h1 (push h2 g) (redm h2 Y)| =
      osc h1 (push h2 g) := by
    rw [← mul_sum, sum_comp_redm h2 (fun c => |push h2 g c - avgm h1 (push h2 g) c|), ← mul_assoc]
    have hk := kap_mul h2
    have : (3 : ℝ) ^ n' / 3 ^ n * kap h2 = 1 := by
      rw [div_mul_eq_mul_div, hk, div_self (by positivity)]
    rw [this, one_mul]; rfl
  rw [← hF]
  unfold osc
  rw [← sum_add_distrib]
  refine sum_le_sum fun Y _ => ?_
  rw [key]
  have e : avgm h2 g Y = (3 : ℝ) ^ n' / 3 ^ n * push h2 g (redm h2 Y) := avgm_eq_push h2 g Y
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ n' / 3 ^ n := by positivity
  calc |g Y - (3 : ℝ) ^ n' / 3 ^ n * avgm h1 (push h2 g) (redm h2 Y)|
      = |(g Y - avgm h2 g Y) + (3 : ℝ) ^ n' / 3 ^ n * (push h2 g (redm h2 Y) - avgm h1 (push h2 g) (redm h2 Y))| := by
        rw [e]; ring_nf
    _ ≤ |g Y - avgm h2 g Y| + |(3 : ℝ) ^ n' / 3 ^ n * (push h2 g (redm h2 Y) - avgm h1 (push h2 g) (redm h2 Y))| :=
        abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_of_nonneg h3]

/-- **Consistency of the laws** (Tao's (1.23)): pushing the law of `xsN n n` down to `ℤ/3^{n'}` gives the law of `xsN n' n'`. -/
theorem push_glaw {n' n : ℕ} (h : n' ≤ n) : push h (glaw n fun _ => True) = glaw n' fun _ => True := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, n = n' + j := ⟨n - n', by omega⟩
  funext c
  unfold push glaw
  simp only [and_true]
  have hin : ∀ Y : ZMod (3 ^ (n' + j)), (if redm h Y = c then ∑' a : Fin (n' + j) → ℕ,
      weight (n' + j) a * (if xsN (n' + j) (n' + j) (ext a) = Y then (1 : ℝ) else 0) else 0) =
      ∑' a : Fin (n' + j) → ℕ, if redm h Y = c then
        weight (n' + j) a * (if xsN (n' + j) (n' + j) (ext a) = Y then (1 : ℝ) else 0) else 0 := by
    intro Y; split_ifs <;> simp
  rw [sum_congr rfl fun Y _ => hin Y]
  rw [← Summable.tsum_finsetSum fun Y _ => ?_]
  swap
  · refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) (hasSum_weight (n' + j)).summable
    · have := weight_nonneg (n' + j) a; split_ifs <;> simp [this]
    · have := weight_nonneg (n' + j) a; split_ifs <;> simp [this]
  have hred : ∀ a : Fin (n' + j) → ℕ, redm h (xsN (n' + j) (n' + j) (ext a)) =
      xsN n' n' (ext fun i : Fin n' => a (Fin.castAdd j i)) := by
    intro a
    rw [redm_xsN h, xsN_mod]
    refine xsN_congr n' n' fun i hi => ?_
    simp [ext, hi, show i < n' + j by omega]
  have hl : ∀ a : Fin (n' + j) → ℕ, (∑ Y : ZMod (3 ^ (n' + j)), if redm h Y = c then
      weight (n' + j) a * (if xsN (n' + j) (n' + j) (ext a) = Y then 1 else 0) else 0) =
      weight (n' + j) a * if xsN n' n' (ext fun i : Fin n' => a (Fin.castAdd j i)) = c then 1 else 0 := by
    intro a
    rw [sum_eq_single (xsN (n' + j) (n' + j) (ext a))]
    · rw [hred]; split_ifs <;> simp_all
    · intro Y _ hY; split_ifs with h1 h2 <;> simp_all
    · simp
  rw [tsum_congr hl]
  have := Pr_castAdd n' j (fun u => xsN n' n' (ext u) = c)
  unfold Pr at this
  convert this using 1 <;> refine tsum_congr fun u => ?_ <;> congr 1 <;> split_ifs <;> simp_all

/-! ## Telescoping: Tao's Proposition 1.14 (`SESSION 554`) -/

/-- The telescoping induction: from the bound near the top (`99n ≤ 100m`) to `Osc_{m,n} ≤ K/m^A − K'/n^A` for all `1 ≤ m ≤ n`. -/
theorem osc_telescope {A : ℕ} (hA : 1 ≤ A) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (n m : ℕ) (hm : m ≤ n), 99 * n ≤ 100 * m → (n : ℝ) ^ A * osc hm (glaw n fun _ => True) ≤ C) :
    ∀ (n m : ℕ) (hm : m ≤ n), 1 ≤ m →
      osc hm (glaw n fun _ => True) ≤ (C + 199 * C + 2 * 200 ^ A) / (m : ℝ) ^ A - 199 * C / (n : ℝ) ^ A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m hm hm1
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hm1.trans hm
  have hmA : (0 : ℝ) < (m : ℝ) ^ A := by positivity
  have hnA : (0 : ℝ) < (n : ℝ) ^ A := by positivity
  have hmn : (m : ℝ) ^ A ≤ (n : ℝ) ^ A := pow_le_pow_left₀ (by linarith) (by exact_mod_cast hm) A
  -- `K/m^A − K'/n^A ≥ (K − K')/n^A`
  have hlow : (C + 2 * 200 ^ A) / (n : ℝ) ^ A ≤
      (C + 199 * C + 2 * 200 ^ A) / (m : ℝ) ^ A - 199 * C / (n : ℝ) ^ A := by
    have : (C + 199 * C + 2 * 200 ^ A) / (n : ℝ) ^ A ≤ (C + 199 * C + 2 * 200 ^ A) / (m : ℝ) ^ A :=
      div_le_div_of_nonneg_left (by positivity) hmA hmn
    have e : (C + 2 * 200 ^ A) / (n : ℝ) ^ A = (C + 199 * C + 2 * 200 ^ A) / (n : ℝ) ^ A - 199 * C / (n : ℝ) ^ A := by
      field_simp; ring
    linarith
  by_cases htop : 99 * n ≤ 100 * m
  · refine le_trans ?_ hlow
    have h := hC n m hm htop
    rw [le_div_iff₀ hnA]
    have : (0 : ℝ) ≤ 2 * 200 ^ A := by positivity
    nlinarith
  by_cases hsmall : n < 200
  · refine le_trans ?_ hlow
    rw [le_div_iff₀ hnA]
    have h200 : (n : ℝ) ^ A ≤ 200 ^ A := pow_le_pow_left₀ (by linarith) (by exact_mod_cast hsmall.le) A
    have h2 := osc_law_le_two hm
    have h0 := osc_nonneg hm (glaw n fun _ => True)
    nlinarith
  push Not at htop hsmall
  -- the step `n' = n − ⌊n/100⌋`
  obtain ⟨n', hn'⟩ : ∃ n', n' = n - n / 100 := ⟨_, rfl⟩
  have h1 : m ≤ n' := by omega
  have h2 : n' ≤ n := by omega
  have hlt : n' < n := by omega
  have h99 : 99 * n ≤ 100 * n' := by omega
  have h199 : 200 * n' ≤ 199 * n := by omega
  have hchain := osc_chain h1 h2 (glaw n fun _ => True)
  rw [push_glaw h2] at hchain
  have hstep := hC n n' h2 h99
  have hrec := ih n' hlt m h1 hm1
  have hn'R : (1 : ℝ) ≤ n' := by exact_mod_cast hm1.trans h1
  have hn'A : (0 : ℝ) < (n' : ℝ) ^ A := by positivity
  -- `199·C·(1/n'^A − 1/n^A) ≥ C/n^A`
  have hratio : (200 : ℝ) * (n' : ℝ) ^ A ≤ 199 * (n : ℝ) ^ A := by
    have hr : (200 : ℝ) * n' ≤ 199 * n := by exact_mod_cast h199
    obtain ⟨k, rfl⟩ : ∃ k, A = k + 1 := ⟨A - 1, by omega⟩
    rw [pow_succ, pow_succ]
    have hk : (n' : ℝ) ^ k ≤ (n : ℝ) ^ k := pow_le_pow_left₀ (by linarith) (by exact_mod_cast h2) k
    have hk0 : (0 : ℝ) ≤ (n' : ℝ) ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hr hk0, mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ 199 * n)]
  have hgain : C / (n : ℝ) ^ A ≤ 199 * C / (n' : ℝ) ^ A - 199 * C / (n : ℝ) ^ A := by
    rw [div_sub_div _ _ hn'A.ne' hnA.ne', div_le_div_iff₀ hnA (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hratio (mul_nonneg hC0 hnA.le)]
  have hstep' : osc h2 (glaw n fun _ => True) ≤ C / (n : ℝ) ^ A := by
    rw [le_div_iff₀ hnA]; linarith
  calc osc hm (glaw n fun _ => True) = osc (h1.trans h2) (glaw n fun _ => True) := rfl
    _ ≤ osc h2 (glaw n fun _ => True) + osc h1 (glaw n' fun _ => True) := hchain
    _ ≤ C / (n : ℝ) ^ A + ((C + 199 * C + 2 * 200 ^ A) / (m : ℝ) ^ A - 199 * C / (n' : ℝ) ^ A) := add_le_add hstep' hrec
    _ ≤ (C + 199 * C + 2 * 200 ^ A) / (m : ℝ) ^ A - 199 * C / (n : ℝ) ^ A := by linarith

/-- **Tao's Proposition 1.14** (fine-scale mixing): for every `A` there is `C` with `Osc_{m,n}(Syrac(ℤ/3^n)) ≤ C·m^{−A}` for all
`1 ≤ m ≤ n`. -/
theorem prop114 (A : ℕ) : ∃ K : ℝ, ∀ (n m : ℕ) (hm : m ≤ n), 1 ≤ m →
    (m : ℝ) ^ A * osc hm (glaw n fun _ => True) ≤ K := by
  obtain ⟨C, hC⟩ := prop114_high (A + 1)
  have hC0 : 0 ≤ C := by
    have := hC 0 0 le_rfl (by norm_num)
    simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero A), zero_mul] at this
    refine this
  have ht := osc_telescope (A := A + 1) (by omega) hC0 hC
  refine ⟨C + 199 * C + 2 * 200 ^ (A + 1), fun n m hm hm1 => ?_⟩
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmA : (0 : ℝ) < (m : ℝ) ^ (A + 1) := by positivity
  have h := ht n m hm hm1
  have hn0 : (0 : ℝ) ≤ 199 * C / (n : ℝ) ^ (A + 1) := by positivity
  have h' : osc hm (glaw n fun _ => True) ≤ (C + 199 * C + 2 * 200 ^ (A + 1)) / (m : ℝ) ^ (A + 1) := by linarith
  rw [le_div_iff₀ hmA] at h'
  have h0 := osc_nonneg hm (glaw n fun _ => True)
  have hle : (m : ℝ) ^ A ≤ (m : ℝ) ^ (A + 1) := pow_le_pow_right₀ hmR (by omega)
  nlinarith [mul_le_mul_of_nonneg_right hle h0]

end Riemann.Collatz.Tao.Mix
