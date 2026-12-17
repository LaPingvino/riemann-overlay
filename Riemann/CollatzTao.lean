/-
# Toward Tao (2019): the Syracuse map, Tao's Lemma 2.1, and the Syracuse random variable (`SESSION 460`)

Tao, *Almost all orbits of the Collatz map attain almost bounded values* (Forum Math. Pi 2022; arXiv 1909.03562).
This file builds the first layer of his argument.
* `syr`, `syr_odd`, `exists_collatz_iterate_eq_syr`: the Syracuse map `Syr n = (3n+1)/2^{ν₂(3n+1)}`, and its iterates
  are Collatz iterates.
* `matches_iff`: **Lemma 2.1 as a congruence.** Having valuation vector `l` (positive entries) is characterised by
  `3^{|l|} N + F l ≡ 2^{Σl} (mod 2^{Σl+1})`.
  `card_matches`: one residue mod `2^{Σl+1}` per vector, so the valuations of a uniform `N` are independent geometric.
* `affine_of_matches`: `2^{Σl} Syr^{|l|} N = 3^{|l|} N + F l`.
  `syr_iterate_zmod`: `Syr^n N mod 3^n` depends only on the valuation vector. This is the bridge to `Syrac(ℤ/3^n)`.
* `syracValue`, `syracChar`: Tao's Syracuse random variable and its characteristic function.
  `SyracFourierDecay`: Tao's Fourier decay, his main technical proposition, stated as a Prop.
  `TaoAlmostBounded`: his theorem, stated as a Prop. **Neither is proved here.**

`461`: `syr_mod_three` (the parity of `ν₂(3n+1)` fixes `Syr n mod 3`); `hasSum_weight` (the geometric
weights sum to `1`); `norm_syracChar_le` and `syracChar_zero`. The statements were checked against the paper (v7, §1) by a
delegated reader: `Syrac(ℤ/3^n) = Σ_m 3^{m-1} 2^{-a_{[1,m]}}` (1.29) is the reversal of our `2^{-|a|} F(a)`, and
the i.i.d. law is invariant under reversal. Fourier decay is Prop. 1.17, and the main theorem is Thm 1.3.
A numerical check (`SESSION 460`) of `syracChar` for `n ≤ 6`: the total mass is `1`, and `max_ξ |·|` falls from 0.577 to 0.096.
-/
import Riemann.Collatz
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Units
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

namespace Riemann.Collatz.Tao
open Riemann.Collatz Finset

/-- The Syracuse map on odd numbers: `Syr n = (3n+1) / 2^{ν₂(3n+1)}`. -/
def syr (n : ℕ) : ℕ := (3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)

theorem syr_mul_two_pow (n : ℕ) : syr n * 2 ^ padicValNat 2 (3 * n + 1) = 3 * n + 1 :=
  Nat.div_mul_cancel pow_padicValNat_dvd

theorem syr_odd (n : ℕ) : syr n % 2 = 1 := by
  have h := pow_succ_padicValNat_not_dvd (p := 2) (n := 3 * n + 1) (by omega)
  have e := syr_mul_two_pow n
  generalize padicValNat 2 (3 * n + 1) = v at h e
  rcases Nat.mod_two_eq_zero_or_one (syr n) with h0 | h1
  · exfalso; refine h ⟨syr n / 2, ?_⟩
    have : syr n = 2 * (syr n / 2) := by omega
    rw [← e, pow_succ]
    conv_lhs => rw [this]
    ring
  · refine h1

theorem collatz_two_mul (x : ℕ) : collatz (2 * x) = x := by
  unfold collatz; rw [if_pos (by omega)]; omega

theorem iterate_collatz_two_pow_mul (k m : ℕ) : collatz^[k] (2 ^ k * m) = m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_comm (2 ^ k) 2, mul_assoc, collatz_two_mul, ih]

/-- For odd `n`, one Syracuse step is `1 + ν₂(3n+1)` Collatz steps. -/
theorem syr_eq_iterate_collatz {n : ℕ} (hn : n % 2 = 1) :
    syr n = collatz^[padicValNat 2 (3 * n + 1) + 1] n := by
  rw [Function.iterate_succ_apply]
  have : collatz n = 3 * n + 1 := by unfold collatz; rw [if_neg (by omega)]
  rw [this]
  have e := syr_mul_two_pow n
  generalize padicValNat 2 (3 * n + 1) = v at e ⊢
  rw [← e, mul_comm, iterate_collatz_two_pow_mul]

theorem exists_collatz_iterate_eq_syr (i : ℕ) {n : ℕ} (hn : n % 2 = 1) :
    ∃ k, collatz^[k] n = syr^[i] n := by
  induction i with
  | zero => refine ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨k, hk⟩ := ih
    have hodd : (syr^[i] n) % 2 = 1 := by
      rcases i with _ | i
      · simpa using hn
      · rw [Function.iterate_succ_apply']; refine syr_odd _
    refine ⟨padicValNat 2 (3 * syr^[i] n + 1) + 1 + k, ?_⟩
    rw [Function.iterate_add_apply, hk, ← syr_eq_iterate_collatz hodd, Function.iterate_succ_apply']

/-! ### Valuation vectors and the affine formula -/

/-- `N` has valuation vector beginning with `l`, and the iterate after `l` is odd. -/
def Matches : List ℕ → ℕ → Prop
  | [], N => N % 2 = 1
  | a :: l, N => padicValNat 2 (3 * N + 1) = a ∧ Matches l (syr N)

/-- `F l = ∑ 3^{n-1-i} 2^{a_0+…+a_{i-1}}`, by the front recursion `F (a :: l) = 3^{|l|} + 2^a F l`. -/
def F : List ℕ → ℕ
  | [] => 0
  | a :: l => 3 ^ l.length + 2 ^ a * F l

theorem F_odd {l : List ℕ} (hl : ∀ a ∈ l, 1 ≤ a) (hne : l ≠ []) : F l % 2 = 1 := by
  match l, hl, hne with
  | a :: l, hl, _ =>
    have ha : 1 ≤ a := hl a (by simp)
    have h3 : 3 ^ l.length % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    have h2 : 2 ^ a * F l % 2 = 0 := by
      rw [Nat.mul_mod, show 2 ^ a % 2 = 0 by
        rw [← Nat.succ_pred_eq_of_pos ha, pow_succ]; simp]
      simp
    simp only [F]; omega

theorem valuation_of_odd_mul {a M : ℕ} (hM : M % 2 = 1) : padicValNat 2 (2 ^ a * M) = a := by
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

/-- **Tao's Lemma 2.1, as a congruence.** For a vector `l` of positive integers with sum `s`, having valuation
vector `l` (with odd iterate after it) is characterised by `3^{|l|} N + F l ≡ 2^s (mod 2^{s+1})`. -/
theorem matches_iff (l : List ℕ) (hl : ∀ a ∈ l, 1 ≤ a) (N : ℕ) :
    Matches l N ↔ (3 ^ l.length * N + F l) % 2 ^ (l.sum + 1) = 2 ^ l.sum := by
  induction l generalizing N with
  | nil => simp [Matches, F]
  | cons a l ih =>
    have hl' : ∀ b ∈ l, 1 ≤ b := fun b hb => hl b (List.mem_cons_of_mem a hb)
    have ha : 1 ≤ a := hl a List.mem_cons_self
    simp only [Matches, F, List.length_cons, List.sum_cons]
    have key : 3 ^ (l.length + 1) * N + (3 ^ l.length + 2 ^ a * F l) =
        3 ^ l.length * (3 * N + 1) + 2 ^ a * F l := by ring
    rw [key]
    have hP : 2 ^ (a + l.sum + 1) = 2 ^ a * 2 ^ (l.sum + 1) := by ring
    have hQ : 2 ^ (a + l.sum) = 2 ^ a * 2 ^ l.sum := by ring
    constructor
    · rintro ⟨hv, hm⟩
      have e := syr_mul_two_pow N
      rw [hv] at e
      rw [← e, show 3 ^ l.length * (syr N * 2 ^ a) + 2 ^ a * F l = 2 ^ a * (3 ^ l.length * syr N + F l)
        by ring, hP, hQ, Nat.mul_mod_mul_left, (ih hl' _).1 hm]
    · intro h
      -- `2^a ∣ 3N+1`
      have hdvd : 2 ^ a ∣ 3 * N + 1 := by
        have h1 : 2 ^ a ∣ 3 ^ l.length * (3 * N + 1) + 2 ^ a * F l := by
          have := Nat.div_add_mod (3 ^ l.length * (3 * N + 1) + 2 ^ a * F l) (2 ^ (a + l.sum + 1))
          rw [h] at this
          rw [← this, hP, hQ]
          refine dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_right _ _)
        have h2 : 2 ^ a ∣ 3 ^ l.length * (3 * N + 1) := (Nat.dvd_add_left (dvd_mul_right _ _)).1 h1
        refine (Nat.Coprime.dvd_of_dvd_mul_left ?_ h2)
        refine Nat.Coprime.pow _ _ (by decide)
      obtain ⟨M, hM⟩ := hdvd
      have hmod : (3 ^ l.length * M + F l) % 2 ^ (l.sum + 1) = 2 ^ l.sum := by
        rw [hM, show 3 ^ l.length * (2 ^ a * M) + 2 ^ a * F l = 2 ^ a * (3 ^ l.length * M + F l) by ring,
          hP, hQ, Nat.mul_mod_mul_left] at h
        refine Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) a) h
      -- `M` is odd
      have hModd : M % 2 = 1 := by
        by_cases hne : l = []
        · subst hne; simpa [F] using hmod
        · have hs : 1 ≤ l.sum := by
            obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil l hne
            exact_mod_cast (hl' b hb).trans (List.le_sum_of_mem hb)
          have hF := F_odd hl' hne
          have h3 : 3 ^ l.length % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
          have hev : (3 ^ l.length * M + F l) % 2 = 0 := by
            have : (3 ^ l.length * M + F l) % 2 ^ (l.sum + 1) % 2 = 0 := by
              rw [hmod, ← Nat.succ_pred_eq_of_pos hs, pow_succ]; simp
            rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))] at this
          rw [Nat.add_mod, Nat.mul_mod, h3, hF] at hev
          omega
      have hv : padicValNat 2 (3 * N + 1) = a := by rw [hM]; refine valuation_of_odd_mul hModd
      have hs : syr N = M := by
        have e := syr_mul_two_pow N
        rw [hv, hM] at e
        refine Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : 0 < 2) a) (by rw [e, mul_comm])
      refine ⟨hv, ?_⟩
      rw [hs]; refine (ih hl' M).2 hmod

/-- **The affine formula**: if `N` has valuation vector `l`, then `2^{Σl} Syr^{|l|} N = 3^{|l|} N + F l`. -/
theorem affine_of_matches (l : List ℕ) (N : ℕ) (h : Matches l N) :
    2 ^ l.sum * syr^[l.length] N = 3 ^ l.length * N + F l := by
  induction l generalizing N with
  | nil => simp [F]
  | cons a l ih =>
    obtain ⟨hv, hm⟩ := h
    have e := syr_mul_two_pow N
    rw [hv] at e
    simp only [List.sum_cons, List.length_cons, F, Function.iterate_succ_apply]
    calc 2 ^ (a + l.sum) * syr^[l.length] (syr N) = 2 ^ a * (2 ^ l.sum * syr^[l.length] (syr N)) := by ring
      _ = 2 ^ a * (3 ^ l.length * syr N + F l) := by rw [ih _ hm]
      _ = 3 ^ l.length * (syr N * 2 ^ a) + 2 ^ a * F l := by ring
      _ = 3 ^ (l.length + 1) * N + (3 ^ l.length + 2 ^ a * F l) := by rw [e]; ring

/-- Matching depends only on `N mod 2^{Σl+1}`. -/
theorem matches_iff_mod (l : List ℕ) (hl : ∀ a ∈ l, 1 ≤ a) (N : ℕ) :
    Matches l N ↔ Matches l (N % 2 ^ (l.sum + 1)) := by
  rw [matches_iff l hl, matches_iff l hl]
  conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

/-- One residue class: for `c` coprime to `M`, the congruence `c N + F ≡ t (mod M)` has one solution `N < M`. -/
theorem card_affine_mod_eq_one {M c F t : ℕ} (hM : 0 < M) (hc : Nat.Coprime c M) (ht : t < M) :
    ((range M).filter fun N => (c * N + F) % M = t).card = 1 := by
  have : NeZero M := ⟨hM.ne'⟩
  set u : (ZMod M)ˣ := ZMod.unitOfCoprime c hc
  set z : ZMod M := (u⁻¹ : (ZMod M)ˣ) * ((t : ZMod M) - F)
  rw [Finset.card_eq_one]
  refine ⟨z.val, ?_⟩
  ext N
  simp only [mem_filter, mem_range, mem_singleton]
  have key : ∀ N : ℕ, (c * N + F) % M = t ↔ (N : ZMod M) = z := by
    intro N
    have hu : ((u : ZMod M)) = c := ZMod.coe_unitOfCoprime c hc
    constructor
    · intro h
      have h' : ((c * N + F : ℕ) : ZMod M) = t := by
        rw [← h, ZMod.natCast_mod]
      push_cast at h'
      simp only [z]
      rw [← hu] at h'
      rw [Units.eq_inv_mul_iff_mul_eq, ← h']; ring
    · intro h
      have h' : ((c * N + F : ℕ) : ZMod M) = (t : ZMod M) := by
        push_cast; rw [h, ← hu]; simp only [z]
        rw [← mul_assoc, Units.mul_inv, one_mul]; ring
      rw [ZMod.natCast_eq_natCast_iff'] at h'
      rw [h', Nat.mod_eq_of_lt ht]
  constructor
  · rintro ⟨hN, h⟩
    have := (key N).1 h
    rw [← this, ZMod.val_natCast, Nat.mod_eq_of_lt hN]
  · rintro rfl
    refine ⟨ZMod.val_lt z, (key _).2 (ZMod.natCast_zmod_val z)⟩

open Classical in
/-- **Tao's Lemma 2.1, counted**: among `N < 2^{s+1}`, `s = Σl`, one has valuation vector `l`. So for `N` uniform
mod `2^{s+1}`, the vector `l` has probability `2^{-s}`: the valuations are independent and geometric. -/
theorem card_matches (l : List ℕ) (hl : ∀ a ∈ l, 1 ≤ a) :
    ((range (2 ^ (l.sum + 1))).filter fun N => Matches l N).card = 1 := by
  have : ((range (2 ^ (l.sum + 1))).filter fun N => Matches l N) =
      (range (2 ^ (l.sum + 1))).filter fun N => (3 ^ l.length * N + F l) % 2 ^ (l.sum + 1) = 2 ^ l.sum := by
    ext N; simp only [mem_filter, matches_iff l hl]
  rw [this]
  refine card_affine_mod_eq_one (by positivity) (Nat.Coprime.pow _ _ (by decide))
    (Nat.pow_lt_pow_right (by norm_num) (by omega))

/-! ### The bridge to Tao's Syracuse random variable -/

theorem isUnit_two_pow_zmod_three_pow (s n : ℕ) : IsUnit ((2 : ZMod (3 ^ n)) ^ s) := by
  refine IsUnit.pow _ ?_
  have : ((2 : ℕ) : ZMod (3 ^ n)) = 2 := by norm_num
  rw [← this, ZMod.isUnit_iff_coprime]
  refine Nat.Coprime.pow_right _ (by decide)

/-- **`Syr^n N mod 3^n` depends only on the valuation vector**: `Syr^{|l|} N ≡ 2^{-Σl} F l (mod 3^{|l|})`.
The `3^n N` term of the affine formula vanishes mod `3^n`. -/
theorem syr_iterate_zmod (l : List ℕ) (N : ℕ) (h : Matches l N) :
    ((syr^[l.length] N : ℕ) : ZMod (3 ^ l.length)) = (F l : ZMod (3 ^ l.length)) * ((2 : ZMod _) ^ l.sum)⁻¹ := by
  have e := congrArg (fun x : ℕ => (x : ZMod (3 ^ l.length))) (affine_of_matches l N h)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at e
  have h3 : (3 : ZMod (3 ^ l.length)) ^ l.length = 0 := by
    have := ZMod.natCast_self (3 ^ l.length)
    push_cast at this; refine this
  rw [h3, zero_mul, zero_add] at e
  have hu := isUnit_two_pow_zmod_three_pow l.sum l.length
  rw [← e, mul_comm, ← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]

/-- The value of Tao's Syracuse random variable on a vector `a` of valuations `a i + 1`:
`2^{-|a|} F(a) = ∑ 3^{n-1-i} 2^{-(a_i + … + a_{n-1})}` in `ZMod 3^n`. -/
def syracValue (n : ℕ) (a : Fin n → ℕ) : ZMod (3 ^ n) :=
  let l := List.ofFn fun i => a i + 1
  (F l : ZMod (3 ^ n)) * ((2 : ZMod _) ^ l.sum)⁻¹

/-- The characteristic function of `Syrac(ℤ/3^n)` at frequency `ξ`: the valuations are independent geometric,
`P(a_i + 1 = k) = 2^{-k}`. -/
noncomputable def syracChar (n : ℕ) (ξ : ℤ) : ℂ :=
  ∑' a : Fin n → ℕ, ((1 / 2 : ℂ) ^ (∑ i, (a i + 1))) *
    Complex.exp (-2 * Real.pi * Complex.I * ξ * (syracValue n a).val / 3 ^ n)

/-- **Tao's Fourier decay** (Tao 2019, Proposition 1.17; numbering checked in `461`): for `ξ` coprime to `3`,
the characteristic function of the Syracuse random variable decays faster than any power of `n`. A Prop. -/
def SyracFourierDecay : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ ξ : ℤ, ¬ (3 : ℤ) ∣ ξ →
    ‖syracChar n ξ‖ ≤ C * (n : ℝ) ^ (-A)

open Classical in
/-- **Tao's theorem** (2019): for any `f → ∞`, almost all `N` (in logarithmic density) have some Collatz iterate
at most `f N`. A Prop. -/
def TaoAlmostBounded : Prop :=
  ∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
    Filter.Tendsto (fun X : ℕ =>
      (∑ N ∈ (Finset.Icc 1 X).filter (fun N => ∃ k, (collatz^[k] N : ℝ) ≤ f N), (1 / (N : ℝ))) /
        Real.log X) Filter.atTop (nhds 1)

/-! ## `SESSION 461` -/

/-! ### What drops out: `Syr n mod 3` -/

theorem two_pow_mod_three (v : ℕ) : 2 ^ v % 3 = if v % 2 = 0 then 1 else 2 := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    rcases v with _ | _ | v
    · rfl
    · rfl
    · rw [show v + 1 + 1 = v + 2 from rfl, pow_add, Nat.mul_mod, ih v (by omega)]
      split <;> split <;> omega

/-- **`Syr n mod 3` is fixed by the parity of the halving count**: `Syr n ≡ 1` if `ν₂(3n+1)` is even and
`≡ 2` if odd, hence `Syr n % 3 ≠ 0`. With Lemma 2.1, `Syr N ≡ 2 (mod 3)` has
probability `1/2 + 1/8 + … = 2/3`, `Syrac(ℤ/3) = (0, 1/3, 2/3)`. -/
theorem syr_mod_three (n : ℕ) :
    syr n % 3 = if padicValNat 2 (3 * n + 1) % 2 = 0 then 1 else 2 := by
  have e := syr_mul_two_pow n
  have h1 : syr n % 3 * (2 ^ padicValNat 2 (3 * n + 1) % 3) % 3 = 1 := by
    rw [← Nat.mul_mod, e]; omega
  rw [two_pow_mod_three] at h1
  split_ifs at h1 ⊢ <;> omega

/-! ### The geometric weights are a probability; `‖syracChar‖ ≤ 1` -/

/-- The weight of a valuation vector: `∏ (1/2)^{a_i+1}`. -/
noncomputable def weight (n : ℕ) (a : Fin n → ℕ) : ℝ := ∏ i, ((1 : ℝ) / 2) ^ (a i + 1)

theorem hasSum_geom_half : HasSum (fun k : ℕ => ((1 : ℝ) / 2) ^ (k + 1)) 1 := by
  have h : (fun k : ℕ => ((1 : ℝ) / 2) ^ (k + 1)) = fun k => 1 / 2 * (1 / 2) ^ k := by
    funext k; ring
  rw [h]
  have := hasSum_geometric_two.mul_left (1 / 2)
  rwa [show (1 : ℝ) / 2 * 2 = 1 by norm_num] at this

theorem weight_cons (n k : ℕ) (a : Fin n → ℕ) :
    weight (n + 1) (Fin.cons k a) = ((1 : ℝ) / 2) ^ (k + 1) * weight n a := by
  simp only [weight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem weight_nonneg (n : ℕ) (a : Fin n → ℕ) : 0 ≤ weight n a :=
  prod_nonneg fun _ _ => by positivity

/-- **The weights sum to `1`**: independent `Geom(2)` valuations. -/
theorem hasSum_weight (n : ℕ) : HasSum (weight n) 1 := by
  induction n with
  | zero =>
    have hw : weight 0 = fun _ => 1 := by funext a; simp [weight]
    rw [hw]
    have := hasSum_single (f := fun _ : Fin 0 → ℕ => (1 : ℝ)) (default : Fin 0 → ℕ)
      (fun b hb => absurd (Subsingleton.elim b default) hb)
    refine this
  | succ n ih =>
    have h1 : Summable fun k : ℕ => ‖((1 : ℝ) / 2) ^ (k + 1)‖ :=
      hasSum_geom_half.summable.congr fun k => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h2 : Summable fun a : Fin n → ℕ => ‖weight n a‖ :=
      ih.summable.congr fun a => by rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg n a)]
    have hs : Summable fun x : ℕ × (Fin n → ℕ) => ((1 : ℝ) / 2) ^ (x.1 + 1) * weight n x.2 :=
      summable_mul_of_summable_norm (R := ℝ) (f := fun k : ℕ => ((1 : ℝ) / 2) ^ (k + 1)) (g := weight n) h1 h2
    have hprod := HasSum.mul (f := fun k : ℕ => ((1 : ℝ) / 2) ^ (k + 1)) (g := weight n)
      hasSum_geom_half ih hs
    rw [mul_one] at hprod
    rw [← (Fin.consEquiv fun _ => ℕ).hasSum_iff]
    have : (weight (n + 1) ∘ (Fin.consEquiv fun _ => ℕ)) =
        fun x : ℕ × (Fin n → ℕ) => ((1 : ℝ) / 2) ^ (x.1 + 1) * weight n x.2 := by
      funext x; refine weight_cons n x.1 x.2
    rw [this]; refine hprod

theorem syracChar_term_norm (n : ℕ) (ξ : ℤ) (a : Fin n → ℕ) :
    ‖((1 / 2 : ℂ) ^ (∑ i, (a i + 1))) *
      Complex.exp (-2 * Real.pi * Complex.I * ξ * (syracValue n a).val / 3 ^ n)‖ = weight n a := by
  rw [norm_mul, norm_pow, weight, ← prod_pow_eq_pow_sum]
  have : ‖Complex.exp (-2 * Real.pi * Complex.I * ξ * (syracValue n a).val / 3 ^ n)‖ = 1 := by
    have e : -2 * Real.pi * Complex.I * ξ * (syracValue n a).val / 3 ^ n =
        ((-2 * Real.pi * ξ * (syracValue n a).val / 3 ^ n : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, Complex.norm_exp_ofReal_mul_I]
  rw [this, mul_one]
  simp

/-- **`‖syracChar n ξ‖ ≤ 1`**: a characteristic function of a probability law. -/
theorem norm_syracChar_le (n : ℕ) (ξ : ℤ) : ‖syracChar n ξ‖ ≤ 1 := by
  have hs : Summable fun a : Fin n → ℕ => ‖((1 / 2 : ℂ) ^ (∑ i, (a i + 1))) *
      Complex.exp (-2 * Real.pi * Complex.I * ξ * (syracValue n a).val / 3 ^ n)‖ := by
    simp only [syracChar_term_norm]; refine (hasSum_weight n).summable
  calc ‖syracChar n ξ‖ ≤ ∑' a, ‖((1 / 2 : ℂ) ^ (∑ i, (a i + 1))) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (syracValue n a).val / 3 ^ n)‖ := norm_tsum_le_tsum_norm hs
    _ = 1 := by simp only [syracChar_term_norm]; refine (hasSum_weight n).tsum_eq

/-- At `ξ = 0` the characteristic function is `1`: the law has total mass `1`. -/
theorem syracChar_zero (n : ℕ) : syracChar n 0 = 1 := by
  have h := (Complex.hasSum_ofReal.2 (hasSum_weight n)).tsum_eq
  unfold syracChar
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one]
  rw [Complex.ofReal_one] at h
  refine Eq.trans ?_ h
  congr 1; funext a
  simp only [weight, Complex.ofReal_prod, Complex.ofReal_pow, ← prod_pow_eq_pow_sum]
  push_cast; rfl

end Riemann.Collatz.Tao
