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
  `TaoAlmostBounded`: his theorem, stated as a Prop. **Neither is proved in this file.** (`538`: `SyracFourierDecay` is
  proved as `syracFourierDecay` in `CollatzTaoWalk.lean`.)

`461`: `syr_mod_three` (the parity of `ν₂(3n+1)` fixes `Syr n mod 3`); `hasSum_weight` (the geometric
weights sum to `1`); `norm_syracChar_le` and `syracChar_zero`. The statements were checked against the paper (v7, §1) by a
delegated reader: `Syrac(ℤ/3^n) = Σ_m 3^{m-1} 2^{-a_{[1,m]}}` (1.29) is the reversal of our `2^{-|a|} F(a)`, and
the i.i.d. law is invariant under reversal. Fourier decay is Prop. 1.17, and the main theorem is Thm 1.3.
`462`, **the pairing trick** (Tao §7, (7.4)–(7.6) and Lemma 7.2's identity):
* `eChar` (characters of `ℤ/3^n`), `twoInv`, `red`; `tval`, Tao's value peeled from the last coordinate, and `chiT`, its characteristic function.
  `chiT_succ` is the one-step recursion `χ_{n+1}(ζ) = Σ_x 2^{-(x+1)} e(ζ 2^{-(x+1)}) χ_n(ζ 2^{-(x+1)} mod 3^n)`.
* **`chiT_pair`**: `χ_{n+2}(ζ) = Σ_s 2^{-(s+2)} G_s(u_s) χ_n(u_s mod 3^n)`, with `u_s = ζ 2^{-(s+2)}` and
  `G_s(u) = Σ_{c=1}^{s+1} e(u(2^c+3))`. `norm_chiT_pair_le` is the resulting inequality, and `norm_pairSum_le` gives `|G_s| ≤ s+1`.
* **`norm_pairSum_one`**: at `b = 3`, `|G_1(u)| = |e(5u) + e(7u)| = 2|cos(π · val(2u)/3^m)|`.
* **`syracChar_eq_chiT`**, via `syracValue_eq_tval`: all of this applies to the `syracChar` of `SyracFourierDecay`.
`463`: **`norm_chiT_le_pairMaj`**, Tao's (7.5) in recursive form, `|χ_n| ≤ M_n ≤ 1`, using the Pascal law
`Σ (s+1)/2^{s+2} = 1` (`hasSum_pascal`). **`norm_pairSum_one_le_of_white`** is Lemma 7.2: a white `b = 3` point has
`|f| ≤ 1 − 2ε²`, through `abs_cos_pi_le_of_far` and Mathlib's `cos_le_one_sub_mul_cos_sq`. `pairMaj_le_of_white` says one white step gives `M ≤ 1 − ε²/2`.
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
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round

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

/-! ## The pairing trick (`SESSION 462`) -/

section Pairing
open Complex

/-! ### Additive characters of `ℤ/3^n` -/

/-- The additive character `z ↦ exp(−2πi · z/3^n)` of `ℤ/3^n`. -/
noncomputable def eChar (n : ℕ) (z : ZMod (3 ^ n)) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (z.val : ℂ) / 3 ^ n)

theorem exp_neg_two_pi_nat (q : ℕ) : Complex.exp (-2 * Real.pi * Complex.I * q) = 1 := by
  have := Complex.exp_nat_mul_two_pi_mul_I q
  rw [show -2 * (Real.pi : ℂ) * Complex.I * q = -(q * (2 * Real.pi * Complex.I)) by ring, Complex.exp_neg,
    this, inv_one]

/-- `eChar n` of a natural number `k` is `exp(−2πi k/3^n)`, whatever the size of `k`. -/
theorem eChar_natCast (n k : ℕ) :
    eChar n (k : ZMod (3 ^ n)) = Complex.exp (-2 * Real.pi * Complex.I * k / 3 ^ n) := by
  unfold eChar
  rw [ZMod.val_natCast]
  have hk := Nat.div_add_mod k (3 ^ n)
  have h3 : (3 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  conv_rhs => rw [← hk]
  push_cast
  rw [show -2 * (Real.pi : ℂ) * Complex.I * (3 ^ n * ((k / 3 ^ n : ℕ) : ℂ) + ((k % 3 ^ n : ℕ) : ℂ)) / 3 ^ n =
      -2 * Real.pi * Complex.I * ((k / 3 ^ n : ℕ) : ℂ) + -2 * Real.pi * Complex.I * ((k % 3 ^ n : ℕ) : ℂ) / 3 ^ n by
    field_simp; ring, Complex.exp_add, exp_neg_two_pi_nat, one_mul]

theorem eChar_add (n : ℕ) (z w : ZMod (3 ^ n)) : eChar n (z + w) = eChar n z * eChar n w := by
  have hz := ZMod.natCast_zmod_val z
  have hw := ZMod.natCast_zmod_val w
  conv_lhs => rw [← hz, ← hw, ← Nat.cast_add, eChar_natCast]
  unfold eChar; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem norm_eChar (n : ℕ) (z : ZMod (3 ^ n)) : ‖eChar n z‖ = 1 := by
  unfold eChar
  rw [show -2 * (Real.pi : ℂ) * Complex.I * (z.val : ℂ) / 3 ^ n =
      ((-2 * Real.pi * z.val / 3 ^ n : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Reduction `ℤ/3^{n+1} → ℤ/3^n`. -/
abbrev red (n : ℕ) : ZMod (3 ^ (n + 1)) →+* ZMod (3 ^ n) := ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ n)) _

/-- `e_{n+1}(3w) = e_n(w mod 3^n)`. -/
theorem eChar_three_mul (n : ℕ) (w : ZMod (3 ^ (n + 1))) : eChar (n + 1) (3 * w) = eChar n (red n w) := by
  have hw := ZMod.natCast_zmod_val w
  rw [← hw, show (3 : ZMod (3 ^ (n + 1))) * (w.val : ZMod _) = ((3 * w.val : ℕ) : ZMod _) by push_cast; ring,
    eChar_natCast, map_natCast, eChar_natCast]
  congr 1; push_cast; field_simp; ring

theorem red_natCast_val (n : ℕ) (z : ZMod (3 ^ n)) : red n (z.val : ZMod (3 ^ (n + 1))) = z := by
  rw [map_natCast, ZMod.natCast_zmod_val]

/-! ### `1/2` in `ℤ/3^n` -/

theorem coprime_two_three_pow (n : ℕ) : Nat.Coprime 2 (3 ^ n) := Nat.Coprime.pow_right _ (by decide)

/-- `2⁻¹` in `ℤ/3^n`. -/
noncomputable def twoInv (n : ℕ) : ZMod (3 ^ n) := ((ZMod.unitOfCoprime 2 (coprime_two_three_pow n))⁻¹ : (ZMod (3 ^ n))ˣ)

theorem two_mul_twoInv (n : ℕ) : 2 * twoInv n = 1 := by
  have := (ZMod.unitOfCoprime 2 (coprime_two_three_pow n)).mul_inv
  rw [ZMod.coe_unitOfCoprime] at this
  simp [twoInv] at this ⊢

theorem eq_twoInv {n : ℕ} {y : ZMod (3 ^ n)} (h : 2 * y = 1) : y = twoInv n := by
  have := congrArg (twoInv n * ·) h
  simp only [← mul_assoc, mul_comm (twoInv n) 2, two_mul_twoInv, one_mul, mul_one] at this
  refine this

theorem red_twoInv (n : ℕ) : red n (twoInv (n + 1)) = twoInv n := by
  refine eq_twoInv ?_
  have := congrArg (red n) (two_mul_twoInv (n + 1))
  rw [map_mul, map_one, map_ofNat] at this
  refine this

/-! ### Tao's value, peeled from the last coordinate -/

/-- `tval (n+1) a = 2^{-(a_n+1)} (3 · tval n (init a) + 1)`: Tao's recursion (1.24). -/
noncomputable def tval : (n : ℕ) → (Fin n → ℕ) → ZMod (3 ^ n)
  | 0, _ => 0
  | n + 1, a => twoInv (n + 1) ^ (a (Fin.last n) + 1) *
      (3 * ((tval n (Fin.init a)).val : ZMod (3 ^ (n + 1))) + 1)

/-- The characteristic function of Tao's value, at a frequency `ζ ∈ ℤ/3^n`. -/
noncomputable def chiT (n : ℕ) (ζ : ZMod (3 ^ n)) : ℂ := ∑' a : Fin n → ℕ, (weight n a : ℂ) * eChar n (ζ * tval n a)

theorem weight_snoc (n k : ℕ) (a : Fin n → ℕ) :
    weight (n + 1) (Fin.snoc a k) = ((1 : ℝ) / 2) ^ (k + 1) * weight n a := by
  simp only [weight, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; ring

theorem norm_chiT_term_le (n : ℕ) (ζ : ZMod (3 ^ n)) (a : Fin n → ℕ) :
    ‖(weight n a : ℂ) * eChar n (ζ * tval n a)‖ = weight n a := by
  rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg n a)]

theorem summable_chiT (n : ℕ) (ζ : ZMod (3 ^ n)) :
    Summable fun a : Fin n → ℕ => (weight n a : ℂ) * eChar n (ζ * tval n a) :=
  Summable.of_norm (by simp only [norm_chiT_term_le]; refine (hasSum_weight n).summable)

theorem norm_chiT_le (n : ℕ) (ζ : ZMod (3 ^ n)) : ‖chiT n ζ‖ ≤ 1 := by
  calc ‖chiT n ζ‖ ≤ ∑' a, ‖(weight n a : ℂ) * eChar n (ζ * tval n a)‖ :=
        norm_tsum_le_tsum_norm (by simp only [norm_chiT_term_le]; refine (hasSum_weight n).summable)
    _ = 1 := by simp only [norm_chiT_term_le]; refine (hasSum_weight n).tsum_eq

/-- **One step of Tao's recursion**: `χ_{n+1}(ζ) = Σ_x 2^{-(x+1)} e(ζ 2^{-(x+1)}) χ_n(ζ 2^{-(x+1)} mod 3^n)`. -/
theorem chiT_succ (n : ℕ) (ζ : ZMod (3 ^ (n + 1))) :
    chiT (n + 1) ζ = ∑' x : ℕ, ((1 / 2 : ℂ) ^ (x + 1)) * eChar (n + 1) (ζ * twoInv (n + 1) ^ (x + 1)) *
      chiT n (red n (ζ * twoInv (n + 1) ^ (x + 1))) := by
  set e := Fin.snocEquiv (fun _ : Fin (n + 1) => ℕ)
  have he : ∀ p : ℕ × (Fin n → ℕ), e p = Fin.snoc p.2 p.1 := fun p => rfl
  -- the term at `snoc a x`
  have hterm : ∀ p : ℕ × (Fin n → ℕ),
      (weight (n + 1) (e p) : ℂ) * eChar (n + 1) (ζ * tval (n + 1) (e p)) =
        ((1 / 2 : ℂ) ^ (p.1 + 1)) * eChar (n + 1) (ζ * twoInv (n + 1) ^ (p.1 + 1)) *
          ((weight n p.2 : ℂ) * eChar n (red n (ζ * twoInv (n + 1) ^ (p.1 + 1)) * tval n p.2)) := by
    intro p
    rw [he, weight_snoc]
    simp only [tval, Fin.snoc_last, Fin.init_snoc]
    rw [show ζ * (twoInv (n + 1) ^ (p.1 + 1) * (3 * ((tval n p.2).val : ZMod (3 ^ (n + 1))) + 1)) =
        ζ * twoInv (n + 1) ^ (p.1 + 1) + 3 * (ζ * twoInv (n + 1) ^ (p.1 + 1) * ((tval n p.2).val : ZMod _)) by ring,
      eChar_add, eChar_three_mul, map_mul, red_natCast_val]
    push_cast; ring
  have hsum : Summable fun p : ℕ × (Fin n → ℕ) =>
      (weight (n + 1) (e p) : ℂ) * eChar (n + 1) (ζ * tval (n + 1) (e p)) :=
    (e.summable_iff.2 (summable_chiT (n + 1) ζ))
  unfold chiT
  rw [← e.tsum_eq, hsum.tsum_prod]
  refine tsum_congr fun x => ?_
  simp only [hterm]
  rw [tsum_mul_left]


/-! ### The pairing trick (Tao §7, (7.4)–(7.6)) -/

theorem tsum_eq_tsum_antidiagonal {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {F : ℕ × ℕ → E}
    (hF : Summable F) :
    ∑' p, F p = ∑' s, ∑ kl ∈ Finset.antidiagonal s, F kl := by
  conv_rhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F]
  refine ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.2 hF).tsum_sigma'
    (fun n => (hasSum_fintype _).summable))

/-- `G_s(u) = Σ_{c=1}^{s+1} e(u (2^c + 3))`: the pair `(a, b − a)` with `b = s + 2` contributes `e(u(2^{a_2} + 3))`. -/
noncomputable def pairSum (m s : ℕ) (u : ZMod (3 ^ m)) : ℂ :=
  ∑ kl ∈ Finset.antidiagonal s, eChar m (u * (2 ^ (kl.2 + 1) + 3))

/-- **The pairing identity**: two steps of the recursion, regrouped by `b = a_1 + a_2 = s + 2`.
`χ_{n+2}(ζ) = Σ_s 2^{-(s+2)} G_s(ζ 2^{-(s+2)}) χ_n(ζ 2^{-(s+2)} mod 3^n)`. -/
theorem chiT_pair (n : ℕ) (ζ : ZMod (3 ^ (n + 2))) :
    chiT (n + 2) ζ = ∑' s : ℕ, ((1 / 2 : ℂ) ^ (s + 2)) * pairSum (n + 2) s (ζ * twoInv (n + 2) ^ (s + 2)) *
      chiT n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2)))) := by
  set t := twoInv (n + 2)
  have ht : red (n + 1) t = twoInv (n + 1) := red_twoInv (n + 1)
  -- the summand over `(x, y)`
  set F : ℕ × ℕ → ℂ := fun p => ((1 / 2 : ℂ) ^ (p.1 + 1 + p.2 + 1)) *
      eChar (n + 2) (ζ * t ^ (p.1 + p.2 + 2) * (2 ^ (p.2 + 1) + 3)) *
      chiT n (red n (red (n + 1) (ζ * t ^ (p.1 + p.2 + 2)))) with hFdef
  have hnorm : ∀ p, ‖F p‖ ≤ ((1 : ℝ) / 2) ^ (p.1 + 1) * ((1 : ℝ) / 2) ^ (p.2 + 1) := by
    intro p
    simp only [hFdef, norm_mul, norm_pow, norm_eChar, mul_one]
    calc ‖(1 / 2 : ℂ)‖ ^ (p.1 + 1 + p.2 + 1) * ‖chiT n _‖ ≤ ‖(1 / 2 : ℂ)‖ ^ (p.1 + 1 + p.2 + 1) * 1 :=
          mul_le_mul_of_nonneg_left (norm_chiT_le _ _) (by positivity)
      _ = _ := by
          rw [mul_one, show p.1 + 1 + p.2 + 1 = (p.1 + 1) + (p.2 + 1) by ring, pow_add]; norm_num
  have hgeom : Summable fun p : ℕ × ℕ => ((1 : ℝ) / 2) ^ (p.1 + 1) * ((1 : ℝ) / 2) ^ (p.2 + 1) :=
    summable_mul_of_summable_norm (R := ℝ) (f := fun k : ℕ => ((1 : ℝ) / 2) ^ (k + 1))
      (g := fun k : ℕ => ((1 : ℝ) / 2) ^ (k + 1))
      (hasSum_geom_half.summable.congr fun k => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
      (hasSum_geom_half.summable.congr fun k => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
  have hF : Summable F := Summable.of_norm_bounded hgeom hnorm
  -- unfold two steps
  have step : chiT (n + 2) ζ = ∑' x, ∑' y, F (x, y) := by
    rw [chiT_succ]
    refine tsum_congr fun x => ?_
    rw [chiT_succ, ← tsum_mul_left]
    refine tsum_congr fun y => ?_
    simp only [hFdef]
    have e1 : red (n + 1) (ζ * t ^ (x + 1)) * twoInv (n + 1) ^ (y + 1) =
        red (n + 1) (ζ * t ^ (x + y + 2)) := by
      rw [← ht, ← map_pow, ← map_mul]; congr 1; ring
    have e2 : ζ * t ^ (x + 1) = ζ * t ^ (x + y + 2) * 2 ^ (y + 1) := by
      have h' : ζ * t ^ (x + y + 2) * 2 ^ (y + 1) = ζ * t ^ (x + 1) * (2 * t) ^ (y + 1) := by ring
      rw [h', two_mul_twoInv, one_pow, mul_one]
    rw [e1, ← eChar_three_mul, e2,
      show ζ * t ^ (x + y + 2) * (2 ^ (y + 1) + 3) = ζ * t ^ (x + y + 2) * 2 ^ (y + 1) + 3 * (ζ * t ^ (x + y + 2))
        by ring, eChar_add]
    rw [show x + 1 + y + 1 = (x + 1) + (y + 1) by ring, pow_add]
    ring
  rw [step, ← hF.tsum_prod, tsum_eq_tsum_antidiagonal hF]
  refine tsum_congr fun s => ?_
  simp only [pairSum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.mem_antidiagonal] at hkl
  simp only [hFdef]
  rw [show kl.1 + kl.2 + 2 = s + 2 by omega, show kl.1 + 1 + kl.2 + 1 = s + 2 by omega]

theorem norm_pairSum_le (m s : ℕ) (u : ZMod (3 ^ m)) : ‖pairSum m s u‖ ≤ s + 1 := by
  unfold pairSum
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_eChar, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, mul_one]
  push_cast; rfl

/-- **The pairing inequality**: `|χ_{n+2}(ζ)| ≤ Σ_s 2^{-(s+2)} |G_s(u_s)| |χ_n(u_s mod 3^n)|`. -/
theorem norm_chiT_pair_le (n : ℕ) (ζ : ZMod (3 ^ (n + 2))) :
    ‖chiT (n + 2) ζ‖ ≤ ∑' s : ℕ, ((1 : ℝ) / 2) ^ (s + 2) * ‖pairSum (n + 2) s (ζ * twoInv (n + 2) ^ (s + 2))‖ *
      ‖chiT n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2))))‖ := by
  have hb : ∀ s : ℕ, ((1 : ℝ) / 2) ^ (s + 2) * ‖pairSum (n + 2) s (ζ * twoInv (n + 2) ^ (s + 2))‖ *
      ‖chiT n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2))))‖ ≤ ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) := by
    intro s
    calc _ ≤ ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) * 1 := by
          gcongr
          · refine norm_pairSum_le _ _ _
          · refine norm_chiT_le _ _
      _ = _ := mul_one _
  have hsum : Summable fun s : ℕ => ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) := by
    have := (summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖((1 : ℝ) / 2)‖ < 1))
    have h2 := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    refine ((this.add h2).mul_left (1 / 4)).congr fun s => ?_
    simp only [pow_one, pow_add]; ring
  have hn : ∀ s : ℕ, ‖((1 / 2 : ℂ) ^ (s + 2)) * pairSum (n + 2) s (ζ * twoInv (n + 2) ^ (s + 2)) *
      chiT n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2))))‖ =
      ((1 : ℝ) / 2) ^ (s + 2) * ‖pairSum (n + 2) s (ζ * twoInv (n + 2) ^ (s + 2))‖ *
      ‖chiT n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2))))‖ := by
    intro s; rw [norm_mul, norm_mul, norm_pow]; norm_num
  have hs2 : Summable fun s : ℕ => ((1 : ℝ) / 2) ^ (s + 2) * ‖pairSum (n + 2) s (ζ * twoInv (n + 2) ^ (s + 2))‖ *
      ‖chiT n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2))))‖ :=
    Summable.of_nonneg_of_le (fun s => by positivity) hb hsum
  rw [chiT_pair]
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
  · simp only [hn]; refine hs2
  · simp only [hn]

/-! ### Lemma 7.2's cancellation at `b = 3` -/

theorem norm_one_add_exp (φ : ℝ) : ‖1 + Complex.exp (φ * Complex.I)‖ = 2 * |Real.cos (φ / 2)| := by
  have h : 1 + Complex.exp (φ * Complex.I) =
      Complex.exp ((φ / 2 : ℝ) * Complex.I) * (2 * (Real.cos (φ / 2) : ℂ)) := by
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    field_simp
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
    ring_nf
    rw [Complex.exp_zero]; ring_nf
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs]

/-- **The `b = 3` pair cancels**: `G_1(u) = e(7u) + e(5u)` and `|G_1(u)| = 2 |cos(π · val(2u)/3^m)|`.
This is Tao's Lemma 7.2 identity `|f(x,3)| = |cos πθ|`. -/
theorem norm_pairSum_one (m : ℕ) (u : ZMod (3 ^ m)) :
    ‖pairSum m 1 u‖ = 2 * |Real.cos (Real.pi * (2 * u).val / 3 ^ m)| := by
  have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [pairSum, hanti, Finset.sum_pair (by decide)]
  simp only
  rw [show u * (2 ^ (1 + 1) + 3) = u * (2 ^ (0 + 1) + 3) + 2 * u by ring, eChar_add,
    show ∀ a b : ℂ, a * b + a = a * (1 + b) from fun a b => by ring, norm_mul, norm_eChar, one_mul]
  unfold eChar
  rw [show -2 * (Real.pi : ℂ) * Complex.I * ((2 * u).val : ℂ) / 3 ^ m =
      ((-2 * Real.pi * (2 * u).val / 3 ^ m : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_one_add_exp]
  congr 2
  rw [show -2 * Real.pi * ((2 * u).val : ℝ) / 3 ^ m / 2 = -(Real.pi * (2 * u).val / 3 ^ m) by ring, Real.cos_neg]


/-! ### The bridge: `tval = syracValue`, `chiT = syracChar` -/

theorem F_append (l : List ℕ) (x : ℕ) : F (l ++ [x]) = 3 * F l + 2 ^ l.sum := by
  induction l with
  | nil => simp [F]
  | cons a l ih =>
    simp only [List.cons_append, F, List.length_append, List.length_cons, List.length_nil, List.sum_cons, ih]
    ring

theorem inv_two_pow (n s : ℕ) : ((2 : ZMod (3 ^ n)) ^ s)⁻¹ = twoInv n ^ s := by
  have hu : IsUnit ((2 : ZMod (3 ^ n)) ^ s) := isUnit_two_pow_zmod_three_pow s n
  have h1 : (2 : ZMod (3 ^ n)) ^ s * twoInv n ^ s = 1 := by rw [← mul_pow, two_mul_twoInv, one_pow]
  calc ((2 : ZMod (3 ^ n)) ^ s)⁻¹ = ((2 : ZMod (3 ^ n)) ^ s)⁻¹ * ((2 : ZMod (3 ^ n)) ^ s * twoInv n ^ s) := by
        rw [h1, mul_one]
    _ = twoInv n ^ s := by rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]

theorem three_mul_lift_red (n : ℕ) (w : ZMod (3 ^ (n + 1))) :
    3 * ((red n w).val : ZMod (3 ^ (n + 1))) = 3 * w := by
  have hw := ZMod.natCast_zmod_val w
  conv_rhs => rw [← hw]
  have hr : red n w = ((w.val : ℕ) : ZMod (3 ^ n)) := by rw [← map_natCast (red n), hw]
  have key : ∀ v : ℕ, 3 * (v % 3 ^ n) % 3 ^ (n + 1) = 3 * v % 3 ^ (n + 1) := by
    intro v
    rw [show 3 ^ (n + 1) = 3 * 3 ^ n by ring, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  rw [hr, ZMod.val_natCast, ← Nat.cast_ofNat (R := ZMod (3 ^ (n + 1))) (n := 3), ← Nat.cast_mul, ← Nat.cast_mul,
    ZMod.natCast_eq_natCast_iff']
  refine key _

theorem syracValue_eq_tval (n : ℕ) (a : Fin n → ℕ) : syracValue n a = tval n a := by
  induction n with
  | zero => simp [syracValue, tval, F]
  | succ n ih =>
    rw [tval, ← ih]
    simp only [syracValue]
    rw [List.ofFn_succ', List.concat_eq_append, F_append, List.sum_append, List.sum_singleton]
    set l := List.ofFn fun i : Fin n => Fin.init a i + 1
    have hl : List.ofFn (fun i : Fin n => a (Fin.castSucc i) + 1) = l := rfl
    rw [hl, inv_two_pow, inv_two_pow, pow_add (twoInv (n + 1)) l.sum]
    -- `3 · lift (F l · 2^{-s} mod 3^n) = 3 · F l · 2^{-s}` in `ℤ/3^{n+1}`
    have hred : (F l : ZMod (3 ^ n)) * twoInv n ^ l.sum = red n ((F l : ZMod (3 ^ (n + 1))) * twoInv (n + 1) ^ l.sum) := by
      rw [map_mul, map_pow, red_twoInv, map_natCast]
    rw [hred, three_mul_lift_red]
    push_cast
    have h2 : (2 : ZMod (3 ^ (n + 1))) ^ l.sum * twoInv (n + 1) ^ l.sum = 1 := by
      rw [← mul_pow, two_mul_twoInv, one_pow]
    linear_combination (twoInv (n + 1) ^ (a (Fin.last n) + 1)) * h2

theorem eChar_zero (n : ℕ) : eChar n 0 = 1 := by
  have := eChar_natCast n 0; push_cast at this; rw [this]; simp

theorem eChar_zsmul (n : ℕ) (k : ℤ) (z : ZMod (3 ^ n)) : eChar n (k • z) = eChar n z ^ k := by
  have eChar_nsmul : ∀ k : ℕ, eChar n (k • z) = eChar n z ^ k := by
    intro k
    induction k with
    | zero => simp [eChar_zero]
    | succ k ih => rw [succ_nsmul, eChar_add, ih, pow_succ]
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · rw [natCast_zsmul, eChar_nsmul m, zpow_natCast]
  · have h := eChar_add n (m • z) (-(m • z))
    rw [add_neg_cancel, eChar_zero] at h
    have hne : eChar n (m • z) ≠ 0 := by
      intro h0; have := norm_eChar n (m • z); rw [h0, norm_zero] at this; norm_num at this
    rw [neg_zsmul, natCast_zsmul, zpow_neg, zpow_natCast, ← eChar_nsmul m]
    refine eq_inv_of_mul_eq_one_right h.symm

/-- **`syracChar` is `chiT`**: the pairing applies to the characteristic function in `SyracFourierDecay`. -/
theorem syracChar_eq_chiT (n : ℕ) (ξ : ℤ) : syracChar n ξ = chiT n (ξ : ZMod (3 ^ n)) := by
  unfold syracChar chiT
  refine tsum_congr fun a => ?_
  rw [syracValue_eq_tval, ← zsmul_eq_mul, eChar_zsmul]
  congr 1
  · simp only [weight, Complex.ofReal_prod, Complex.ofReal_pow, ← prod_pow_eq_pow_sum]; push_cast; rfl
  · unfold eChar
    rw [← Complex.exp_int_mul]; congr 1; ring

end Pairing

/-! ## Lemma 7.2 and the majorant (7.5) (`SESSION 463`) -/

/-! ### Lemma 7.2: white points cost a factor -/

/-- If `x` is more than `ε` from the nearest integer, `|cos πx| ≤ 1 − 2ε²`. -/
theorem abs_cos_pi_le_of_far {x ε : ℝ} (hε : 0 ≤ ε) (h : ε < |x - round x|) :
    |Real.cos (Real.pi * x)| ≤ 1 - 2 * ε ^ 2 := by
  set d := x - round x
  have hd : |d| ≤ 1 / 2 := abs_sub_round x
  have e0 : Real.cos (Real.pi * d) = (-1) ^ (round x) * Real.cos (Real.pi * x) := by
    rw [← Real.cos_sub_int_mul_pi]; congr 1; simp only [d]; ring
  have e : |Real.cos (Real.pi * x)| = |Real.cos (Real.pi * d)| := by
    rw [e0, abs_mul, abs_neg_one_zpow, one_mul]
  have hpd : |Real.pi * d| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  have hc0 : 0 ≤ Real.cos (Real.pi * d) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_le.1 hpd], (abs_le.1 hpd).2⟩
  have hc1 : Real.cos (Real.pi * d) ≤ 1 - 2 / Real.pi ^ 2 * (Real.pi * d) ^ 2 :=
    Real.cos_le_one_sub_mul_cos_sq (by linarith [Real.pi_pos])
  have hsq : 2 / Real.pi ^ 2 * (Real.pi * d) ^ 2 = 2 * d ^ 2 := by
    field_simp
  have hεd : ε ^ 2 ≤ d ^ 2 := by
    have : ε ≤ |d| := h.le
    nlinarith [abs_nonneg d, sq_abs d]
  rw [e, abs_of_nonneg hc0]
  linarith

/-- **Lemma 7.2** (with Tao's `exp(−cε²)` form): if `val(2u)/3^m` is more than `ε` from `ℤ`, the `b = 3` pair has
`|G_1(u)| ≤ 2(1 − 2ε²)`. Tao's `f(x,3) = G_1/2`. -/
theorem norm_pairSum_one_le_of_white {m : ℕ} {u : ZMod (3 ^ m)} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ε < |((2 * u).val : ℝ) / 3 ^ m - round (((2 * u).val : ℝ) / 3 ^ m)|) :
    ‖pairSum m 1 u‖ ≤ 2 * (1 - 2 * ε ^ 2) := by
  rw [norm_pairSum_one, mul_div_assoc]
  have := abs_cos_pi_le_of_far hε h
  linarith

/-! ### Iterating the pairing: Tao's majorant (7.5) -/

/-- Tao's (7.5) majorant, recursively: `M_{n+2}(ζ) = Σ_s 2^{-(s+2)} |G_s(u_s)| M_n(u_s mod 3^n)`. -/
noncomputable def pairMaj : (n : ℕ) → ZMod (3 ^ n) → ℝ
  | 0, _ => 1
  | 1, _ => 1
  | n + 2, ζ => ∑' s : ℕ, ((1 : ℝ) / 2) ^ (s + 2) * ‖pairSum (n + 2) s (ζ * twoInv (n + 2) ^ (s + 2))‖ *
      pairMaj n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2))))

/-- `Σ_s (s+1)/2^{s+2} = 1`: the Pascal law `P(b) = (b−1)/2^b`. -/
theorem hasSum_pascal : HasSum (fun s : ℕ => ((1 : ℝ) / 2) ^ (s + 2) * (s + 1)) 1 := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2) (by norm_num)
  have h2 := hasSum_geometric_two
  have := (h1.add h2).mul_left (1 / 4)
  have key : (fun s : ℕ => ((1 : ℝ) / 2) ^ (s + 2) * (s + 1)) =
      fun i : ℕ => 1 / 4 * ((i : ℝ) * (1 / 2) ^ i + (1 / 2) ^ i) := by
    funext s; simp only [pow_add]; ring
  rw [key]
  rwa [show (1 / 4 : ℝ) * (1 / 2 / (1 - 1 / 2) ^ 2 + 2) = 1 by norm_num] at this

theorem summable_pascal : Summable fun s : ℕ => ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) := hasSum_pascal.summable

theorem pairMaj_bounds : ∀ n (ζ : ZMod (3 ^ n)), 0 ≤ pairMaj n ζ ∧ pairMaj n ζ ≤ 1
  | 0, _ => by simp [pairMaj]
  | 1, _ => by simp [pairMaj]
  | n + 2, ζ => by
    have ih := pairMaj_bounds n
    have hle : ∀ s : ℕ, ((1 : ℝ) / 2) ^ (s + 2) * ‖pairSum (n + 2) s (ζ * twoInv (n + 2) ^ (s + 2))‖ *
        pairMaj n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2)))) ≤ ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) := by
      intro s
      calc _ ≤ ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) * 1 := by
            gcongr
            · refine (ih _).1
            · refine norm_pairSum_le _ _ _
            · refine (ih _).2
        _ = _ := mul_one _
    have h0 : ∀ s : ℕ, 0 ≤ ((1 : ℝ) / 2) ^ (s + 2) * ‖pairSum (n + 2) s (ζ * twoInv (n + 2) ^ (s + 2))‖ *
        pairMaj n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2)))) :=
      fun s => mul_nonneg (by positivity) (ih _).1
    refine ⟨tsum_nonneg h0, ?_⟩
    simp only [pairMaj]
    calc _ ≤ ∑' s : ℕ, ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) :=
          Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le h0 hle summable_pascal) summable_pascal
      _ = 1 := hasSum_pascal.tsum_eq

/-- **Tao's (7.5)**: `|χ_n(ζ)| ≤ M_n(ζ)`. -/
theorem norm_chiT_le_pairMaj : ∀ n (ζ : ZMod (3 ^ n)), ‖chiT n ζ‖ ≤ pairMaj n ζ
  | 0, ζ => by simp only [pairMaj]; refine norm_chiT_le _ _
  | 1, ζ => by simp only [pairMaj]; refine norm_chiT_le _ _
  | n + 2, ζ => by
    have ih := norm_chiT_le_pairMaj n
    refine (norm_chiT_pair_le n ζ).trans ?_
    simp only [pairMaj]
    have hle : ∀ s : ℕ, ((1 : ℝ) / 2) ^ (s + 2) * ‖pairSum (n + 2) s (ζ * twoInv (n + 2) ^ (s + 2))‖ *
        pairMaj n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2)))) ≤ ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) := by
      intro s
      calc _ ≤ ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) * 1 := by
            gcongr
            · refine (pairMaj_bounds _ _).1
            · refine norm_pairSum_le _ _ _
            · refine (pairMaj_bounds _ _).2
        _ = _ := mul_one _
    have hle' : ∀ s : ℕ, ((1 : ℝ) / 2) ^ (s + 2) * ‖pairSum (n + 2) s (ζ * twoInv (n + 2) ^ (s + 2))‖ *
        ‖chiT n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2))))‖ ≤ ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) := by
      intro s
      refine le_trans (mul_le_mul_of_nonneg_left (ih _) (by positivity)) (hle s)
    refine Summable.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (ih _) (by positivity))
      (Summable.of_nonneg_of_le (fun s => by positivity) hle' summable_pascal)
      (Summable.of_nonneg_of_le (fun s => mul_nonneg (by positivity) (pairMaj_bounds _ _).1) hle summable_pascal)

/-- **One white `b = 3` point costs a factor**: if the `b = 3` frequency `u_1 = ζ 2^{-3}` is white
(`val(2u_1)/3^{n+2}` more than `ε` from `ℤ`), then `M_{n+2}(ζ) ≤ 1 − ε²/2`. -/
theorem pairMaj_le_of_white {n : ℕ} {ζ : ZMod (3 ^ (n + 2))} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ε < |((2 * (ζ * twoInv (n + 2) ^ 3)).val : ℝ) / 3 ^ (n + 2) -
      round (((2 * (ζ * twoInv (n + 2) ^ 3)).val : ℝ) / 3 ^ (n + 2))|) :
    pairMaj (n + 2) ζ ≤ 1 - ε ^ 2 / 2 := by
  set g : ℕ → ℝ := fun s => ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) - if s = 1 then ε ^ 2 / 2 else 0
  have hg : HasSum g (1 - ε ^ 2 / 2) := hasSum_pascal.sub (hasSum_ite_eq 1 (ε ^ 2 / 2))
  have hle : ∀ s : ℕ, ((1 : ℝ) / 2) ^ (s + 2) * ‖pairSum (n + 2) s (ζ * twoInv (n + 2) ^ (s + 2))‖ *
      pairMaj n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2)))) ≤ g s := by
    intro s
    have hM := pairMaj_bounds n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2))))
    simp only [g]
    split_ifs with hs
    · subst hs
      have hw := norm_pairSum_one_le_of_white hε h
      calc _ ≤ ((1 : ℝ) / 2) ^ (1 + 2) * (2 * (1 - 2 * ε ^ 2)) * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hw (by positivity)) hM.2 hM.1 ?_
            refine mul_nonneg (by positivity) (le_trans (norm_nonneg _) hw)
        _ = _ := by push_cast; ring
    · calc _ ≤ ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) * 1 := by
            gcongr
            · refine hM.1
            · refine norm_pairSum_le _ _ _
            · refine hM.2
        _ = _ := by ring
  have h0 : ∀ s : ℕ, 0 ≤ ((1 : ℝ) / 2) ^ (s + 2) * ‖pairSum (n + 2) s (ζ * twoInv (n + 2) ^ (s + 2))‖ *
      pairMaj n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2)))) :=
    fun s => mul_nonneg (by positivity) (pairMaj_bounds _ _).1
  simp only [pairMaj]
  calc _ ≤ ∑' s, g s := Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le h0 (fun s => (hle s)) hg.summable |>
        fun h => h) hg.summable
    _ = 1 - ε ^ 2 / 2 := hg.tsum_eq

end Riemann.Collatz.Tao
