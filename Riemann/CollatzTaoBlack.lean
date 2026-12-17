import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Tao's Lemma 7.4: black points form separated triangles (`SESSION 464`)

This follows Tao, *Almost all orbits of the Collatz map attain almost bounded values* (arXiv:1909.03562), §7.2.
For a frequency `ξ`, Tao sets `θ(j,l)` to be the signed fractional part of `ξ 3^{2j−2} 2^{−l+1} / 3^n`. A point is
*black* when `|θ| ≤ ε` and *white* otherwise. Lemma 7.2 (`norm_pairSum_one_le_of_white`, `SESSION 463`) says
white points give cancellation.

Lemma 7.4 is deterministic. It uses only the facts `θ(j+1,l) ≡ 9θ(j,l)` and `θ(j,l−1) ≡ 2θ(j,l)` mod `ℤ`, together with
`|θ| ≤ 1/2`. They are abstracted here as `IsPhase`.

* (7.12)–(7.15): `shift_le`, `shift_eq`, `mid_le`.
* Tao's "weakly black" rules (i)–(iii) (`|θ| ≤ 1/100`): `rule_i`, `rule_ii_iii`.
* Claim (*), in Tao's three cases: `claim_star`.
* The corner construction: go up the column to the last black point, then left along the row. Then
  `black_triangle`: a black point lies in a triangle `InTri js ls`. All points of that triangle are black, and points outside it
  within box distance `R` (with `18^R ε ≤ 1/100`) are white. Tao's separation `≥ (1/10) log(1/ε)` comes from
  taking `R ≈ log(1/(100ε))/log 18`.

Not yet done: the instance for Tao's actual `θ`, which is a phase field with `|θ| ≥ 3^{−n}` on `j ≤ n/2`, and the
disjoint-union bookkeeping. Prop 7.3 then needs Tao's Lemma 2.2 (see `LEADS 463`).
-/

namespace Riemann.Collatz.Tao.Black

/-- A phase field: `θ(j,l) ∈ [−1/2, 1/2]` (a signed fractional part), with `θ(j+1,l) ≡ 9θ(j,l)` and
`θ(j,l−1) ≡ 2θ(j,l)` mod `ℤ` (Tao (7.13), (7.14)). -/
structure IsPhase (θ : ℤ → ℤ → ℝ) : Prop where
  half : ∀ j l, |θ j l| ≤ 1 / 2
  step9 : ∀ j l, ∃ k : ℤ, θ (j + 1) l = 9 * θ j l + k
  step2 : ∀ j l, ∃ k : ℤ, θ j (l - 1) = 2 * θ j l + k

theorem abs_le_of_int_shift {t y : ℝ} (ht : |t| ≤ 1 / 2) (h : ∃ k : ℤ, t = y + k) : |t| ≤ |y| := by
  obtain ⟨k, rfl⟩ := h
  by_cases hy : 1 / 2 ≤ |y|
  · linarith
  · push Not at hy
    have hk : |(k : ℝ)| < 1 := by
      calc |(k : ℝ)| = |(y + k) - y| := by ring_nf
        _ ≤ |y + k| + |y| := abs_sub _ _
        _ < 1 := by linarith
    have : k = 0 := by
      have : |k| < 1 := by exact_mod_cast hk
      rw [abs_lt] at this; omega
    subst this; simp

theorem eq_of_small {t y : ℝ} (ht : |t| ≤ 1 / 2) (hy : |y| < 1 / 2) (h : ∃ k : ℤ, t = y + k) : t = y := by
  obtain ⟨k, rfl⟩ := h
  have hk : |(k : ℝ)| < 1 := by
    calc |(k : ℝ)| = |(y + k) - y| := by ring_nf
      _ ≤ |y + k| + |y| := abs_sub _ _
      _ < 1 := by linarith
  have : k = 0 := by
    have : |k| < 1 := by exact_mod_cast hk
    rw [abs_lt] at this; omega
  subst this; simp

variable {θ : ℤ → ℤ → ℝ}

theorem right_le (hθ : IsPhase θ) (j l : ℤ) : |θ (j + 1) l| ≤ 9 * |θ j l| := by
  have := abs_le_of_int_shift (hθ.half (j + 1) l) (hθ.step9 j l)
  rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)] at this

theorem down_le (hθ : IsPhase θ) (j l : ℤ) : |θ j (l - 1)| ≤ 2 * |θ j l| := by
  have := abs_le_of_int_shift (hθ.half j (l - 1)) (hθ.step2 j l)
  rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this

theorem right_eq (hθ : IsPhase θ) {j l : ℤ} (h : 9 * |θ j l| < 1 / 2) : |θ (j + 1) l| = 9 * |θ j l| := by
  have := eq_of_small (hθ.half (j + 1) l) (by rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]) (hθ.step9 j l)
  rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]

theorem down_eq (hθ : IsPhase θ) {j l : ℤ} (h : 2 * |θ j l| < 1 / 2) : |θ j (l - 1)| = 2 * |θ j l| := by
  have := eq_of_small (hθ.half j (l - 1)) (by rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]) (hθ.step2 j l)
  rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- (7.12), as a bound: `|θ(j+a, l−b)| ≤ 9^a 2^b |θ(j,l)|`. -/
theorem shift_le (hθ : IsPhase θ) (j l : ℤ) (a b : ℕ) :
    |θ (j + a) (l - b)| ≤ 9 ^ a * 2 ^ b * |θ j l| := by
  induction a with
  | zero =>
    induction b with
    | zero => simp
    | succ b ih =>
      have := down_le hθ j (l - b)
      push_cast at this ⊢
      rw [show l - (b + 1) = l - b - 1 by ring]
      calc _ ≤ 2 * |θ j (l - b)| := by simpa using this
        _ ≤ 2 * (9 ^ 0 * 2 ^ b * |θ j l|) := by simpa using mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2)
        _ = _ := by ring
  | succ a ih =>
    have := right_le hθ (j + a) (l - b)
    push_cast at this ⊢
    rw [show j + (a + 1) = j + a + 1 by ring]
    calc _ ≤ 9 * |θ (j + a) (l - b)| := this
      _ ≤ 9 * (9 ^ a * 2 ^ b * |θ j l|) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by ring

/-- (7.15): `|θ(j,l)| ≤ |θ(j+1,l)| + 4|θ(j,l−1)|`. -/
theorem mid_le (hθ : IsPhase θ) (j l : ℤ) : |θ j l| ≤ |θ (j + 1) l| + 4 * |θ j (l - 1)| := by
  obtain ⟨k1, h1⟩ := hθ.step9 j l
  obtain ⟨k2, h2⟩ := hθ.step2 j l
  have := abs_le_of_int_shift (hθ.half j l) (t := θ j l) (y := θ (j + 1) l - 4 * θ j (l - 1)) ⟨4 * k2 - k1, by
    rw [h1, h2]; push_cast; ring⟩
  calc |θ j l| ≤ |θ (j + 1) l - 4 * θ j (l - 1)| := this
    _ ≤ |θ (j + 1) l| + |4 * θ j (l - 1)| := abs_sub _ _
    _ = _ := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]

/-! ### Tao's rules (i)–(iii); "weakly black" is `|θ| ≤ 1/100` -/

/-- Rule (i): a weakly black point next to a black point, to its right or below it, is black. -/
theorem rule_i (hθ : IsPhase θ) {ε : ℝ} {j l : ℤ} (hw : |θ j l| ≤ 1 / 100)
    (hb : |θ (j + 1) l| ≤ ε ∨ |θ j (l - 1)| ≤ ε) : |θ j l| ≤ ε := by
  rcases hb with hb | hb
  · have := right_eq hθ (j := j) (l := l) (by linarith)
    linarith [abs_nonneg (θ j l)]
  · have := down_eq hθ (j := j) (l := l) (by linarith)
    linarith [abs_nonneg (θ j l)]

/-- Rules (ii) and (iii): a point is weakly black when the point below it is weakly black, and so is the point to its right
(rule ii) or to its left (rule iii). -/
theorem rule_ii_iii (hθ : IsPhase θ) {j l : ℤ}
    (h1 : |θ (j + 1) l| ≤ 1 / 100 ∨ |θ (j - 1) l| ≤ 1 / 100) (h2 : |θ j (l - 1)| ≤ 1 / 100) :
    |θ j l| ≤ 1 / 100 := by
  rcases h1 with h1 | h1
  · have hm := mid_le hθ j l
    have := right_eq hθ (j := j) (l := l) (by linarith)
    linarith [abs_nonneg (θ j l)]
  · have hr := right_le hθ (j - 1) l
    rw [sub_add_cancel] at hr
    have := down_eq hθ (j := j) (l := l) (by linarith)
    linarith [abs_nonneg (θ j l)]

/-- (7.18) with equality: below `1/2`, no wrap-around occurs and the shift multiplies `|θ|` by `9^a 2^b`. -/
theorem shift_eq (hθ : IsPhase θ) (j l : ℤ) (a b : ℕ) (h : 9 ^ a * 2 ^ b * |θ j l| < 1 / 2) :
    |θ (j + a) (l - b)| = 9 ^ a * 2 ^ b * |θ j l| := by
  have hθ0 := abs_nonneg (θ j l)
  induction a with
  | zero =>
    induction b with
    | zero => simp
    | succ b ih =>
      have hb : (9 : ℝ) ^ 0 * 2 ^ b * |θ j l| < 1 / 2 := by
        calc _ ≤ (9 : ℝ) ^ 0 * 2 ^ (b + 1) * |θ j l| := by
              gcongr; norm_num; omega
          _ < 1 / 2 := h
      have ihb := ih hb
      push_cast at ihb ⊢
      rw [show l - (b + 1) = l - b - 1 by ring, down_eq hθ (by rw [ihb]; simpa [pow_succ] using
        (show (2 : ℝ) * (9 ^ 0 * 2 ^ b * |θ j l|) < 1 / 2 by simpa [pow_succ, mul_comm, mul_assoc, mul_left_comm] using h)),
        ihb]
      ring
  | succ a ih =>
    have ha : (9 : ℝ) ^ a * 2 ^ b * |θ j l| < 1 / 2 := by
      calc _ ≤ (9 : ℝ) ^ (a + 1) * 2 ^ b * |θ j l| := by gcongr; norm_num; omega
        _ < 1 / 2 := h
    have iha := ih ha
    push_cast at iha ⊢
    rw [show j + (a + 1) = j + a + 1 by ring, right_eq hθ (by rw [iha]; calc 9 * (9 ^ a * 2 ^ b * |θ j l|) = 9 ^ (a + 1) * 2 ^ b * |θ j l| := by ring
        _ < 1 / 2 := h), iha]
    ring

theorem shiftZ_le (hθ : IsPhase θ) (j l a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |θ (j + a) (l - b)| ≤ (9 : ℝ) ^ a * (2 : ℝ) ^ b * |θ j l| := by
  obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hb
  simp only [zpow_natCast]; refine shift_le hθ j l a' b'

theorem shiftZ_eq (hθ : IsPhase θ) (j l a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (9 : ℝ) ^ a * (2 : ℝ) ^ b * |θ j l| < 1 / 2) :
    |θ (j + a) (l - b)| = (9 : ℝ) ^ a * (2 : ℝ) ^ b * |θ j l| := by
  obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hb
  simp only [zpow_natCast] at h ⊢; refine shift_eq hθ j l a' b' h


/-! ### Triangles and Claim (*) -/

/-- The triangle with top-left corner `(js, ls)` and corner value `t`, in multiplicative form:
`j ≥ js`, `l ≤ ls`, `9^{j−js} 2^{ls−l} t ≤ ε`. This is (7.11) with `s = log(ε/t)`. -/
def InTri (js ls : ℤ) (t ε : ℝ) (q : ℤ × ℤ) : Prop :=
  js ≤ q.1 ∧ q.2 ≤ ls ∧ (9 : ℝ) ^ (q.1 - js) * (2 : ℝ) ^ (ls - q.2) * t ≤ ε

theorem zpow9_mono {x y : ℤ} (h : x ≤ y) : (9 : ℝ) ^ x ≤ (9 : ℝ) ^ y := zpow_le_zpow_right₀ (by norm_num) h
theorem zpow2_mono {x y : ℤ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y := zpow_le_zpow_right₀ (by norm_num) h

theorem eighteen_pow (R : ℕ) : (9 : ℝ) ^ (R : ℤ) * (2 : ℝ) ^ (R : ℤ) = 18 ^ R := by
  simp only [zpow_natCast]; rw [← mul_pow]; norm_num

/-- **Claim (*) of Lemma 7.4.** Let `(js, ls)` be a black corner obtained from a black point in column `j`: the row
`[js, j] × {ls}` is black, `(j, ls+1)` is white, and `js = 1` or `(js−1, ls)` is white. Then a point `q` with `q.1 ≥ 1`
outside the triangle, within box distance `R` of it, is white. The hypothesis is `18^R ε ≤ 1/100`. -/
theorem claim_star (hθ : IsPhase θ) {ε : ℝ} {R : ℕ} (hε : 0 < ε) (hR : (18 : ℝ) ^ R * ε ≤ 1 / 100)
    {js ls j : ℤ} (hjs : js ≤ j) (hc : |θ js ls| ≤ ε)
    (hrow : ∀ j'', js ≤ j'' → j'' ≤ j → |θ j'' ls| ≤ ε)
    (htop : ε < |θ j (ls + 1)|) (hleft : js = 1 ∨ ε < |θ (js - 1) ls|)
    {q : ℤ × ℤ} (hq1 : 1 ≤ q.1) (hout : ¬ InTri js ls |θ js ls| ε q)
    {q0 : ℤ × ℤ} (hq0 : InTri js ls |θ js ls| ε q0) (hd1 : |q.1 - q0.1| ≤ R) (hd2 : |q.2 - q0.2| ≤ R) :
    ε < |θ q.1 q.2| := by
  obtain ⟨j', l'⟩ := q
  obtain ⟨j0, l0⟩ := q0
  simp only at hq1 hd1 hd2 ⊢
  obtain ⟨h0j, h0l, h0⟩ := hq0
  simp only at h0j h0l h0
  set t := |θ js ls| with ht
  have ht0 : 0 ≤ t := abs_nonneg _
  rw [abs_le] at hd1 hd2
  obtain ⟨hd1a, hd1b⟩ := hd1
  obtain ⟨hd2a, hd2b⟩ := hd2
  have h18 : (9 : ℝ) ^ (R : ℤ) * (2 : ℝ) ^ (R : ℤ) = 18 ^ R := eighteen_pow R
  have h9R : (9 : ℝ) ^ (R : ℤ) * ε ≤ 1 / 100 := by
    have : (2 : ℝ) ^ (R : ℤ) ≥ 1 := one_le_zpow₀ (by norm_num) (by positivity)
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 9) (R : ℤ)]
  have h2R : (2 : ℝ) ^ (R : ℤ) * ε ≤ 1 / 100 := by
    have : (9 : ℝ) ^ (R : ℤ) ≥ 1 := one_le_zpow₀ (by norm_num) (by positivity)
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (R : ℤ)]
  have hA : (9 : ℝ) ^ (j0 - js) * t ≤ ε := by
    have : (2 : ℝ) ^ (ls - l0) ≥ 1 := one_le_zpow₀ (by norm_num) (by omega)
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 9) (j0 - js)]
  have hB : (2 : ℝ) ^ (ls - l0) * t ≤ ε := by
    have : (9 : ℝ) ^ (j0 - js) ≥ 1 := one_le_zpow₀ (by norm_num) (by omega)
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (ls - l0)]
  have hw : ε ≤ 1 / 100 := by
    have : (18 : ℝ) ^ R ≥ 1 := one_le_pow₀ (by norm_num)
    nlinarith
  rcases le_or_gt js j' with hj' | hj'
  · rcases le_or_gt l' ls with hl' | hl'
    · -- Case 1
      have hP : (9 : ℝ) ^ (j' - js) * (2 : ℝ) ^ (ls - l') * t ≤ 1 / 100 := by
        calc _ ≤ (9 : ℝ) ^ ((j0 - js) + R) * (2 : ℝ) ^ ((ls - l0) + R) * t := by
              gcongr <;> first | omega | norm_num
          _ = ((9 : ℝ) ^ (R : ℤ) * (2 : ℝ) ^ (R : ℤ)) * ((9 : ℝ) ^ (j0 - js) * (2 : ℝ) ^ (ls - l0) * t) := by
              rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]; ring
          _ ≤ 18 ^ R * ε := by rw [h18]; gcongr
          _ ≤ 1 / 100 := hR
      have he := shiftZ_eq hθ js ls (j' - js) (ls - l') (by omega) (by omega) (by linarith)
      rw [show js + (j' - js) = j' by ring, show ls - (ls - l') = l' by ring] at he
      rw [he]
      by_contra hcon
      push Not at hcon
      refine hout ⟨hj', hl', hcon⟩
    · -- Case 2
      by_contra hcon
      push Not at hcon
      have hm : |θ j' (ls + 1)| ≤ 1 / 100 := by
        have := shiftZ_le hθ j' l' 0 (l' - (ls + 1)) le_rfl (by omega)
        rw [add_zero, show l' - (l' - (ls + 1)) = ls + 1 by ring, zpow_zero, one_mul] at this
        calc _ ≤ (2 : ℝ) ^ (l' - (ls + 1)) * |θ j' l'| := this
          _ ≤ (2 : ℝ) ^ (R : ℤ) * ε := by
              gcongr <;> first | omega | norm_num
          _ ≤ 1 / 100 := h2R
      -- the row `ls` is weakly black on `[js, j' − 1]`
      have hrowW : ∀ n : ℤ, js ≤ n → n ≤ j' - 1 → |θ n ls| ≤ 1 / 100 := by
        intro n hn1 hn2
        have := shiftZ_le hθ js ls (n - js) 0 (by omega) le_rfl
        rw [show js + (n - js) = n by ring, sub_zero, zpow_zero, mul_one] at this
        calc _ ≤ (9 : ℝ) ^ (n - js) * t := this
          _ ≤ (9 : ℝ) ^ ((j0 - js) + R) * t := by gcongr <;> first | omega | norm_num
          _ = (9 : ℝ) ^ (R : ℤ) * ((9 : ℝ) ^ (j0 - js) * t) := by rw [zpow_add₀ (by norm_num)]; ring
          _ ≤ (9 : ℝ) ^ (R : ℤ) * ε := by gcongr
          _ ≤ 1 / 100 := h9R
      have hjtop : |θ j (ls + 1)| ≤ 1 / 100 := by
        rcases le_or_gt j j' with hjj | hjj
        · -- move left from `j'` to `j` by rule (ii)
          have key : ∀ n : ℤ, n ≤ j' → j ≤ n → |θ n (ls + 1)| ≤ 1 / 100 := by
            intro n hn
            induction n, hn using Int.leInductionDown with
            | base => intro _; refine hm
            | pred n hn ih =>
              intro hjn
              have h1 := ih (by omega)
              have h2 := hrowW (n - 1) (by omega) (by omega)
              have := rule_ii_iii hθ (j := n - 1) (l := ls + 1) (Or.inl (by rwa [sub_add_cancel]))
                (by rwa [add_sub_cancel_right])
              refine this
          refine key j hjj le_rfl
        · -- move right from `j'` to `j` by rule (iii)
          have key : ∀ n : ℤ, j' ≤ n → n ≤ j → |θ n (ls + 1)| ≤ 1 / 100 := by
            intro n hn
            induction n, hn using Int.leInduction with
            | base => intro _; refine hm
            | succ n hn ih =>
              intro hnj
              have h1 := ih (by omega)
              have h2 : |θ (n + 1) ls| ≤ 1 / 100 := (hrow (n + 1) (by omega) hnj).trans hw
              refine rule_ii_iii hθ (j := n + 1) (l := ls + 1) (Or.inr (by rwa [add_sub_cancel_right]))
                (by rwa [add_sub_cancel_right])
          refine key j hjj.le le_rfl
      have := rule_i hθ (j := j) (l := ls + 1) hjtop (Or.inr (by simpa using hrow j hjs le_rfl))
      linarith
  · -- Case 3
    have hjs1 : js ≠ 1 := by omega
    have hleft' : ε < |θ (js - 1) ls| := hleft.resolve_left hjs1
    by_contra hcon
    push Not at hcon
    have hc3 : |θ (js - 1) l'| ≤ (9 : ℝ) ^ (R : ℤ) * ε := by
      have := shiftZ_le hθ j' l' (js - 1 - j') 0 (by omega) le_rfl
      rw [show j' + (js - 1 - j') = js - 1 by ring, sub_zero, zpow_zero, mul_one] at this
      calc _ ≤ (9 : ℝ) ^ (js - 1 - j') * |θ j' l'| := this
        _ ≤ (9 : ℝ) ^ (R : ℤ) * ε := by
            gcongr <;> first | omega | norm_num
    have hcorner : |θ (js - 1) ls| ≤ 1 / 100 := by
      rcases le_or_gt ls l' with hll | hll
      · have := shiftZ_le hθ (js - 1) l' 0 (l' - ls) le_rfl (by omega)
        rw [add_zero, show l' - (l' - ls) = ls by ring, zpow_zero, one_mul] at this
        calc _ ≤ (2 : ℝ) ^ (l' - ls) * |θ (js - 1) l'| := this
          _ ≤ (2 : ℝ) ^ (R : ℤ) * ((9 : ℝ) ^ (R : ℤ) * ε) := by
              gcongr <;> first | omega | norm_num
          _ = 18 ^ R * ε := by rw [← h18]; ring
          _ ≤ 1 / 100 := hR
      · have key : ∀ n : ℤ, l' ≤ n → n ≤ ls → |θ (js - 1) n| ≤ 1 / 100 := by
          intro n hn
          induction n, hn using Int.leInduction with
          | base => intro _; refine hc3.trans h9R
          | succ n hn ih =>
            intro hnl
            have h1 := ih (by omega)
            have h2 : |θ js (n + 1)| ≤ 1 / 100 := by
              have := shiftZ_le hθ js ls 0 (ls - (n + 1)) le_rfl (by omega)
              rw [add_zero, show ls - (ls - (n + 1)) = n + 1 by ring, zpow_zero, one_mul] at this
              calc _ ≤ (2 : ℝ) ^ (ls - (n + 1)) * t := this
                _ ≤ (2 : ℝ) ^ ((ls - l0) + R) * t := by gcongr <;> first | omega | norm_num
                _ = (2 : ℝ) ^ (R : ℤ) * ((2 : ℝ) ^ (ls - l0) * t) := by rw [zpow_add₀ (by norm_num)]; ring
                _ ≤ (2 : ℝ) ^ (R : ℤ) * ε := by gcongr
                _ ≤ 1 / 100 := h2R
            refine rule_ii_iii hθ (j := js - 1) (l := n + 1) (Or.inl (by rwa [sub_add_cancel])) (by rwa [add_sub_cancel_right])
        refine key ls hll.le le_rfl
    have := rule_i hθ (j := js - 1) (l := ls) hcorner (Or.inl (by simpa using hc))
    linarith


/-- Points of the triangle are black: `|θ| ≤ 9^a 2^b t ≤ ε`. -/
theorem black_of_inTri (hθ : IsPhase θ) {js ls : ℤ} {ε : ℝ} {q : ℤ × ℤ} (hq : InTri js ls |θ js ls| ε q) :
    |θ q.1 q.2| ≤ ε := by
  obtain ⟨h1, h2, h3⟩ := hq
  have := shiftZ_le hθ js ls (q.1 - js) (ls - q.2) (by omega) (by omega)
  rw [show js + (q.1 - js) = q.1 by ring, show ls - (ls - q.2) = q.2 by ring] at this
  linarith

/-- Going up a black column multiplies by `2` exactly: `|θ(j,l)| = 2^m |θ(j,l+m)|`. -/
theorem column_eq (hθ : IsPhase θ) {ε : ℝ} (hε : ε ≤ 1 / 100) {j l : ℤ} :
    ∀ m : ℕ, (∀ k ≤ m, |θ j (l + k)| ≤ ε) → |θ j l| = 2 ^ m * |θ j (l + m)|
  | 0, _ => by simp
  | m + 1, h => by
    have ih := column_eq hθ hε (m := m) fun k hk => h k (by omega)
    have hb := h (m + 1) le_rfl
    have := down_eq hθ (j := j) (l := l + (m + 1 : ℕ)) (by linarith [abs_nonneg (θ j (l + (m + 1 : ℕ)))])
    rw [show l + ((m + 1 : ℕ) : ℤ) - 1 = l + (m : ℤ) by push_cast; ring] at this
    rw [ih, this]; ring

/-- **Lemma 7.4, for one black point.** Let `θ` be a phase field with `|θ| ≥ δ > 0` on the strip `1 ≤ j ≤ J`. Let `(j,l)` be a
black point of the strip (`|θ| ≤ ε`), with `18^R ε ≤ 1/100` and `R ≥ 1`. Then there is a corner `(js, ls)`
such that `(j,l)` lies in the triangle `Δ` with that corner. Every point of `Δ` is black. Every point with `q.1 ≥ 1` outside `Δ`
within box distance `R` of `Δ` are white. -/
theorem black_triangle (hθ : IsPhase θ) {ε δ : ℝ} {R : ℕ} {J : ℤ} (hε : 0 < ε)
    (hR : (18 : ℝ) ^ R * ε ≤ 1 / 100) (hR1 : 1 ≤ R) (hδ : 0 < δ)
    (hmin : ∀ j l, 1 ≤ j → j ≤ J → δ ≤ |θ j l|) {j l : ℤ} (hj1 : 1 ≤ j) (hjJ : j ≤ J)
    (hb : |θ j l| ≤ ε) :
    ∃ js ls : ℤ, 1 ≤ js ∧ js ≤ j ∧ l ≤ ls ∧ InTri js ls |θ js ls| ε (j, l) ∧
      (∀ q, InTri js ls |θ js ls| ε q → |θ q.1 q.2| ≤ ε) ∧
      (∀ q : ℤ × ℤ, 1 ≤ q.1 → ¬ InTri js ls |θ js ls| ε q →
        (∃ q0, InTri js ls |θ js ls| ε q0 ∧ |q.1 - q0.1| ≤ R ∧ |q.2 - q0.2| ≤ R) → ε < |θ q.1 q.2|) := by
  classical
  have hw : ε ≤ 1 / 100 := by
    have : (18 : ℝ) ^ R ≥ 1 := one_le_pow₀ (by norm_num)
    nlinarith
  -- Step A: go up.
  have hexA : ∃ m : ℕ, ¬ |θ j (l + (m + 1 : ℕ))| ≤ ε := by
    by_contra hall
    push Not at hall
    have hcol : ∀ m : ℕ, |θ j l| = 2 ^ m * |θ j (l + m)| := fun m =>
      column_eq hθ hw m fun k hk => by
        rcases k with _ | k
        · simpa using hb
        · refine hall k
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (ε / δ) (by norm_num : (1 : ℝ) < 2)
    have h1 := hcol m
    have h2 := hmin j (l + m) hj1 hjJ
    have : (2 : ℝ) ^ m * δ ≤ ε := by
      calc _ ≤ 2 ^ m * |θ j (l + m)| := by gcongr
        _ = |θ j l| := h1.symm
        _ ≤ ε := hb
    rw [div_lt_iff₀ hδ] at hm
    linarith
  obtain ⟨mA, hspecA, hminA⟩ : ∃ m : ℕ, ¬ |θ j (l + (m + 1 : ℕ))| ≤ ε ∧
      ∀ k < m, ¬ ¬ |θ j (l + (k + 1 : ℕ))| ≤ ε :=
    ⟨Nat.find hexA, Nat.find_spec hexA, fun k hk => Nat.find_min hexA hk⟩
  have hwhiteA : ε < |θ j (l + (mA + 1 : ℕ))| := by push Not at hspecA; refine hspecA
  have hcolA : ∀ k ≤ mA, |θ j (l + k)| ≤ ε := by
    intro k hk
    rcases k with _ | k
    · simpa using hb
    · have := hminA k (by omega)
      push Not at this; refine this
  set ls := l + mA with hls
  -- Step B: go left along row `ls`.
  have hexB : ∃ k : ℕ, j - k = 1 ∨ ¬ |θ (j - k - 1) ls| ≤ ε := by
    refine ⟨(j - 1).toNat, Or.inl ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]; ring
  obtain ⟨kB, hspecB, hminB⟩ : ∃ k : ℕ, (j - k = 1 ∨ ¬ |θ (j - k - 1) ls| ≤ ε) ∧
      ∀ i < k, ¬ (j - i = 1 ∨ ¬ |θ (j - i - 1) ls| ≤ ε) :=
    ⟨Nat.find hexB, Nat.find_spec hexB, fun k hk => Nat.find_min hexB hk⟩
  have hrowB : ∀ i ≤ kB, |θ (j - i) ls| ≤ ε := by
    intro i hi
    induction i with
    | zero => simpa [hls] using hcolA mA le_rfl
    | succ i ih =>
      have hprev := ih (by omega)
      have := hminB i (by omega)
      push Not at this
      rw [show j - ((i + 1 : ℕ) : ℤ) = j - i - 1 by push_cast; ring]
      refine this.2
  have hjsB : 1 ≤ j - kB := by
    by_contra hlt
    push Not at hlt
    -- some `i < kB` has `j - i = 1`
    have hi : ((j - 1).toNat) < kB := by
      have : (0 : ℤ) ≤ j - 1 := by omega
      have := Int.toNat_of_nonneg this
      omega
    have := hminB _ hi
    push Not at this
    refine this.1 (by rw [Int.toNat_of_nonneg (by omega)]; ring)
  set js := j - kB with hjs
  have hleft : js = 1 ∨ ε < |θ (js - 1) ls| := by
    rcases hspecB with h | h
    · left; refine h
    · right; push Not at h; refine h
  have hrow : ∀ j'', js ≤ j'' → j'' ≤ j → |θ j'' ls| ≤ ε := by
    intro j'' h1 h2
    have := hrowB (j - j'').toNat (by omega)
    rwa [Int.toNat_of_nonneg (by omega), show j - (j - j'') = j'' by ring] at this
  have hc : |θ js ls| ≤ ε := hrow js le_rfl (by omega)
  have htop : ε < |θ j (ls + 1)| := by
    have := hwhiteA; rwa [show l + ((mA + 1 : ℕ) : ℤ) = ls + 1 by rw [hls]; push_cast; ring] at this
  have hstar := fun q hq1 hout q0 hq0 hd1 hd2 =>
    claim_star hθ (q := q) (q0 := q0) hε hR (show js ≤ j by omega) hc hrow htop hleft hq1 hout hq0 hd1 hd2
  -- Step C: `(j, l)` lies in the triangle.
  have hcorner : InTri js ls |θ js ls| ε (js, ls) := ⟨le_rfl, le_rfl, by simpa using hc⟩
  have hrowT : ∀ i : ℕ, js + i ≤ j → InTri js ls |θ js ls| ε (js + i, ls) := by
    intro i
    induction i with
    | zero => intro _; simpa using hcorner
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      by_contra hout
      have := hstar (js + (i + 1 : ℕ), ls) (by simp only; omega) hout (js + i, ls) hprev
        (by simp only; push_cast; rw [abs_le]; constructor <;> omega)
        (by simp only; rw [sub_self, abs_zero]; positivity)
      have hbl := hrow (js + (i + 1 : ℕ)) (by omega) hi
      simp only at this
      linarith
  have hjT : InTri js ls |θ js ls| ε (j, ls) := by
    have := hrowT (j - js).toNat (by omega)
    rwa [Int.toNat_of_nonneg (by omega), show js + (j - js) = j by ring] at this
  have hcolT : ∀ k : ℕ, k ≤ mA → InTri js ls |θ js ls| ε (j, ls - k) := by
    intro k
    induction k with
    | zero => intro _; simpa using hjT
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      by_contra hout
      have := hstar (j, ls - (k + 1 : ℕ)) (by simp only; omega) hout (j, ls - k) hprev
        (by simp only; rw [sub_self, abs_zero]; positivity)
        (by simp only; push_cast; rw [abs_le]; constructor <;> omega)
      have hbl := hcolA (mA - (k + 1)) (by omega)
      rw [show l + ((mA - (k + 1) : ℕ) : ℤ) = ls - ((k + 1 : ℕ) : ℤ) by rw [hls]; push_cast [Nat.cast_sub (show k + 1 ≤ mA by omega)]; ring] at hbl
      simp only at this
      linarith
  have hlT : InTri js ls |θ js ls| ε (j, l) := by
    have := hcolT mA le_rfl
    rwa [show ls - (mA : ℤ) = l by rw [hls]; ring] at this
  refine ⟨js, ls, by omega, by omega, by omega, hlT, fun q hq => black_of_inTri hθ hq, ?_⟩
  rintro q hq1 hout ⟨q0, hq0, hd1, hd2⟩
  refine hstar q hq1 hout q0 hq0 hd1 hd2

end Riemann.Collatz.Tao.Black
