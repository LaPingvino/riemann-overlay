import Riemann.CollatzTao
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Round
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

`465`: the field is restricted to `j ≥ 1`, because dividing by `9` mod `ℤ` is not well defined. Tao's own `θ` is the instance:
`taoθ_isPhase`. Its floor `|θ| ≥ 3^{−n}` holds for `3 ∤ ξ` and `2(j−1) < n` (`taoθ_ge`). Together they give **`tao_black_triangle`**.
`466`: `pairQ`, Tao's `Q` as a recursion on frequencies, with **`pairMaj_le_pairQ`**. **`sfr_red_red`**: reducing `ℤ/3^{n+2} → ℤ/3^n`
keeps the phase of `9y`, which is where Tao's `3^{2j−2}` comes from. `white_iff_taoθ` puts the top white test at grid point `(1, 3)`.
`467`: **`taoθ_red2`** (one pair step with `b` moves `(j,l)` to `(j+1, l+b)`), the grid recursion `QG` (Tao's (7.35)),
**`pairQ_eq_QG`**, and **`norm_chiT_le_QG`**: `|χ_n(ζ)| ≤ QG ε (taoθ n ζ) (n/2) 1 3`.
Not yet done: the disjoint-union bookkeeping. Prop 7.3 then needs Tao's Lemma 2.2 (see `LEADS 463`).
`489`: `nine_pow_le_two_pow`, `window_near_tri`, `tao_window_white` (Case 2's white window next to each triangle).
`496`: **`taoθ_ge_pow`** (the sharper floor `|θ(j,l)| ≥ 9^{j−1}/3^n`), `depth_of_pow_le` (from `9^{100} ≤ 2^{317}`), and **`tao_tri_depth`**:
a point `(j,l)` in a triangle with top row `ls` has `100 (ls − l) ≤ 317 (⌈n/2⌉ + 1 − j)`. This is Tao's (7.52) with `317/100 ≥ log 9/log 2`.
`501`: `InTri_mono`, `seg_propagate`, **`tri_subset`**, `InTri_corner`, and **`tri_unique`**: two all-black triangles with white points just
outside them (`R ≥ 1`), corners at `j ≥ 1`, that share a point have the same corner. This is Tao's "`Δ` and `Δ'` intersect forces `Δ = Δ'`".
It applies to `tao_black_triangle`'s output.
`506`: `two_zpow_le_nine_zpow`, `row_top_mem`, **`tri_land_corner`** (a point of `Δ'` just above `Δ`'s top, reached `≈ s/4` steps after a
point of `Δ`, is within `l₁ − ls` of `Δ'`'s corner time, and `Δ'`'s lower tip lies above `ls`), `tip_low`, `tip_height`, and **`tri_corner_sep`**
(corner times of such triangles are `x`-separated, where `9^x ≤ 2^{h−a}`). These are the deterministic steps of Tao's Lemma 7.10, stated
over any family of triangles with the same-corner property of `tri_unique`.
`509`: `SameCorner` (a triangle family whose members share a point only if they have the same corner), `BigNear` (size `≥ s'`, lower tip in
`(ls, ls+a]`), **`land_near_corner`** (landing just above `Δ`'s top in a member of size `≥ s'` puts the time within `a` after its corner time, and
the member is `BigNear`), **`corner_times_sep`** (corner times of `BigNear` members are `x`-separated), `BlackTris`, and **`sameCorner_blackTris`**
(Tao's black triangles with white near-outsides form a `SameCorner` family, via `tri_unique`).
-/

namespace Riemann.Collatz.Tao.Black

/-- A phase field: `θ(j,l) ∈ [−1/2, 1/2]` (a signed fractional part), with `θ(j+1,l) ≡ 9θ(j,l)` and
`θ(j,l−1) ≡ 2θ(j,l)` mod `ℤ` for `j ≥ 1` (Tao (7.13), (7.14)). -/
structure IsPhase (θ : ℤ → ℤ → ℝ) : Prop where
  half : ∀ j l, |θ j l| ≤ 1 / 2
  step9 : ∀ j l, 1 ≤ j → ∃ k : ℤ, θ (j + 1) l = 9 * θ j l + k
  step2 : ∀ j l, 1 ≤ j → ∃ k : ℤ, θ j (l - 1) = 2 * θ j l + k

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

theorem right_le (hθ : IsPhase θ) (j l : ℤ) (hj : 1 ≤ j) : |θ (j + 1) l| ≤ 9 * |θ j l| := by
  have := abs_le_of_int_shift (hθ.half (j + 1) l) (hθ.step9 j l hj)
  rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)] at this

theorem down_le (hθ : IsPhase θ) (j l : ℤ) (hj : 1 ≤ j) : |θ j (l - 1)| ≤ 2 * |θ j l| := by
  have := abs_le_of_int_shift (hθ.half j (l - 1)) (hθ.step2 j l hj)
  rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this

theorem right_eq (hθ : IsPhase θ) {j l : ℤ} (hj : 1 ≤ j) (h : 9 * |θ j l| < 1 / 2) : |θ (j + 1) l| = 9 * |θ j l| := by
  have := eq_of_small (hθ.half (j + 1) l) (by rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]) (hθ.step9 j l hj)
  rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]

theorem down_eq (hθ : IsPhase θ) {j l : ℤ} (hj : 1 ≤ j) (h : 2 * |θ j l| < 1 / 2) : |θ j (l - 1)| = 2 * |θ j l| := by
  have := eq_of_small (hθ.half j (l - 1)) (by rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]) (hθ.step2 j l hj)
  rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- (7.12), as a bound: `|θ(j+a, l−b)| ≤ 9^a 2^b |θ(j,l)|`. -/
theorem shift_le (hθ : IsPhase θ) (j l : ℤ) (hj : 1 ≤ j) (a b : ℕ) :
    |θ (j + a) (l - b)| ≤ 9 ^ a * 2 ^ b * |θ j l| := by
  induction a with
  | zero =>
    induction b with
    | zero => simp
    | succ b ih =>
      have := down_le hθ j (l - b) hj
      push_cast at this ⊢
      rw [show l - (b + 1) = l - b - 1 by ring]
      calc _ ≤ 2 * |θ j (l - b)| := by simpa using this
        _ ≤ 2 * (9 ^ 0 * 2 ^ b * |θ j l|) := by simpa using mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2)
        _ = _ := by ring
  | succ a ih =>
    have := right_le hθ (j + a) (l - b) (by omega)
    push_cast at this ⊢
    rw [show j + (a + 1) = j + a + 1 by ring]
    calc _ ≤ 9 * |θ (j + a) (l - b)| := this
      _ ≤ 9 * (9 ^ a * 2 ^ b * |θ j l|) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by ring

/-- (7.15): `|θ(j,l)| ≤ |θ(j+1,l)| + 4|θ(j,l−1)|`. -/
theorem mid_le (hθ : IsPhase θ) (j l : ℤ) (hj : 1 ≤ j) : |θ j l| ≤ |θ (j + 1) l| + 4 * |θ j (l - 1)| := by
  obtain ⟨k1, h1⟩ := hθ.step9 j l hj
  obtain ⟨k2, h2⟩ := hθ.step2 j l hj
  have := abs_le_of_int_shift (hθ.half j l) (t := θ j l) (y := θ (j + 1) l - 4 * θ j (l - 1)) ⟨4 * k2 - k1, by
    rw [h1, h2]; push_cast; ring⟩
  calc |θ j l| ≤ |θ (j + 1) l - 4 * θ j (l - 1)| := this
    _ ≤ |θ (j + 1) l| + |4 * θ j (l - 1)| := abs_sub _ _
    _ = _ := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]

/-! ### Tao's rules (i)–(iii); "weakly black" is `|θ| ≤ 1/100` -/

/-- Rule (i): a weakly black point next to a black point, to its right or below it, is black. -/
theorem rule_i (hθ : IsPhase θ) {ε : ℝ} {j l : ℤ} (hj : 1 ≤ j) (hw : |θ j l| ≤ 1 / 100)
    (hb : |θ (j + 1) l| ≤ ε ∨ |θ j (l - 1)| ≤ ε) : |θ j l| ≤ ε := by
  rcases hb with hb | hb
  · have := right_eq hθ (j := j) (l := l) hj (by linarith)
    linarith [abs_nonneg (θ j l)]
  · have := down_eq hθ (j := j) (l := l) hj (by linarith)
    linarith [abs_nonneg (θ j l)]

/-- Rules (ii) and (iii): a point is weakly black when the point below it is weakly black, and so is the point to its right
(rule ii) or to its left (rule iii). -/
theorem rule_ii_iii (hθ : IsPhase θ) {j l : ℤ} (hj : 1 ≤ j)
    (h1 : |θ (j + 1) l| ≤ 1 / 100 ∨ (2 ≤ j ∧ |θ (j - 1) l| ≤ 1 / 100)) (h2 : |θ j (l - 1)| ≤ 1 / 100) :
    |θ j l| ≤ 1 / 100 := by
  rcases h1 with h1 | h1
  · have hm := mid_le hθ j l hj
    have := right_eq hθ (j := j) (l := l) hj (by linarith)
    linarith [abs_nonneg (θ j l)]
  · obtain ⟨hj2, h1⟩ := h1
    have hr := right_le hθ (j - 1) l (by omega)
    rw [sub_add_cancel] at hr
    have := down_eq hθ (j := j) (l := l) hj (by linarith)
    linarith [abs_nonneg (θ j l)]

/-- (7.18) with equality: below `1/2`, no wrap-around occurs and the shift multiplies `|θ|` by `9^a 2^b`. -/
theorem shift_eq (hθ : IsPhase θ) (j l : ℤ) (hj : 1 ≤ j) (a b : ℕ) (h : 9 ^ a * 2 ^ b * |θ j l| < 1 / 2) :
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
      rw [show l - (b + 1) = l - b - 1 by ring, down_eq hθ (by omega) (by rw [ihb]; simpa [pow_succ] using
        (show (2 : ℝ) * (9 ^ 0 * 2 ^ b * |θ j l|) < 1 / 2 by simpa [pow_succ, mul_comm, mul_assoc, mul_left_comm] using h)),
        ihb]
      ring
  | succ a ih =>
    have ha : (9 : ℝ) ^ a * 2 ^ b * |θ j l| < 1 / 2 := by
      calc _ ≤ (9 : ℝ) ^ (a + 1) * 2 ^ b * |θ j l| := by gcongr; norm_num; omega
        _ < 1 / 2 := h
    have iha := ih ha
    push_cast at iha ⊢
    rw [show j + (a + 1) = j + a + 1 by ring, right_eq hθ (by omega) (by rw [iha]; calc 9 * (9 ^ a * 2 ^ b * |θ j l|) = 9 ^ (a + 1) * 2 ^ b * |θ j l| := by ring
        _ < 1 / 2 := h), iha]
    ring

theorem shiftZ_le (hθ : IsPhase θ) (j l a b : ℤ) (hj : 1 ≤ j) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |θ (j + a) (l - b)| ≤ (9 : ℝ) ^ a * (2 : ℝ) ^ b * |θ j l| := by
  obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hb
  simp only [zpow_natCast]; refine shift_le hθ j l hj a' b'

theorem shiftZ_eq (hθ : IsPhase θ) (j l a b : ℤ) (hj : 1 ≤ j) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (9 : ℝ) ^ a * (2 : ℝ) ^ b * |θ j l| < 1 / 2) :
    |θ (j + a) (l - b)| = (9 : ℝ) ^ a * (2 : ℝ) ^ b * |θ j l| := by
  obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hb
  simp only [zpow_natCast] at h ⊢; refine shift_eq hθ j l hj a' b' h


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
    {js ls j : ℤ} (hjs1 : 1 ≤ js) (hjs : js ≤ j) (hc : |θ js ls| ≤ ε)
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
      have he := shiftZ_eq hθ js ls (j' - js) (ls - l') hjs1 (by omega) (by omega) (by linarith)
      rw [show js + (j' - js) = j' by ring, show ls - (ls - l') = l' by ring] at he
      rw [he]
      by_contra hcon
      push Not at hcon
      refine hout ⟨hj', hl', hcon⟩
    · -- Case 2
      by_contra hcon
      push Not at hcon
      have hm : |θ j' (ls + 1)| ≤ 1 / 100 := by
        have := shiftZ_le hθ j' l' 0 (l' - (ls + 1)) hq1 le_rfl (by omega)
        rw [add_zero, show l' - (l' - (ls + 1)) = ls + 1 by ring, zpow_zero, one_mul] at this
        calc _ ≤ (2 : ℝ) ^ (l' - (ls + 1)) * |θ j' l'| := this
          _ ≤ (2 : ℝ) ^ (R : ℤ) * ε := by
              gcongr <;> first | omega | norm_num
          _ ≤ 1 / 100 := h2R
      -- the row `ls` is weakly black on `[js, j' − 1]`
      have hrowW : ∀ n : ℤ, js ≤ n → n ≤ j' - 1 → |θ n ls| ≤ 1 / 100 := by
        intro n hn1 hn2
        have := shiftZ_le hθ js ls (n - js) 0 hjs1 (by omega) le_rfl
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
              have := rule_ii_iii hθ (j := n - 1) (l := ls + 1) (by omega) (Or.inl (by rwa [sub_add_cancel]))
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
              refine rule_ii_iii hθ (j := n + 1) (l := ls + 1) (by omega) (Or.inr ⟨by omega, by rwa [add_sub_cancel_right]⟩)
                (by rwa [add_sub_cancel_right])
          refine key j hjj.le le_rfl
      have := rule_i hθ (j := j) (l := ls + 1) (by omega) hjtop (Or.inr (by simpa using hrow j hjs le_rfl))
      linarith
  · -- Case 3
    have hjsne : js ≠ 1 := by omega
    have hleft' : ε < |θ (js - 1) ls| := hleft.resolve_left hjsne
    by_contra hcon
    push Not at hcon
    have hc3 : |θ (js - 1) l'| ≤ (9 : ℝ) ^ (R : ℤ) * ε := by
      have := shiftZ_le hθ j' l' (js - 1 - j') 0 hq1 (by omega) le_rfl
      rw [show j' + (js - 1 - j') = js - 1 by ring, sub_zero, zpow_zero, mul_one] at this
      calc _ ≤ (9 : ℝ) ^ (js - 1 - j') * |θ j' l'| := this
        _ ≤ (9 : ℝ) ^ (R : ℤ) * ε := by
            gcongr <;> first | omega | norm_num
    have hcorner : |θ (js - 1) ls| ≤ 1 / 100 := by
      rcases le_or_gt ls l' with hll | hll
      · have := shiftZ_le hθ (js - 1) l' 0 (l' - ls) (by omega) le_rfl (by omega)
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
              have := shiftZ_le hθ js ls 0 (ls - (n + 1)) hjs1 le_rfl (by omega)
              rw [add_zero, show ls - (ls - (n + 1)) = n + 1 by ring, zpow_zero, one_mul] at this
              calc _ ≤ (2 : ℝ) ^ (ls - (n + 1)) * t := this
                _ ≤ (2 : ℝ) ^ ((ls - l0) + R) * t := by gcongr <;> first | omega | norm_num
                _ = (2 : ℝ) ^ (R : ℤ) * ((2 : ℝ) ^ (ls - l0) * t) := by rw [zpow_add₀ (by norm_num)]; ring
                _ ≤ (2 : ℝ) ^ (R : ℤ) * ε := by gcongr
                _ ≤ 1 / 100 := h2R
            refine rule_ii_iii hθ (j := js - 1) (l := n + 1) (by omega) (Or.inl (by rwa [sub_add_cancel])) (by rwa [add_sub_cancel_right])
        refine key ls hll.le le_rfl
    have := rule_i hθ (j := js - 1) (l := ls) (by omega) hcorner (Or.inl (by simpa using hc))
    linarith


/-- Points of the triangle are black: `|θ| ≤ 9^a 2^b t ≤ ε`. -/
theorem black_of_inTri (hθ : IsPhase θ) {js ls : ℤ} (hjs1 : 1 ≤ js) {ε : ℝ} {q : ℤ × ℤ} (hq : InTri js ls |θ js ls| ε q) :
    |θ q.1 q.2| ≤ ε := by
  obtain ⟨h1, h2, h3⟩ := hq
  have := shiftZ_le hθ js ls (q.1 - js) (ls - q.2) hjs1 (by omega) (by omega)
  rw [show js + (q.1 - js) = q.1 by ring, show ls - (ls - q.2) = q.2 by ring] at this
  linarith

/-- Going up a black column multiplies by `2` exactly: `|θ(j,l)| = 2^m |θ(j,l+m)|`. -/
theorem column_eq (hθ : IsPhase θ) {ε : ℝ} (hε : ε ≤ 1 / 100) {j l : ℤ} (hj : 1 ≤ j) :
    ∀ m : ℕ, (∀ k ≤ m, |θ j (l + k)| ≤ ε) → |θ j l| = 2 ^ m * |θ j (l + m)|
  | 0, _ => by simp
  | m + 1, h => by
    have ih := column_eq hθ hε hj (m := m) fun k hk => h k (by omega)
    have hb := h (m + 1) le_rfl
    have := down_eq hθ (j := j) (l := l + (m + 1 : ℕ)) hj (by linarith [abs_nonneg (θ j (l + (m + 1 : ℕ)))])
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
      column_eq hθ hw hj1 m fun k hk => by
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
    claim_star hθ (q := q) (q0 := q0) hε hR hjsB (show js ≤ j by omega) hc hrow htop hleft hq1 hout hq0 hd1 hd2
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
  refine ⟨js, ls, by omega, by omega, by omega, hlT, fun q hq => black_of_inTri hθ hjsB hq, ?_⟩
  rintro q hq1 hout ⟨q0, hq0, hd1, hd2⟩
  refine hstar q hq1 hout q0 hq0 hd1 hd2

/-! ## Tao's phase (`SESSION 465`) -/

open Riemann.Collatz.Tao

/-- The signed fractional part `r − round r ∈ [−1/2, 1/2]`. -/
noncomputable def sfr (r : ℝ) : ℝ := r - round r

theorem abs_sfr_le (r : ℝ) : |sfr r| ≤ 1 / 2 := abs_sub_round r

theorem sfr_add_int (r : ℝ) (c k : ℤ) : ∃ m : ℤ, sfr (c * r + k) = c * sfr r + m :=
  ⟨k + c * round r - round ((c : ℝ) * r + k), by simp only [sfr]; push_cast; ring⟩

/-- The unit `2` of `ℤ/3^n`. -/
noncomputable def twoU (n : ℕ) : (ZMod (3 ^ n))ˣ := ZMod.unitOfCoprime 2 (coprime_two_three_pow n)

/-- Tao's point `ξ 3^{2j−2} 2^{−(l−1)}` of `ℤ/3^n` (with `j` clamped at `1`). -/
noncomputable def taoPt (n : ℕ) (ξ : ZMod (3 ^ n)) (j l : ℤ) : ZMod (3 ^ n) :=
  ξ * 9 ^ (j - 1).toNat * (((twoU n)⁻¹ ^ (l - 1) : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n))

/-- Tao's phase `θ(j,l)`, the signed fractional part of `taoPt / 3^n`. -/
noncomputable def taoθ (n : ℕ) (ξ : ZMod (3 ^ n)) (j l : ℤ) : ℝ :=
  sfr (((taoPt n ξ j l).val : ℝ) / 3 ^ n)

theorem val_div_of_eq_mul {n : ℕ} {y y' : ZMod (3 ^ n)} {c : ℤ} (h : y' = (c : ZMod (3 ^ n)) * y) :
    ∃ k : ℤ, ((y'.val : ℝ) / 3 ^ n) = c * ((y.val : ℝ) / 3 ^ n) + k := by
  have h1 : ((y'.val : ℤ) : ZMod (3 ^ n)) = ((c * y.val : ℤ) : ZMod (3 ^ n)) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
  refine ⟨-m, ?_⟩
  have hm' : (c : ℝ) * y.val - y'.val = 3 ^ n * m := by exact_mod_cast hm
  have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
  push_cast
  field_simp
  linarith

theorem taoθ_isPhase (n : ℕ) (ξ : ZMod (3 ^ n)) : IsPhase (taoθ n ξ) where
  half j l := abs_sfr_le _
  step9 j l hj := by
    obtain ⟨k, hk⟩ := val_div_of_eq_mul (n := n) (y := taoPt n ξ j l) (y' := taoPt n ξ (j + 1) l) (c := 9) (by
      simp only [taoPt]
      rw [show (j + 1 - 1).toNat = (j - 1).toNat + 1 by omega, pow_succ]; push_cast; ring)
    obtain ⟨m, hm⟩ := sfr_add_int (((taoPt n ξ j l).val : ℝ) / 3 ^ n) 9 k
    refine ⟨m, ?_⟩
    simp only [taoθ]; rw [hk]; push_cast at hm ⊢; refine hm
  step2 j l hj := by
    obtain ⟨k, hk⟩ := val_div_of_eq_mul (n := n) (y := taoPt n ξ j l) (y' := taoPt n ξ j (l - 1)) (c := 2) (by
      simp only [taoPt]
      have hu : (((twoU n)⁻¹ ^ (l - 1 - 1) : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n)) =
          2 * (((twoU n)⁻¹ ^ (l - 1) : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n)) := by
        rw [show l - 1 - 1 = (l - 1) + (-1) by ring, zpow_add, zpow_neg_one, inv_inv, Units.val_mul, mul_comm]
        simp [twoU]
      rw [hu]; push_cast; ring)
    obtain ⟨m, hm⟩ := sfr_add_int (((taoPt n ξ j l).val : ℝ) / 3 ^ n) 2 k
    refine ⟨m, ?_⟩
    simp only [taoθ]; rw [hk]; push_cast at hm ⊢; refine hm

/-- For `3 ∤ ξ` and `2(j−1) < n`, Tao's point is nonzero, so `|θ(j,l)| ≥ 3^{−n}`. -/
theorem taoθ_ge {n : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) {j l : ℤ} (hj : 1 ≤ j)
    (hjn : 2 * (j - 1) < n) : 1 / (3 : ℝ) ^ n ≤ |taoθ n ξ j l| := by
  have hne : taoPt n ξ j l ≠ 0 := by
    intro h0
    have h1 : ξ * 9 ^ (j - 1).toNat = 0 := by
      have := congrArg (· * (((twoU n)⁻¹ ^ (l - 1))⁻¹ : (ZMod (3 ^ n))ˣ).val) h0
      simp only [taoPt, zero_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at this
      refine this
    have h2 : ((ξ.val * 9 ^ (j - 1).toNat : ℕ) : ZMod (3 ^ n)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; refine h1
    rw [ZMod.natCast_eq_zero_iff] at h2
    have hc : Nat.Coprime (3 ^ n) ξ.val :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hξ)
    have h3 : 3 ^ n ∣ 3 ^ (2 * (j - 1).toNat) := by
      rw [pow_mul]; refine hc.dvd_of_dvd_mul_left h2
    rw [Nat.pow_dvd_pow_iff_le_right (by norm_num)] at h3
    omega
  have hv0 : (taoPt n ξ j l).val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
  have hvlt : (taoPt n ξ j l).val < 3 ^ n := ZMod.val_lt _
  set v := (taoPt n ξ j l).val
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  simp only [taoθ, sfr]
  set r := round ((v : ℝ) / 3 ^ n)
  have hdiff : (v : ℤ) - 3 ^ n * r ≠ 0 := by
    intro h
    have : (3 : ℤ) ^ n ∣ (v : ℤ) := ⟨r, by linarith⟩
    have : (3 : ℤ) ^ n ≤ v := Int.le_of_dvd (by omega) this
    have : ((3 ^ n : ℕ) : ℤ) ≤ v := by exact_mod_cast this
    omega
  have hz : (1 : ℝ) ≤ |((((v : ℤ) - 3 ^ n * r : ℤ)) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hdiff
  rw [show (v : ℝ) / 3 ^ n - r = (((v : ℤ) - 3 ^ n * r : ℤ) : ℝ) / 3 ^ n by push_cast; field_simp,
    abs_div, abs_of_pos h3]
  gcongr

/-- **Lemma 7.4 for Tao's phase.** Take `ξ ∈ ℤ/3^n` not divisible by `3`, a black point `(j, l)` with `1 ≤ j ≤ J` and
`2(J−1) < n`, and `18^R ε ≤ 1/100`, `R ≥ 1`. Then the point lies in a triangle of black points. Points with `j ≥ 1`
outside the triangle within box distance `R` of it are white. -/
theorem tao_black_triangle {n : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) {ε : ℝ} {R : ℕ} {J : ℤ}
    (hε : 0 < ε) (hR : (18 : ℝ) ^ R * ε ≤ 1 / 100) (hR1 : 1 ≤ R) (hJ : 2 * (J - 1) < n)
    {j l : ℤ} (hj1 : 1 ≤ j) (hjJ : j ≤ J) (hb : |taoθ n ξ j l| ≤ ε) :
    ∃ js ls : ℤ, 1 ≤ js ∧ js ≤ j ∧ l ≤ ls ∧ InTri js ls |taoθ n ξ js ls| ε (j, l) ∧
      (∀ q, InTri js ls |taoθ n ξ js ls| ε q → |taoθ n ξ q.1 q.2| ≤ ε) ∧
      (∀ q : ℤ × ℤ, 1 ≤ q.1 → ¬ InTri js ls |taoθ n ξ js ls| ε q →
        (∃ q0, InTri js ls |taoθ n ξ js ls| ε q0 ∧ |q.1 - q0.1| ≤ R ∧ |q.2 - q0.2| ≤ R) →
          ε < |taoθ n ξ q.1 q.2|) :=
  black_triangle (taoθ_isPhase n ξ) hε hR hR1 (by positivity)
    (fun j' l' h1 h2 => taoθ_ge hξ h1 (by omega)) hj1 hjJ hb

/-! ## Tao's `Q` and the change of variables (`SESSION 466`) -/

theorem sfr_add_intCast (r : ℝ) (k : ℤ) : sfr (r + k) = sfr r := by
  simp only [sfr, round_add_intCast]; push_cast; ring

theorem val_red_red {n : ℕ} (y : ZMod (3 ^ (n + 2))) :
    (red n (red (n + 1) y)).val = y.val % 3 ^ n := by
  simp only [red, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  refine Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_succ n))

/-- **The change of variables** behind Tao's `3^{2j−2}`: reducing from `ℤ/3^{n+2}` to `ℤ/3^n` keeps the phase of `9y`. -/
theorem sfr_red_red {n : ℕ} (y : ZMod (3 ^ (n + 2))) :
    sfr (((red n (red (n + 1) y)).val : ℝ) / 3 ^ n) = sfr (((9 * y).val : ℝ) / 3 ^ (n + 2)) := by
  obtain ⟨k, hk⟩ := val_div_of_eq_mul (n := n + 2) (y := y) (y' := 9 * y) (c := 9) (by push_cast; ring)
  rw [hk, val_red_red]
  have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
  set q := y.val / 3 ^ n with hq
  have e : ((y.val % 3 ^ n : ℕ) : ℝ) / 3 ^ n =
      ((9 : ℤ) : ℝ) * ((y.val : ℝ) / 3 ^ (n + 2)) + (((-(q : ℤ)) : ℤ) : ℝ) := by
    have := Nat.mod_add_div y.val (3 ^ n)
    have : ((y.val % 3 ^ n : ℕ) : ℝ) = y.val - 3 ^ n * (q : ℝ) := by
      rw [eq_sub_iff_add_eq]; exact_mod_cast this
    rw [this]; push_cast; field_simp; ring
  rw [e, sfr_add_intCast, sfr_add_intCast]

/-- White at modulus `3^m`: Tao's `b = 3` frequency `2u` has phase more than `ε` from `ℤ`. -/
def White (ε : ℝ) (m : ℕ) (u : ZMod (3 ^ m)) : Prop := ε < |sfr (((2 * u).val : ℝ) / 3 ^ m)|

open Classical in
/-- The weight of the pair `b = s + 2`: `s + 1` in general, `2(1 − 2ε²)` at a white `b = 3` pair (Lemma 7.2). -/
noncomputable def pairW (ε : ℝ) (n : ℕ) (ζ : ZMod (3 ^ (n + 2))) (s : ℕ) : ℝ :=
  if s = 1 ∧ White ε (n + 2) (ζ * twoInv (n + 2) ^ 3) then 2 * (1 - 2 * ε ^ 2) else s + 1

/-- Tao's `Q`, as a recursion on frequencies: `pairMaj` with `|G_s|` replaced by the weight `pairW`. -/
noncomputable def pairQ (ε : ℝ) : (n : ℕ) → ZMod (3 ^ n) → ℝ
  | 0, _ => 1
  | 1, _ => 1
  | n + 2, ζ => ∑' s : ℕ, ((1 : ℝ) / 2) ^ (s + 2) * pairW ε n ζ s *
      pairQ ε n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2))))

theorem pairW_nonneg {ε : ℝ} (hε1 : ε ≤ 1 / 2) (hε : 0 ≤ ε) (n : ℕ) (ζ : ZMod (3 ^ (n + 2))) (s : ℕ) :
    0 ≤ pairW ε n ζ s := by
  unfold pairW; split_ifs <;> nlinarith

theorem pairW_le {ε : ℝ} (n : ℕ) (ζ : ZMod (3 ^ (n + 2))) (s : ℕ) : pairW ε n ζ s ≤ s + 1 := by
  unfold pairW; split_ifs with h
  · rw [h.1]; push_cast; nlinarith [sq_nonneg ε]
  · refine le_rfl

theorem norm_pairSum_le_pairW {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) (ζ : ZMod (3 ^ (n + 2))) (s : ℕ) :
    ‖pairSum (n + 2) s (ζ * twoInv (n + 2) ^ (s + 2))‖ ≤ pairW ε n ζ s := by
  unfold pairW; split_ifs with h
  · obtain ⟨rfl, hw⟩ := h
    refine norm_pairSum_one_le_of_white hε hw
  · refine norm_pairSum_le _ _ _

theorem pairQ_bounds {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    ∀ n (ζ : ZMod (3 ^ n)), 0 ≤ pairQ ε n ζ ∧ pairQ ε n ζ ≤ 1
  | 0, _ => by simp [pairQ]
  | 1, _ => by simp [pairQ]
  | n + 2, ζ => by
    have ih := pairQ_bounds hε hε1 n
    have hle : ∀ s : ℕ, ((1 : ℝ) / 2) ^ (s + 2) * pairW ε n ζ s *
        pairQ ε n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2)))) ≤ ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) := by
      intro s
      calc _ ≤ ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) * 1 := by
            gcongr <;> first | refine (ih _).1 | refine (ih _).2 | refine pairW_nonneg hε1 hε _ _ _ | refine pairW_le _ _ _
        _ = _ := mul_one _
    have h0 : ∀ s : ℕ, 0 ≤ ((1 : ℝ) / 2) ^ (s + 2) * pairW ε n ζ s *
        pairQ ε n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2)))) :=
      fun s => mul_nonneg (mul_nonneg (by positivity) (pairW_nonneg hε1 hε _ _ _)) (ih _).1
    refine ⟨tsum_nonneg h0, ?_⟩
    simp only [pairQ]
    calc _ ≤ ∑' s : ℕ, ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) :=
          Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le h0 hle summable_pascal) summable_pascal
      _ = 1 := hasSum_pascal.tsum_eq

/-- **Tao's (7.5) with Lemma 7.2 built in**: `M_n ≤ Q_n`. So `|χ_n| ≤ Q_n`. -/
theorem pairMaj_le_pairQ {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    ∀ n (ζ : ZMod (3 ^ n)), pairMaj n ζ ≤ pairQ ε n ζ
  | 0, _ => by simp [pairMaj, pairQ]
  | 1, _ => by simp [pairMaj, pairQ]
  | n + 2, ζ => by
    have ih := pairMaj_le_pairQ hε hε1 n
    simp only [pairMaj, pairQ]
    have hQ : ∀ s : ℕ, ((1 : ℝ) / 2) ^ (s + 2) * pairW ε n ζ s *
        pairQ ε n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2)))) ≤ ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) := by
      intro s
      calc _ ≤ ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) * 1 := by
            gcongr <;> first | refine (pairQ_bounds hε hε1 _ _).1 | refine (pairQ_bounds hε hε1 _ _).2 | refine pairW_nonneg hε1 hε _ _ _ | refine pairW_le _ _ _
        _ = _ := mul_one _
    have hM : ∀ s : ℕ, ((1 : ℝ) / 2) ^ (s + 2) * ‖pairSum (n + 2) s (ζ * twoInv (n + 2) ^ (s + 2))‖ *
        pairMaj n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2)))) ≤ ((1 : ℝ) / 2) ^ (s + 2) * pairW ε n ζ s *
        pairQ ε n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2)))) := by
      intro s
      refine mul_le_mul (mul_le_mul_of_nonneg_left (norm_pairSum_le_pairW hε _ _ _) (by positivity)) (ih _)
        (pairMaj_bounds _ _).1 (mul_nonneg (by positivity) (pairW_nonneg hε1 hε _ _ _))
    have hM0 : ∀ s : ℕ, 0 ≤ ((1 : ℝ) / 2) ^ (s + 2) * ‖pairSum (n + 2) s (ζ * twoInv (n + 2) ^ (s + 2))‖ *
        pairMaj n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2)))) :=
      fun s => mul_nonneg (by positivity) (pairMaj_bounds _ _).1
    refine Summable.tsum_le_tsum hM (Summable.of_nonneg_of_le hM0 (fun s => (hM s).trans (hQ s)) summable_pascal)
      (Summable.of_nonneg_of_le (fun s => mul_nonneg (mul_nonneg (by positivity) (pairW_nonneg hε1 hε _ _ _))
        (pairQ_bounds hε hε1 _ _).1) hQ summable_pascal)

/-- The top `b = 3` frequency is Tao's grid point `(1, 3)`: `White` there is whiteness of `taoθ` at `(1, 3)`. -/
theorem white_iff_taoθ {ε : ℝ} {n : ℕ} (ζ : ZMod (3 ^ (n + 2))) :
    White ε (n + 2) (ζ * twoInv (n + 2) ^ 3) ↔ ε < |taoθ (n + 2) ζ 1 3| := by
  have e : 2 * (ζ * twoInv (n + 2) ^ 3) = taoPt (n + 2) ζ 1 3 := by
    simp only [taoPt, show (1 : ℤ) - 1 = 0 by norm_num, Int.toNat_zero, pow_zero, mul_one,
      show (3 : ℤ) - 1 = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast, Units.val_pow_eq_pow_val]
    have h2 : ((twoU (n + 2))⁻¹ : (ZMod (3 ^ (n + 2)))ˣ).val = twoInv (n + 2) := rfl
    rw [h2]
    have := two_mul_twoInv (n + 2)
    linear_combination (ζ * twoInv (n + 2) ^ 2) * this
  simp only [White, taoθ, e]

/-! ## The grid shift and Tao's (7.35) (`SESSION 467`) -/

/-- Reduction `ℤ/3^{n+2} → ℤ/3^n`. -/
noncomputable abbrev red2 (n : ℕ) : ZMod (3 ^ (n + 2)) →+* ZMod (3 ^ n) := (red n).comp (red (n + 1))

theorem red2_twoInv (n : ℕ) : red2 n (twoInv (n + 2)) = twoInv n := by
  simp only [red2, RingHom.comp_apply, red_twoInv]

theorem red2_twoU_zpow (n : ℕ) (z : ℤ) :
    red2 n (((twoU (n + 2))⁻¹ ^ z : (ZMod (3 ^ (n + 2)))ˣ) : ZMod (3 ^ (n + 2))) =
      (((twoU n)⁻¹ ^ z : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n)) := by
  have hu : Units.map (red2 n).toMonoidHom (twoU (n + 2))⁻¹ = (twoU n)⁻¹ := by
    ext; simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    refine red2_twoInv n
  have := congrArg (fun u : (ZMod (3 ^ n))ˣ => (u : ZMod (3 ^ n))) (map_zpow (Units.map (red2 n).toMonoidHom) ((twoU (n + 2))⁻¹) z)
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe] at this
  rw [this]
  refine congrArg (fun u : (ZMod (3 ^ n))ˣ => ((u ^ z : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n))) hu

/-- **Tao's grid shift**: one pair step with `b = a_1 + a_2` moves the grid point `(j, l)` to `(j + 1, l + b)`.
The phase at frequency `red²(ζ 2^{−b})` in `ℤ/3^n` equals the phase of `ζ` at `(j+1, l+b)` in `ℤ/3^{n+2}`. -/
theorem taoθ_red2 {n : ℕ} (ζ : ZMod (3 ^ (n + 2))) (b : ℕ) {j : ℤ} (hj : 1 ≤ j) (l : ℤ) :
    taoθ n (red2 n (ζ * twoInv (n + 2) ^ b)) j l = taoθ (n + 2) ζ (j + 1) (l + b) := by
  have hb : (twoInv (n + 2)) ^ b = (((twoU (n + 2))⁻¹ ^ (b : ℤ) : (ZMod (3 ^ (n + 2)))ˣ) : ZMod (3 ^ (n + 2))) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  have e : taoPt n (red2 n (ζ * twoInv (n + 2) ^ b)) j l = red2 n (taoPt (n + 2) ζ j (l + b)) := by
    simp only [taoPt, map_mul, map_pow, map_ofNat, red2_twoU_zpow, hb]
    rw [show l + (b : ℤ) - 1 = (l - 1) + b by ring, zpow_add, Units.val_mul]
    ring
  have e9 : 9 * taoPt (n + 2) ζ j (l + b) = taoPt (n + 2) ζ (j + 1) (l + b) := by
    simp only [taoPt]
    rw [show (j + 1 - 1).toNat = (j - 1).toNat + 1 by omega, pow_succ (9 : ZMod (3 ^ (n + 2)))]; ring
  simp only [taoθ]
  rw [e, show (red2 n) = (red n).comp (red (n + 1)) from rfl, RingHom.comp_apply, sfr_red_red, e9]

/-- The white test at the next level is the white test of `ζ` at the grid point `(2, b + 3)`. -/
theorem white_red2_iff {ε : ℝ} {n : ℕ} (ζ : ZMod (3 ^ (n + 4))) (b : ℕ) :
    White ε (n + 2) (red2 (n + 2) (ζ * twoInv (n + 4) ^ b) * twoInv (n + 2) ^ 3) ↔
      ε < |taoθ (n + 4) ζ 2 (3 + b)| := by
  rw [white_iff_taoθ, taoθ_red2 ζ b le_rfl]; norm_num


open Classical in
/-- The grid weight at `(j, l)` for `b = s + 2`. -/
noncomputable def wG (ε : ℝ) (φ : ℤ → ℤ → ℝ) (j l : ℤ) (s : ℕ) : ℝ :=
  if s = 1 ∧ ε < |φ j l| then 2 * (1 - 2 * ε ^ 2) else s + 1

/-- **Tao's (7.35)** on the grid: `Q_{K+1}(j,l) = Σ_b P(b) w_b(j,l) Q_K(j+1, l+b)`, with `P(b) = 2^{-b}` per pair
`(a_1, a_2)` and `b = s + 2`. -/
noncomputable def QG (ε : ℝ) (φ : ℤ → ℤ → ℝ) : ℕ → ℤ → ℤ → ℝ
  | 0, _, _ => 1
  | K + 1, j, l => ∑' s : ℕ, ((1 : ℝ) / 2) ^ (s + 2) * wG ε φ j l s * QG ε φ K (j + 1) (l + (s + 2 : ℕ))

theorem QG_congr {ε : ℝ} {φ ψ : ℤ → ℤ → ℝ} :
    ∀ (K : ℕ) (j l : ℤ), (∀ j' l', j ≤ j' → φ j' l' = ψ j' l') → QG ε φ K j l = QG ε ψ K j l
  | 0, _, _, _ => rfl
  | K + 1, j, l, h => by
    simp only [QG, wG, h j l le_rfl]
    congr 1; funext s; congr 1
    refine QG_congr K (j + 1) _ fun j' l' hj' => h j' l' (by omega)

theorem QG_shift {ε : ℝ} (φ : ℤ → ℤ → ℝ) (b : ℕ) :
    ∀ (K : ℕ) (j l : ℤ), QG ε (fun j l => φ (j + 1) (l + b)) K j l = QG ε φ K (j + 1) (l + b)
  | 0, _, _ => rfl
  | K + 1, j, l => by
    simp only [QG, wG]
    congr 1; funext s; congr 1
    rw [QG_shift φ b K (j + 1) _, show l + ((s + 2 : ℕ) : ℤ) + b = l + b + ((s + 2 : ℕ) : ℤ) by ring]

theorem pairW_eq_wG {ε : ℝ} {n : ℕ} (ζ : ZMod (3 ^ (n + 2))) (s : ℕ) :
    pairW ε n ζ s = wG ε (taoθ (n + 2) ζ) 1 3 s := by
  unfold pairW wG
  simp only [white_iff_taoθ]

/-- **`Q` lives on Tao's grid**: the frequency recursion `pairQ` is the grid recursion `QG` for Tao's phase, started at
`(1, 3)`, run for `n/2` pair steps. -/
theorem pairQ_eq_QG {ε : ℝ} : ∀ (n : ℕ) (ζ : ZMod (3 ^ n)), pairQ ε n ζ = QG ε (taoθ n ζ) (n / 2) 1 3
  | 0, _ => by simp [pairQ, QG]
  | 1, _ => by simp [pairQ, QG]
  | n + 2, ζ => by
    rw [show (n + 2) / 2 = n / 2 + 1 by omega]
    simp only [pairQ, QG]
    congr 1; funext s
    rw [pairW_eq_wG, pairQ_eq_QG n]
    congr 1
    have h1 : QG ε (taoθ n (red n (red (n + 1) (ζ * twoInv (n + 2) ^ (s + 2))))) (n / 2) 1 3 =
        QG ε (fun j l => taoθ (n + 2) ζ (j + 1) (l + ((s + 2 : ℕ) : ℤ))) (n / 2) 1 3 :=
      QG_congr _ _ _ fun j' l' hj' => taoθ_red2 ζ (s + 2) hj' l'
    rw [h1, QG_shift]

/-- **Tao's (7.5)–(7.35), assembled**: the Syracuse characteristic function is bounded by the grid recursion `QG` for Tao's
phase. A white `b = 3` pair at `(j, l)` costs the factor `2(1 − 2ε²)/2`. -/
theorem norm_chiT_le_QG {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (n : ℕ) (ζ : ZMod (3 ^ n)) :
    ‖chiT n ζ‖ ≤ QG ε (taoθ n ζ) (n / 2) 1 3 :=
  (norm_chiT_le_pairMaj n ζ).trans ((pairMaj_le_pairQ hε hε1 n ζ).trans (pairQ_eq_QG n ζ).le)


/-! ## Case 2's window next to a triangle (`SESSION 489`) -/

/-- `9^{⌊3s/10⌋} ≤ 2^s`, since `9³ = 729 ≤ 1024 = 2^{10}`. -/
theorem nine_pow_le_two_pow (s : ℕ) : (9 : ℝ) ^ (3 * s / 10) ≤ 2 ^ s := by
  have h : ((9 : ℝ) ^ (3 * s / 10)) ^ 10 ≤ ((2 : ℝ) ^ s) ^ 10 := by
    rw [← pow_mul, ← pow_mul]
    calc (9 : ℝ) ^ (3 * s / 10 * 10) ≤ 9 ^ (3 * s) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (9 ^ 3) ^ s := by rw [pow_mul]
      _ ≤ (2 ^ 10) ^ s := by gcongr; norm_num
      _ = _ := by rw [← pow_mul, mul_comm]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (10 : ℕ) ≠ 0)).mp h

/-- **The window of Case 2 is next to the triangle.** If `(j, l)` lies in the triangle with apex row `ls`, at depth
`s = ls − l`, then every `(j + j', l + l')` with `j' ≤ ⌊3s/10⌋ + R` and `ls < l + l' ≤ ls + R` is outside the triangle and within box
distance `R` of it. By `tao_black_triangle`, such points are white. -/
theorem window_near_tri {js ls : ℤ} {t ε : ℝ} (ht : 0 ≤ t) {j l : ℤ} (hin : InTri js ls t ε (j, l)) {R j' l' : ℕ}
    (hj' : j' ≤ 3 * (ls - l).toNat / 10 + R) (hl1 : ls < l + l') (hl2 : l + l' ≤ ls + R) :
    ¬ InTri js ls t ε (j + j', l + l') ∧
      ∃ q0 : ℤ × ℤ, InTri js ls t ε q0 ∧ |(j + j') - q0.1| ≤ R ∧ |(l + l') - q0.2| ≤ R := by
  obtain ⟨hjs, hls, hbound⟩ := hin
  simp only at hjs hls hbound
  set s := (ls - l).toNat
  have hs : ((s : ℕ) : ℤ) = ls - l := Int.toNat_of_nonneg (by omega)
  set k := 3 * s / 10
  refine ⟨fun h => by simp only [InTri] at h; omega, ⟨(j + min (j' : ℤ) k, ls), ⟨by simp only; omega, le_refl _, ?_⟩, ?_, ?_⟩⟩
  · simp only [sub_self, zpow_zero, mul_one]
    have hk : (9 : ℝ) ^ (j + min (j' : ℤ) k - js) ≤ (9 : ℝ) ^ (j - js) * (2 : ℝ) ^ (ls - l) := by
      have e : j + min (j' : ℤ) k - js = (j - js) + min (j' : ℤ) k := by ring
      rw [e, zpow_add₀ (by norm_num)]
      gcongr
      calc (9 : ℝ) ^ (min (j' : ℤ) k) ≤ (9 : ℝ) ^ ((k : ℕ) : ℤ) := zpow9_mono (min_le_right _ _)
        _ = (9 : ℝ) ^ k := zpow_natCast _ _
        _ ≤ 2 ^ s := nine_pow_le_two_pow s
        _ = (2 : ℝ) ^ (ls - l) := by rw [← hs, zpow_natCast]
    calc (9 : ℝ) ^ (j + min (j' : ℤ) k - js) * t ≤ (9 : ℝ) ^ (j - js) * (2 : ℝ) ^ (ls - l) * t :=
          mul_le_mul_of_nonneg_right hk ht
      _ ≤ ε := hbound
  · simp only
    rw [abs_le]; constructor <;> omega
  · simp only
    rw [abs_le]; constructor <;> omega

/-- **Case 2's white window, for Tao's phase**: every black point `(j, l)` lies in a triangle with apex row `ls ≥ l`. Every
`(j + j', l + l')` with `j' ≤ ⌊3(ls−l)/10⌋ + R` and `ls < l + l' ≤ ls + R` is white. -/
theorem tao_window_white {n : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) {ε : ℝ} {R : ℕ} {J : ℤ}
    (hε : 0 < ε) (hR : (18 : ℝ) ^ R * ε ≤ 1 / 100) (hR1 : 1 ≤ R) (hJ : 2 * (J - 1) < n)
    {j l : ℤ} (hj1 : 1 ≤ j) (hjJ : j ≤ J) (hb : |taoθ n ξ j l| ≤ ε) :
    ∃ ls : ℤ, l ≤ ls ∧ ∀ j' l' : ℕ, j' ≤ 3 * (ls - l).toNat / 10 + R → ls < l + l' → l + l' ≤ ls + R →
      ε < |taoθ n ξ (j + j') (l + l')| := by
  obtain ⟨js, ls, -, -, hlls, hin, -, hout⟩ := tao_black_triangle hξ hε hR hR1 hJ hj1 hjJ hb
  refine ⟨ls, hlls, fun j' l' hj' hl1 hl2 => ?_⟩
  obtain ⟨hnot, hnear⟩ := window_near_tri (abs_nonneg _) hin hj' hl1 hl2
  refine hout (j + j', l + l') (by simp only; omega) hnot hnear

/-! ## Tao's (7.52): triangle depth is at most `(log 9/log 2)·m` (`SESSION 496`) -/

/-- **Sharper floor**: for `3 ∤ ξ` and `2(j−1) < n`, `|θ(j,l)| ≥ 9^{j−1}/3^n`, since `9^{j−1}` divides the numerator. -/
theorem taoθ_ge_pow {n : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) {j l : ℤ} (hj : 1 ≤ j)
    (hjn : 2 * (j - 1) < n) : (9 : ℝ) ^ (j - 1).toNat / (3 : ℝ) ^ n ≤ |taoθ n ξ j l| := by
  set k := (j - 1).toNat
  have h9 : 9 ^ k ∣ 3 ^ n := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
    refine Nat.pow_dvd_pow 3 (by omega)
  have h9lt : 9 ^ k < 3 ^ n := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
    refine Nat.pow_lt_pow_right (by norm_num) (by omega)
  set w : ZMod (3 ^ n) := ξ * (((twoU n)⁻¹ ^ (l - 1) : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n))
  have hpt : taoPt n ξ j l = ((9 ^ k : ℕ) : ZMod (3 ^ n)) * w := by
    simp only [taoPt, w]; push_cast; ring
  have hv : 9 ^ k ∣ (taoPt n ξ j l).val := by
    rw [hpt, ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt h9lt]
    refine (Nat.dvd_mod_iff h9).mpr (dvd_mul_right _ _)
  -- nonzero, from `taoθ_ge`'s argument
  have hge := taoθ_ge hξ hj hjn (l := l)
  have hv0 : (taoPt n ξ j l).val ≠ 0 := by
    intro h0
    simp only [taoθ, h0, Nat.cast_zero, zero_div] at hge
    have : sfr 0 = 0 := by simp [sfr]
    rw [this, abs_zero] at hge
    have : (0 : ℝ) < 1 / 3 ^ n := by positivity
    linarith
  have hvlt : (taoPt n ξ j l).val < 3 ^ n := ZMod.val_lt _
  set v := (taoPt n ξ j l).val
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  simp only [taoθ, sfr]
  set r := round ((v : ℝ) / 3 ^ n)
  have hdiff : (v : ℤ) - 3 ^ n * r ≠ 0 := by
    intro h
    have : (3 : ℤ) ^ n ∣ (v : ℤ) := ⟨r, by linarith⟩
    have : (3 : ℤ) ^ n ≤ v := Int.le_of_dvd (by omega) this
    have : ((3 ^ n : ℕ) : ℤ) ≤ v := by exact_mod_cast this
    omega
  have hdvd : ((9 ^ k : ℕ) : ℤ) ∣ (v : ℤ) - 3 ^ n * r := by
    refine dvd_sub (Int.natCast_dvd_natCast.mpr hv) (Dvd.dvd.mul_right ?_ r)
    have := Int.natCast_dvd_natCast.mpr h9; push_cast at this ⊢; refine this
  have hz : ((9 ^ k : ℕ) : ℝ) ≤ |((((v : ℤ) - 3 ^ n * r : ℤ)) : ℝ)| := by
    rw [← Int.cast_abs]
    have := Int.le_of_dvd (abs_pos.mpr hdiff) ((dvd_abs _ _).mpr hdvd)
    exact_mod_cast this
  rw [show (v : ℝ) / 3 ^ n - r = (((v : ℤ) - 3 ^ n * r : ℤ) : ℝ) / 3 ^ n by push_cast; field_simp,
    abs_div, abs_of_pos h3]
  rw [Nat.cast_pow, Nat.cast_ofNat] at hz
  gcongr

/-- `2^s 9^a ≤ 9^k` forces `100 s ≤ 317 (k − a)`, since `9^{100} ≤ 2^{317}`. -/
theorem depth_of_pow_le {s a k : ℕ} (h : 2 ^ s * 9 ^ a ≤ 9 ^ k) : 100 * s ≤ 317 * (k - a) := by
  have ha : a ≤ k := by
    have : 9 ^ a ≤ 9 ^ k := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h
    refine (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have h2 : 2 ^ s ≤ 9 ^ (k - a) := by
    have e : 9 ^ k = 9 ^ (k - a) * 9 ^ a := by rw [← pow_add, Nat.sub_add_cancel ha]
    rw [e] at h
    refine Nat.le_of_mul_le_mul_right h (by positivity)
  by_contra hlt
  push Not at hlt
  have h917 : (9 : ℕ) ^ 100 ≤ 2 ^ 317 := by decide +kernel
  have c1 : 2 ^ (s * 100) ≤ 9 ^ ((k - a) * 100) := by
    rw [pow_mul, pow_mul]; refine Nat.pow_le_pow_left h2 100
  have c2 : 9 ^ ((k - a) * 100) ≤ 2 ^ (317 * (k - a)) := by
    rw [mul_comm, pow_mul, pow_mul]; refine Nat.pow_le_pow_left h917 _
  have c3 : (2 : ℕ) ^ (317 * (k - a)) < 2 ^ (s * 100) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine absurd (c1.trans c2) (not_le.mpr c3)

/-- **Tao's (7.52) for our triangles**: if `(j, l)` lies in the triangle with corner `(js, ls)` and corner value `|θ(js, ls)|`, with
`3 ∤ ξ`, `1 ≤ js`, `2(js−1) < n`, `ε ≤ 1`, then `2^{ls−l} 9^{j−1} ≤ 3^n`. Hence `100 (ls − l) ≤ 317 (⌈n/2⌉ + 1 − j)`. -/
theorem tao_tri_depth {n : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) {ε : ℝ} (hε1 : ε ≤ 1) {js ls j l : ℤ}
    (hjs : 1 ≤ js) (hjsn : 2 * (js - 1) < n) (hin : InTri js ls |taoθ n ξ js ls| ε (j, l)) :
    100 * (ls - l) ≤ 317 * ((n + 1 : ℕ) / 2 + 1 - j) := by
  obtain ⟨hj, hl, hb⟩ := hin
  simp only at hj hl hb
  have hfl := taoθ_ge_pow hξ hjs hjsn (l := ls)
  set s := (ls - l).toNat
  set a := (j - 1).toNat
  set b := (js - 1).toNat
  have hs : ((s : ℕ) : ℤ) = ls - l := Int.toNat_of_nonneg (by omega)
  have ha : ((a : ℕ) : ℤ) = j - 1 := Int.toNat_of_nonneg (by omega)
  have hb' : ((b : ℕ) : ℤ) = js - 1 := Int.toNat_of_nonneg (by omega)
  have hab : b ≤ a := by omega
  -- `9^{a−b} 2^s 9^b/3^n ≤ ε ≤ 1`
  have h1 : (9 : ℝ) ^ (j - js) = (9 : ℝ) ^ (a - b) := by
    rw [show j - js = ((a - b : ℕ) : ℤ) by push_cast [Nat.cast_sub hab]; omega, zpow_natCast]
  have h2 : (2 : ℝ) ^ (ls - l) = (2 : ℝ) ^ s := by rw [← hs, zpow_natCast]
  rw [h1, h2] at hb
  have hreal : (2 : ℝ) ^ s * 9 ^ a ≤ 3 ^ n := by
    have hpos : (0 : ℝ) < 3 ^ n := by positivity
    have e9 : (9 : ℝ) ^ a = 9 ^ (a - b) * 9 ^ b := by rw [← pow_add, Nat.sub_add_cancel hab]
    have : (9 : ℝ) ^ (a - b) * 2 ^ s * (9 ^ b / 3 ^ n) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hfl (by positivity)) (hb.trans hε1)
    rw [mul_div_assoc', div_le_one hpos] at this
    rw [e9]; linarith
  have hnat : 2 ^ s * 9 ^ a ≤ 9 ^ ((n + 1) / 2) := by
    have h3 : (2 ^ s * 9 ^ a : ℕ) ≤ 3 ^ n := by exact_mod_cast hreal
    refine h3.trans ?_
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) (by omega)
  have hd := depth_of_pow_le hnat
  have hak : a ≤ (n + 1) / 2 := by
    have : 9 ^ a ≤ 9 ^ ((n + 1) / 2) := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hnat
    refine (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have : ((100 * s : ℕ) : ℤ) ≤ ((317 * ((n + 1) / 2 - a) : ℕ) : ℤ) := by exact_mod_cast hd
  push_cast [Nat.cast_sub hak] at this
  omega

/-! ## Lemma 7.4's uniqueness: triangles that meet coincide (`SESSION 501`) -/

/-- Triangles are closed under moving toward the corner: `j` down to `js`, `l` up to `ls`. -/
theorem InTri_mono {js ls : ℤ} {t ε : ℝ} (ht : 0 ≤ t) {j l j' l' : ℤ} (h : InTri js ls t ε (j, l))
    (hj1 : js ≤ j') (hj2 : j' ≤ j) (hl1 : l ≤ l') (hl2 : l' ≤ ls) : InTri js ls t ε (j', l') := by
  obtain ⟨-, -, hb⟩ := h
  refine ⟨hj1, hl2, le_trans ?_ hb⟩
  simp only
  refine mul_le_mul_of_nonneg_right (mul_le_mul (zpow9_mono (by omega)) (zpow2_mono (by omega)) (by positivity)
    (by positivity)) ht

/-- **Propagation along a segment**: if `S` absorbs every `T`-point adjacent to it, then `S` spreads along any unit-step segment of
`T`-points that starts in `S`. -/
theorem seg_propagate {S T : ℤ × ℤ → Prop}
    (H : ∀ q q0, T q → S q0 → |q.1 - q0.1| ≤ 1 → |q.2 - q0.2| ≤ 1 → S q)
    (j l a b : ℤ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ∀ n : ℕ, S (j, l) → (∀ k : ℕ, k ≤ n → T (j + k * a, l + k * b)) → S (j + n * a, l + n * b)
  | 0, hS, _ => by simpa using hS
  | n + 1, hS, hT => by
    have ih := seg_propagate H j l a b ha hb n hS (fun k hk => hT k (by omega))
    refine H _ _ (hT (n + 1) le_rfl) ih ?_ ?_
    · simp only; push_cast; rw [show j + (n + 1) * a - (j + n * a) = a by ring]; refine ha
    · simp only; push_cast; rw [show l + (n + 1) * b - (l + n * b) = b by ring]; refine hb

/-- **Lemma 7.4's uniqueness, one inclusion**: let `T₁`, `T₂` be triangles of a phase `θ` with corner values `|θ(corner)|`. Suppose
`T₂` is all black with `js₂ ≥ 1`, points outside `T₁` within box distance `R ≥ 1` of it are white, and the two triangles share a point.
Then `T₂ ⊆ T₁`. -/
theorem tri_subset {θ : ℤ → ℤ → ℝ} {ε : ℝ} {R : ℕ} (hR : 1 ≤ R) {js₁ ls₁ js₂ ls₂ : ℤ} (hjs₂ : 1 ≤ js₂)
    (hb₂ : ∀ q, InTri js₂ ls₂ |θ js₂ ls₂| ε q → |θ q.1 q.2| ≤ ε)
    (hw₁ : ∀ q : ℤ × ℤ, 1 ≤ q.1 → ¬ InTri js₁ ls₁ |θ js₁ ls₁| ε q →
      (∃ q0, InTri js₁ ls₁ |θ js₁ ls₁| ε q0 ∧ |q.1 - q0.1| ≤ R ∧ |q.2 - q0.2| ≤ R) → ε < |θ q.1 q.2|)
    {p : ℤ × ℤ} (hp₁ : InTri js₁ ls₁ |θ js₁ ls₁| ε p) (hp₂ : InTri js₂ ls₂ |θ js₂ ls₂| ε p) :
    ∀ q, InTri js₂ ls₂ |θ js₂ ls₂| ε q → InTri js₁ ls₁ |θ js₁ ls₁| ε q := by
  set T₁ := InTri js₁ ls₁ |θ js₁ ls₁| ε
  set T₂ := InTri js₂ ls₂ |θ js₂ ls₂| ε
  have ht : 0 ≤ |θ js₂ ls₂| := abs_nonneg _
  have H : ∀ q q0, T₂ q → T₁ q0 → |q.1 - q0.1| ≤ 1 → |q.2 - q0.2| ≤ 1 → T₁ q := by
    intro q q0 hq hq0 h1 h2
    by_contra hn
    have hR' : (1 : ℤ) ≤ R := by exact_mod_cast hR
    have hwq := hw₁ q (le_trans hjs₂ hq.1) hn ⟨q0, hq0, h1.trans hR', h2.trans hR'⟩
    have := hb₂ q hq
    linarith
  obtain ⟨px, py⟩ := p
  intro q hq
  obtain ⟨qx, qy⟩ := q
  have hq2 : T₂ (qx, qy) := hq
  have hp2 := hp₂
  obtain ⟨hpx, hpy, -⟩ := hp₂
  obtain ⟨hqx, hqy, -⟩ := hq
  simp only at hpx hpy hqx hqy
  -- leg 1: `(px, py) → (js₂, py)`, decreasing `j`
  have h1 : T₁ (js₂, py) := by
    have := seg_propagate H px py (-1) 0 (by norm_num) (by norm_num) (px - js₂).toNat hp₁ (fun k hk => by
      have hk' : (k : ℤ) ≤ px - js₂ := by omega
      refine InTri_mono ht hp2 (by omega) (by omega) (by simp) (by simp; omega))
    rw [show px + ((px - js₂).toNat : ℕ) * (-1 : ℤ) = js₂ by omega, show py + ((px - js₂).toNat : ℕ) * (0 : ℤ) = py by ring]
      at this
    refine this
  -- leg 2: `(js₂, py) → (js₂, ls₂)`, increasing `l`
  have h2 : T₁ (js₂, ls₂) := by
    have := seg_propagate H js₂ py 0 1 (by norm_num) (by norm_num) (ls₂ - py).toNat h1 (fun k hk => by
      have hk' : (k : ℤ) ≤ ls₂ - py := by omega
      refine InTri_mono ht hp2 (by simp) (by simp; omega) (by omega) (by omega))
    rw [show js₂ + ((ls₂ - py).toNat : ℕ) * (0 : ℤ) = js₂ by ring, show py + ((ls₂ - py).toNat : ℕ) * (1 : ℤ) = ls₂ by omega]
      at this
    refine this
  -- leg 3: `(js₂, ls₂) → (js₂, qy)`, decreasing `l`
  have h3 : T₁ (js₂, qy) := by
    have := seg_propagate H js₂ ls₂ 0 (-1) (by norm_num) (by norm_num) (ls₂ - qy).toNat h2 (fun k hk => by
      have hk' : (k : ℤ) ≤ ls₂ - qy := by omega
      refine InTri_mono ht hq2 (by simp) (by simp; omega) (by omega) (by omega))
    rw [show js₂ + ((ls₂ - qy).toNat : ℕ) * (0 : ℤ) = js₂ by ring, show ls₂ + ((ls₂ - qy).toNat : ℕ) * (-1 : ℤ) = qy by omega]
      at this
    refine this
  -- leg 4: `(js₂, qy) → (qx, qy)`, increasing `j`
  have := seg_propagate H js₂ qy 1 0 (by norm_num) (by norm_num) (qx - js₂).toNat h3 (fun k hk => by
    have hk' : (k : ℤ) ≤ qx - js₂ := by omega
    refine InTri_mono ht hq2 (by omega) (by omega) (by simp) (by simp; omega))
  rw [show js₂ + ((qx - js₂).toNat : ℕ) * (1 : ℤ) = qx by omega, show qy + ((qx - js₂).toNat : ℕ) * (0 : ℤ) = qy by ring]
    at this
  refine this


/-- A nonempty triangle with `t ≥ 0` contains its corner. -/
theorem InTri_corner {js ls : ℤ} {t ε : ℝ} (ht : 0 ≤ t) {q : ℤ × ℤ} (h : InTri js ls t ε q) : InTri js ls t ε (js, ls) := by
  obtain ⟨j, l⟩ := q
  refine InTri_mono ht h le_rfl h.1 h.2.1 le_rfl

/-- **Lemma 7.4's uniqueness**: two triangles of the phase `θ` that are each all black, each with white points just outside them
(`R ≥ 1`), with corners in `j ≥ 1`, and sharing a point, have the same corner. -/
theorem tri_unique {θ : ℤ → ℤ → ℝ} {ε : ℝ} {R : ℕ} (hR : 1 ≤ R) {js₁ ls₁ js₂ ls₂ : ℤ} (hjs₁ : 1 ≤ js₁) (hjs₂ : 1 ≤ js₂)
    (hb₁ : ∀ q, InTri js₁ ls₁ |θ js₁ ls₁| ε q → |θ q.1 q.2| ≤ ε)
    (hb₂ : ∀ q, InTri js₂ ls₂ |θ js₂ ls₂| ε q → |θ q.1 q.2| ≤ ε)
    (hw₁ : ∀ q : ℤ × ℤ, 1 ≤ q.1 → ¬ InTri js₁ ls₁ |θ js₁ ls₁| ε q →
      (∃ q0, InTri js₁ ls₁ |θ js₁ ls₁| ε q0 ∧ |q.1 - q0.1| ≤ R ∧ |q.2 - q0.2| ≤ R) → ε < |θ q.1 q.2|)
    (hw₂ : ∀ q : ℤ × ℤ, 1 ≤ q.1 → ¬ InTri js₂ ls₂ |θ js₂ ls₂| ε q →
      (∃ q0, InTri js₂ ls₂ |θ js₂ ls₂| ε q0 ∧ |q.1 - q0.1| ≤ R ∧ |q.2 - q0.2| ≤ R) → ε < |θ q.1 q.2|)
    {p : ℤ × ℤ} (hp₁ : InTri js₁ ls₁ |θ js₁ ls₁| ε p) (hp₂ : InTri js₂ ls₂ |θ js₂ ls₂| ε p) :
    js₁ = js₂ ∧ ls₁ = ls₂ := by
  have s21 := tri_subset hR hjs₂ hb₂ hw₁ hp₁ hp₂
  have s12 := tri_subset hR hjs₁ hb₁ hw₂ hp₂ hp₁
  obtain ⟨h1, h2, -⟩ := s21 _ (InTri_corner (abs_nonneg _) hp₂)
  obtain ⟨h3, h4, -⟩ := s12 _ (InTri_corner (abs_nonneg _) hp₁)
  simp only at h1 h2 h3 h4
  refine ⟨by omega, by omega⟩

/-! ## Lemma 7.10's geometry: landing near a corner, separated corners (`SESSION 506`) -/
theorem two_zpow_le_nine_zpow {d : ℤ} (hd : 0 ≤ d) : (2 : ℝ) ^ d ≤ (9 : ℝ) ^ d := by
  lift d to ℕ using hd
  simp only [zpow_natCast]; refine pow_le_pow_left₀ (by norm_num) (by norm_num) d

/-- The top row of a triangle, from a point `(j₀, l₀)` of it, extends forward to every `j' ≤ j₁` with `9^{j₁−j₀} ≤ 2^{ls−l₀}`. -/
theorem row_top_mem {js ls : ℤ} {t ε : ℝ} (ht : 0 ≤ t) {j0 l0 j1 j' : ℤ} (h0 : InTri js ls t ε (j0, l0))
    (hj : (9 : ℝ) ^ (j1 - j0) ≤ (2 : ℝ) ^ (ls - l0)) (h1 : js ≤ j') (h2 : j' ≤ j1) : InTri js ls t ε (j', ls) := by
  obtain ⟨hj0, -, hb⟩ := h0
  refine ⟨h1, le_rfl, le_trans ?_ hb⟩
  simp only [sub_self, zpow_zero, mul_one]
  have e : (9 : ℝ) ^ (j1 - js) = 9 ^ (j1 - j0) * 9 ^ (j0 - js) := by
    rw [← zpow_add₀ (by norm_num)]; ring_nf
  calc (9 : ℝ) ^ (j' - js) * t ≤ 9 ^ (j1 - js) * t := mul_le_mul_of_nonneg_right (zpow9_mono (by omega)) ht
    _ = 9 ^ (j1 - j0) * 9 ^ (j0 - js) * t := by rw [e]
    _ ≤ 2 ^ (ls - l0) * 9 ^ (j0 - js) * t := by gcongr
    _ = 9 ^ (j0 - js) * 2 ^ (ls - l0) * t := by ring

/-- **Landing next to a triangle's top** (the geometric core of Tao's Lemma 7.10). Let `Δ = (js, ls)` contain `(j₀, l₀)`, and let `Δ' = (js', ls')`
contain `(j₁, l₁)` with `ls < l₁`. Assume `js ≤ j₁ − (l₁ − ls)` and `9^{j₁−j₀} ≤ 2^{ls−l₀}`. If the two triangles have the same corner whenever
they share a point, then `j₁ − js' < l₁ − ls` and `ε < 2^{ls'−ls} t'`: the landing time is near `Δ'`'s corner time and `Δ'`'s lower tip lies
above `ls`. -/
theorem tri_land_corner {js ls js' ls' : ℤ} {t t' ε : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (huniq : ∀ q, InTri js ls t ε q → InTri js' ls' t' ε q → js = js' ∧ ls = ls')
    {j0 l0 j1 l1 : ℤ} (h0 : InTri js ls t ε (j0, l0)) (h1 : InTri js' ls' t' ε (j1, l1)) (hl : ls < l1)
    (hd : js ≤ j1 - (l1 - ls)) (hj : (9 : ℝ) ^ (j1 - j0) ≤ (2 : ℝ) ^ (ls - l0)) :
    j1 - js' < l1 - ls ∧ ε < (2 : ℝ) ^ (ls' - ls) * t' := by
  obtain ⟨h1j, h1l, h1b⟩ := h1
  have hcontra : ∀ j', js ≤ j' → j' ≤ j1 → InTri js' ls' t' ε (j', ls) → False := by
    intro j' hj1 hj2 hq'
    obtain ⟨-, hls⟩ := huniq _ (row_top_mem ht h0 hj hj1 hj2) hq'
    omega
  have hA : j1 - js' < l1 - ls := by
    by_contra hA
    refine hcontra (j1 - (l1 - ls)) hd (by omega) ⟨by omega, by omega, le_trans ?_ h1b⟩
    simp only
    have e9 : (9 : ℝ) ^ (j1 - js') = 9 ^ (j1 - (l1 - ls) - js') * 9 ^ (l1 - ls) := by
      rw [← zpow_add₀ (by norm_num)]; ring_nf
    have e2 : (2 : ℝ) ^ (ls' - ls) = 2 ^ (ls' - l1) * 2 ^ (l1 - ls) := by
      rw [← zpow_add₀ (by norm_num)]; ring_nf
    rw [e9, e2]
    have h29 := two_zpow_le_nine_zpow (show 0 ≤ l1 - ls by omega)
    calc (9 : ℝ) ^ (j1 - (l1 - ls) - js') * (2 ^ (ls' - l1) * 2 ^ (l1 - ls)) * t'
        = 9 ^ (j1 - (l1 - ls) - js') * 2 ^ (ls' - l1) * t' * 2 ^ (l1 - ls) := by ring
      _ ≤ 9 ^ (j1 - (l1 - ls) - js') * 2 ^ (ls' - l1) * t' * 9 ^ (l1 - ls) := by gcongr
      _ = _ := by ring
  refine ⟨hA, ?_⟩
  by_contra hB
  push Not at hB
  refine hcontra js' (by omega) h1j ⟨le_rfl, by omega, ?_⟩
  simp only [sub_self, zpow_zero, one_mul]; refine hB

/-- A point of `Δ'` at height `≤ ls + a` puts `Δ'`'s lower tip at most `a` below `ls`: `2^{ls'−ls−a} t' ≤ ε`. -/
theorem tip_low {js' ls' : ℤ} {t' ε : ℝ} (ht' : 0 ≤ t') {j1 l1 ls a : ℤ} (h1 : InTri js' ls' t' ε (j1, l1)) (hl : l1 ≤ ls + a) :
    (2 : ℝ) ^ (ls' - ls - a) * t' ≤ ε := by
  obtain ⟨h1j, -, h1b⟩ := h1
  refine le_trans ?_ h1b
  have h9 : (1 : ℝ) ≤ 9 ^ (j1 - js') := one_le_zpow₀ (by norm_num) (by omega)
  calc (2 : ℝ) ^ (ls' - ls - a) * t' ≤ 2 ^ (ls' - l1) * t' := mul_le_mul_of_nonneg_right (zpow2_mono (by omega)) ht'
    _ ≤ 9 ^ (j1 - js') * 2 ^ (ls' - l1) * t' := by
        rw [mul_assoc]; refine le_mul_of_one_le_left (by positivity) h9

/-- A triangle of size `≥ s₀` (`2^{s₀} t' ≤ ε`) whose lower tip lies above `ls` (`ε < 2^{ls'−ls} t'`) has `ls' − ls > s₀`. -/
theorem tip_height {ls ls' s0 : ℤ} {t' ε : ℝ} (ht' : 0 ≤ t') (hs : (2 : ℝ) ^ s0 * t' ≤ ε)
    (htip : ε < (2 : ℝ) ^ (ls' - ls) * t') : s0 < ls' - ls := by
  have hlt : (2 : ℝ) ^ s0 * t' < 2 ^ (ls' - ls) * t' := lt_of_le_of_lt hs htip
  have := lt_of_mul_lt_mul_right hlt ht'
  refine (zpow_lt_zpow_iff_right₀ (by norm_num)).mp this

/-- **Corner times are separated** (Tao's separation step in Lemma 7.10). Take two triangles whose lower tips are at most `a` below `ls`
(`2^{lsᵢ−ls−a} tᵢ ≤ ε`), whose tops reach row `ls + h`, with `a ≤ h` and `9^x ≤ 2^{h−a}`. If they have the same corner whenever
they share a point, have distinct corners, and `js₁ ≤ js₂`, then `js₁ + x < js₂`. -/
theorem tri_corner_sep {js1 ls1 js2 ls2 : ℤ} {t1 t2 ε : ℝ} (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2)
    (huniq : ∀ q, InTri js1 ls1 t1 ε q → InTri js2 ls2 t2 ε q → js1 = js2 ∧ ls1 = ls2)
    (hne : ¬(js1 = js2 ∧ ls1 = ls2)) {ls a h x : ℤ} (hah : a ≤ h)
    (hx : (9 : ℝ) ^ x ≤ (2 : ℝ) ^ (h - a))
    (hlow1 : (2 : ℝ) ^ (ls1 - ls - a) * t1 ≤ ε) (hlow2 : (2 : ℝ) ^ (ls2 - ls - a) * t2 ≤ ε)
    (hh1 : ls + h ≤ ls1) (hh2 : ls + h ≤ ls2) (hord : js1 ≤ js2) : js1 + x < js2 := by
  by_contra hc
  push Not at hc
  refine hne (huniq (js2, ls + h) ⟨hord, hh1, ?_⟩ ⟨le_rfl, hh2, ?_⟩)
  · simp only
    have e : (2 : ℝ) ^ (ls1 - ls - a) = 2 ^ (h - a) * 2 ^ (ls1 - (ls + h)) := by
      rw [← zpow_add₀ (by norm_num)]; ring_nf
    calc (9 : ℝ) ^ (js2 - js1) * 2 ^ (ls1 - (ls + h)) * t1 ≤ 9 ^ x * 2 ^ (ls1 - (ls + h)) * t1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (zpow9_mono (by omega)) (by positivity)) ht1
      _ ≤ 2 ^ (h - a) * 2 ^ (ls1 - (ls + h)) * t1 := by gcongr
      _ = 2 ^ (ls1 - ls - a) * t1 := by rw [e]
      _ ≤ ε := hlow1
  · simp only [sub_self, zpow_zero, one_mul]
    refine le_trans ?_ hlow2
    refine mul_le_mul_of_nonneg_right (zpow2_mono (by omega)) ht2

/-! ## Triangle families: landing near a corner time, separated corner times (`SESSION 509`) -/
/-- A triangle family with the same-corner property: `Δ = (js, ls, t)`, all `t ≥ 0`, and two members sharing a point have the
same corner. `tri_unique` gives this for Tao's black triangles. -/
def SameCorner (ε : ℝ) (𝒯 : Set (ℤ × ℤ × ℝ)) : Prop :=
  (∀ Δ ∈ 𝒯, 0 ≤ Δ.2.2) ∧ ∀ Δ₁ ∈ 𝒯, ∀ Δ₂ ∈ 𝒯, ∀ q, InTri Δ₁.1 Δ₁.2.1 Δ₁.2.2 ε q → InTri Δ₂.1 Δ₂.2.1 Δ₂.2.2 ε q →
    Δ₁.1 = Δ₂.1 ∧ Δ₁.2.1 = Δ₂.2.1

/-- `Δ'` is a large triangle sitting just above row `ls`: size `≥ s'` (`2^{s'} t' ≤ ε`), and lower tip in `(ls, ls + a]`
(`2^{ls'−ls−a} t' ≤ ε < 2^{ls'−ls} t'`). -/
def BigNear (ε : ℝ) (ls a s' : ℤ) (Δ' : ℤ × ℤ × ℝ) : Prop :=
  (2 : ℝ) ^ s' * Δ'.2.2 ≤ ε ∧ (2 : ℝ) ^ (Δ'.2.1 - ls - a) * Δ'.2.2 ≤ ε ∧ ε < (2 : ℝ) ^ (Δ'.2.1 - ls) * Δ'.2.2

/-- **Landing in a large triangle puts the time near its corner** (Tao's Lemma 7.10, deterministic part, for a family). Let
`(j₀,l₀) ∈ Δ ∈ 𝒯` and `(j₁,l₁) ∈ Δ' ∈ 𝒯` with `ls < l₁ ≤ ls + a`, `js ≤ j₁ − a`, `9^{j₁−j₀} ≤ 2^{ls−l₀}`, and `2^{s'} t' ≤ ε`. Then
`j₁ − a < js' ≤ j₁` and `Δ'` is `BigNear`. -/
theorem land_near_corner {ε : ℝ} {𝒯 : Set (ℤ × ℤ × ℝ)} (h𝒯 : SameCorner ε 𝒯) {Δ Δ' : ℤ × ℤ × ℝ} (hΔ : Δ ∈ 𝒯) (hΔ' : Δ' ∈ 𝒯)
    {j0 l0 j1 l1 a s' : ℤ} (h0 : InTri Δ.1 Δ.2.1 Δ.2.2 ε (j0, l0)) (h1 : InTri Δ'.1 Δ'.2.1 Δ'.2.2 ε (j1, l1))
    (hl : Δ.2.1 < l1) (hla : l1 ≤ Δ.2.1 + a) (hd : Δ.1 ≤ j1 - a)
    (hj : (9 : ℝ) ^ (j1 - j0) ≤ (2 : ℝ) ^ (Δ.2.1 - l0)) (hbig : (2 : ℝ) ^ s' * Δ'.2.2 ≤ ε) :
    j1 - a < Δ'.1 ∧ Δ'.1 ≤ j1 ∧ BigNear ε Δ.2.1 a s' Δ' := by
  obtain ⟨hA, hB⟩ := tri_land_corner (h𝒯.1 Δ hΔ) (h𝒯.1 Δ' hΔ') (h𝒯.2 Δ hΔ Δ' hΔ') h0 h1 hl (by omega) hj
  refine ⟨by omega, h1.1, hbig, tip_low (h𝒯.1 Δ' hΔ') h1 hla, hB⟩

/-- **Corner times of large near triangles are separated**: for `Δ₁, Δ₂ ∈ 𝒯` both `BigNear`, with `a ≤ h ≤ s'` and `9^x ≤ 2^{h−a}`,
`js₁ < js₂` forces `js₁ + x < js₂`. -/
theorem corner_times_sep {ε : ℝ} {𝒯 : Set (ℤ × ℤ × ℝ)} (h𝒯 : SameCorner ε 𝒯) {Δ₁ Δ₂ : ℤ × ℤ × ℝ} (h₁ : Δ₁ ∈ 𝒯) (h₂ : Δ₂ ∈ 𝒯)
    {ls a s' h x : ℤ} (hb₁ : BigNear ε ls a s' Δ₁) (hb₂ : BigNear ε ls a s' Δ₂) (hah : a ≤ h) (hhs : h ≤ s')
    (hx : (9 : ℝ) ^ x ≤ (2 : ℝ) ^ (h - a)) (hlt : Δ₁.1 < Δ₂.1) : Δ₁.1 + x < Δ₂.1 := by
  have hs₁ := tip_height (h𝒯.1 Δ₁ h₁) hb₁.1 hb₁.2.2
  have hs₂ := tip_height (h𝒯.1 Δ₂ h₂) hb₂.1 hb₂.2.2
  refine tri_corner_sep (h𝒯.1 Δ₁ h₁) (h𝒯.1 Δ₂ h₂) (h𝒯.2 Δ₁ h₁ Δ₂ h₂) (fun h => by omega) hah hx hb₁.2.1 hb₂.2.1
    (by omega) (by omega) hlt.le

/-- Tao's triangle family for a phase `θ`: corners at `j ≥ 1`, `t = |θ(corner)|`, all points black, white points within box distance
`R` outside. -/
def BlackTris (θ : ℤ → ℤ → ℝ) (ε : ℝ) (R : ℕ) : Set (ℤ × ℤ × ℝ) :=
  {Δ | 1 ≤ Δ.1 ∧ Δ.2.2 = |θ Δ.1 Δ.2.1| ∧ (∀ q, InTri Δ.1 Δ.2.1 Δ.2.2 ε q → |θ q.1 q.2| ≤ ε) ∧
    ∀ q : ℤ × ℤ, 1 ≤ q.1 → ¬ InTri Δ.1 Δ.2.1 Δ.2.2 ε q →
      (∃ q0, InTri Δ.1 Δ.2.1 Δ.2.2 ε q0 ∧ |q.1 - q0.1| ≤ R ∧ |q.2 - q0.2| ≤ R) → ε < |θ q.1 q.2|}

/-- **Tao's triangles have the same-corner property** (from `tri_unique`). -/
theorem sameCorner_blackTris (θ : ℤ → ℤ → ℝ) (ε : ℝ) {R : ℕ} (hR : 1 ≤ R) : SameCorner ε (BlackTris θ ε R) := by
  refine ⟨fun Δ hΔ => by rw [hΔ.2.1]; refine abs_nonneg _, fun Δ₁ h₁ Δ₂ h₂ q hq₁ hq₂ => ?_⟩
  obtain ⟨hj₁, ht₁, hb₁, hw₁⟩ := h₁
  obtain ⟨hj₂, ht₂, hb₂, hw₂⟩ := h₂
  rw [ht₁] at hb₁ hw₁ hq₁
  rw [ht₂] at hb₂ hw₂ hq₂
  refine tri_unique hR hj₁ hj₂ hb₁ hb₂ hw₁ hw₂ hq₁ hq₂

end Riemann.Collatz.Tao.Black
