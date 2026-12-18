import Riemann.CollatzTaoVal

/-!
# Tao's Collatz paper, §3 and §5: first passage and the reduction to Theorem 1.6

Tao (arXiv 1909.03562). `Pass_x(N)` is the first point of the Syracuse orbit of `N` in `[1, x]`. `Log(2ℕ+1 ∩ [a, b])` is the
logarithmic law on odd integers. Proposition 1.11 says the first passage laws of `N_{x^α}` and `N_{x^{α²}}` nearly agree.
§3 derives Theorem 3.1 (and so Theorem 1.6) from Proposition 1.11 alone.

This file first states Proposition 1.11 as a hypothesis (`Prop111`) and carries out §3 from it. §5, which proves Prop 1.11 from
Props 1.9 and 1.14, comes later.

* `557`: `Reach`, `Pass`, `Low`, `reach_mono`, `low_of_le`, `reach_of_le`, **`pass_low_mono`** (the deterministic step of §3),
  `oddSet`, `mem_oddSet`, `Plog` (logarithmic probability), `Plog_nonneg`, `Plog_mono`, `Plog_le_one`, `Plog_and_ge`, the
  hypothesis `Prop111`, and **`B_step`**: under `Prop111`, `B(x^α) ≥ B(x) − C(x^{−c} + log^{−c} x)` for
  `B(x) = P(Reach_x(N_{x^α}) ∧ Syr_min(Pass_x(N_{x^α})) ≤ N₀)`.
-/

open Finset

namespace Riemann.Collatz.Tao.First

open Riemann.Collatz.Tao

/-! ## First passage, logarithmic laws, and the one-step inequality (`SESSION 557`) -/

/-- The Syracuse orbit of `N` reaches `[1, x]`. -/
def Reach (x : ℝ) (N : ℕ) : Prop := ∃ n, (syr^[n] N : ℝ) ≤ x

open Classical in
/-- Tao's first passage location `Pass_x(N)`: the first orbit point in `[1, x]`, or `1` if there is none. -/
noncomputable def Pass (x : ℝ) (N : ℕ) : ℕ := if h : Reach x N then syr^[Nat.find h] N else 1

/-- `Syr_min(N) ≤ N₀`: the Syracuse orbit of `N` reaches `N₀` or below. -/
def Low (N0 N : ℕ) : Prop := ∃ n, syr^[n] N ≤ N0

theorem reach_mono {x x' : ℝ} (h : x ≤ x') {N : ℕ} (hr : Reach x N) : Reach x' N := by
  obtain ⟨n, hn⟩ := hr; refine ⟨n, hn.trans h⟩

theorem low_of_le {N0 N : ℕ} (h : N ≤ N0) : Low N0 N := ⟨0, by simpa using h⟩

theorem reach_of_le {x : ℝ} {N : ℕ} (h : (N : ℝ) ≤ x) : Reach x N := ⟨0, by simpa using h⟩

/-- **The deterministic step of Tao's §3**: if the orbit reaches `[1,x]` and the first passage point there has a low orbit, the
same holds for any larger threshold `x' ≥ x`. -/
theorem pass_low_mono {x x' : ℝ} (hxx : x ≤ x') {N0 N : ℕ} (hr : Reach x N) (hl : Low N0 (Pass x N)) :
    Reach x' N ∧ Low N0 (Pass x' N) := by
  classical
  have hr' := reach_mono hxx hr
  refine ⟨hr', ?_⟩
  unfold Pass at hl ⊢
  rw [dif_pos hr] at hl
  rw [dif_pos hr']
  obtain ⟨m, hm⟩ := hl
  have hle : Nat.find hr' ≤ Nat.find hr := Nat.find_min' hr' ((Nat.find_spec hr).trans hxx)
  refine ⟨m + (Nat.find hr - Nat.find hr'), ?_⟩
  rw [← Function.iterate_add_apply, show m + (Nat.find hr - Nat.find hr') + Nat.find hr' = m + Nat.find hr by omega,
    Function.iterate_add_apply]
  refine hm

/-- The odd integers in `[a, b]`. -/
noncomputable def oddSet (a b : ℝ) : Finset ℕ := (range (⌊b⌋₊ + 1)).filter fun N => N % 2 = 1 ∧ a ≤ N

theorem mem_oddSet {a b : ℝ} (hb : 0 ≤ b) {N : ℕ} : N ∈ oddSet a b ↔ N % 2 = 1 ∧ a ≤ N ∧ (N : ℝ) ≤ b := by
  unfold oddSet
  rw [mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hb]
  tauto

open Classical in
/-- Probability of an event under Tao's logarithmic law `Log(2ℕ+1 ∩ [a, b])`. -/
noncomputable def Plog (a b : ℝ) (P : ℕ → Prop) : ℝ :=
  (∑ N ∈ oddSet a b, if P N then 1 / (N : ℝ) else 0) / ∑ N ∈ oddSet a b, 1 / (N : ℝ)

theorem Plog_nonneg (a b : ℝ) (P : ℕ → Prop) : 0 ≤ Plog a b P := by
  classical
  unfold Plog
  refine div_nonneg (sum_nonneg fun N _ => ?_) (sum_nonneg fun N _ => by positivity)
  split_ifs <;> positivity

theorem Plog_mono (a b : ℝ) {P Q : ℕ → Prop} (h : ∀ N, P N → Q N) : Plog a b P ≤ Plog a b Q := by
  classical
  unfold Plog
  refine div_le_div_of_nonneg_right (sum_le_sum fun N _ => ?_) (sum_nonneg fun N _ => by positivity)
  by_cases hP : P N
  · rw [if_pos hP, if_pos (h N hP)]
  · rw [if_neg hP]; split_ifs <;> positivity

theorem Plog_le_one (a b : ℝ) (P : ℕ → Prop) : Plog a b P ≤ 1 := by
  classical
  unfold Plog
  refine div_le_one_of_le₀ (sum_le_sum fun N _ => ?_) (sum_nonneg fun N _ => by positivity)
  by_cases hP : P N <;> simp [hP]

theorem Plog_and_ge (a b : ℝ) (P Q : ℕ → Prop) : Plog a b P - Plog a b (fun N => ¬Q N) ≤ Plog a b fun N => P N ∧ Q N := by
  classical
  unfold Plog
  rw [← sub_div]
  refine div_le_div_of_nonneg_right ?_ (sum_nonneg fun N _ => by positivity)
  rw [← sum_sub_distrib]
  refine sum_le_sum fun N _ => ?_
  by_cases hP : P N <;> by_cases hQ : Q N <;> simp [hP, hQ]

/-- **Tao's Proposition 1.11**, as a hypothesis (with `α` fixed and implied constants named): (1.19) for `y = x^α, x^{α²}`, and (1.20)
in the event form `|P(Pass_x(N_{x^α}) ∈ E) − P(Pass_x(N_{x^{α²}}) ∈ E)| ≤ C·log^{−c} x`. -/
def Prop111 (α : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C x0 : ℝ, ∀ x ≥ x0,
    Plog (x ^ α) (x ^ α ^ 2) (fun N => ¬Reach x N) ≤ C * x ^ (-c) ∧
    Plog (x ^ α ^ 2) (x ^ α ^ 3) (fun N => ¬Reach x N) ≤ C * x ^ (-c) ∧
    ∀ E : Set ℕ, |Plog (x ^ α) (x ^ α ^ 2) (fun N => Pass x N ∈ E) -
      Plog (x ^ α ^ 2) (x ^ α ^ 3) (fun N => Pass x N ∈ E)| ≤ C * Real.log x ^ (-c)

/-- **The one-step inequality of §3**: under Prop 1.11, `B(x^α) ≥ B(x) − C(x^{−c} + log^{−c} x)` where
`B(x) = P(Reach_x(N_{x^α}) ∧ Pass_x(N_{x^α}) ∈ E_{N₀})`. -/
theorem B_step {α : ℝ} (hα : 1 ≤ α) (h : Prop111 α) : ∃ c : ℝ, 0 < c ∧ ∃ C x0 : ℝ, ∀ x ≥ x0, 1 ≤ x → ∀ N0 : ℕ,
    Plog (x ^ α) (x ^ α ^ 2) (fun N => Reach x N ∧ Low N0 (Pass x N)) - C * (x ^ (-c) + Real.log x ^ (-c)) ≤
      Plog ((x ^ α) ^ α) ((x ^ α) ^ α ^ 2) (fun N => Reach (x ^ α) N ∧ Low N0 (Pass (x ^ α) N)) := by
  obtain ⟨c, hc, C, x0, hx⟩ := h
  refine ⟨c, hc, C, x0, fun x hx0 hx1 N0 => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hx x hx0
  have e1 : (x ^ α) ^ α = x ^ α ^ 2 := by rw [← Real.rpow_mul (by linarith)]; ring_nf
  have e2 : (x ^ α) ^ α ^ 2 = x ^ α ^ 3 := by rw [← Real.rpow_mul (by linarith)]; ring_nf
  rw [e1, e2]
  have hxa : x ≤ x ^ α := Real.self_le_rpow_of_one_le hx1 hα
  -- `P(Pass_x(N') ∈ E_{N₀}) ≥ P(Pass_x(N) ∈ E_{N₀}) − C log^{−c} x`
  have hE := h3 {M | Low N0 M}
  have hA : Plog (x ^ α) (x ^ α ^ 2) (fun N => Reach x N ∧ Low N0 (Pass x N)) ≤
      Plog (x ^ α) (x ^ α ^ 2) (fun N => Pass x N ∈ {M | Low N0 M}) :=
    Plog_mono _ _ fun N h => h.2
  have hB := Plog_and_ge (x ^ α ^ 2) (x ^ α ^ 3) (fun N => Pass x N ∈ {M | Low N0 M}) (Reach x)
  have hC : Plog (x ^ α ^ 2) (x ^ α ^ 3) (fun N => Pass x N ∈ {M | Low N0 M} ∧ Reach x N) ≤
      Plog (x ^ α ^ 2) (x ^ α ^ 3) (fun N => Reach (x ^ α) N ∧ Low N0 (Pass (x ^ α) N)) :=
    Plog_mono _ _ fun N hN => pass_low_mono hxa hN.2 hN.1
  have hcx : 0 ≤ C * x ^ (-c) := le_trans (Plog_nonneg _ _ _) h1
  rw [abs_le] at hE
  nlinarith [hE.1, hE.2]

end Riemann.Collatz.Tao.First
