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
* `558`: `tele_seq`, `rpow_neg_le_log_rpow_neg`, `chain_err_le` (`Σ_j ((z^{α^j})^{−c} + log^{−c} z^{α^j}) ≤ 2/(1−α^{−c})·log^{−c} z`),
  `Bf`, and **`B_chain`**: under `Prop111 α` with `α > 1`, `B(z^{α^k}) ≥ B(z) − C·log^{−c} z` for all `k` and `N₀`, once `z` is large.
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

/-! ## The chain of §3 (`SESSION 558`) -/

theorem tele_seq {B e : ℕ → ℝ} (h : ∀ j, B j - e j ≤ B (j + 1)) : ∀ k, B 0 - ∑ j ∈ range k, e j ≤ B k
  | 0 => by simp
  | k + 1 => by
    have := tele_seq h k
    rw [sum_range_succ]; linarith [h k]

theorem rpow_neg_le_log_rpow_neg {t c : ℝ} (ht : 1 < t) (hc : 0 < c) : t ^ (-c) ≤ Real.log t ^ (-c) :=
  Real.rpow_le_rpow_of_nonpos (Real.log_pos ht) (Real.log_le_sub_one_of_pos (by linarith) |>.trans (by linarith))
    (by linarith)

/-- **The error sum along the chain** `z, z^α, z^{α²}, …` is `≪ log^{−c} z`. -/
theorem chain_err_le {α c z : ℝ} (hα : 1 < α) (hc : 0 < c) (hz : Real.exp 1 ≤ z) (k : ℕ) :
    ∑ j ∈ range k, ((z ^ α ^ j) ^ (-c) + Real.log (z ^ α ^ j) ^ (-c)) ≤
      2 / (1 - α ^ (-c)) * Real.log z ^ (-c) := by
  have hz1 : 1 < z := lt_of_lt_of_le (by have := Real.add_one_le_exp 1; linarith) hz
  have hlz : 1 ≤ Real.log z := by rw [← Real.log_exp 1]; refine Real.log_le_log (Real.exp_pos 1) hz
  have hlz0 : 0 < Real.log z := by linarith
  have hr0 : 0 < α ^ (-c) := Real.rpow_pos_of_pos (by linarith) _
  have hr1 : α ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hα (by linarith)
  have hterm : ∀ j : ℕ, (z ^ α ^ j) ^ (-c) + Real.log (z ^ α ^ j) ^ (-c) ≤ 2 * (Real.log z ^ (-c) * (α ^ (-c)) ^ j) := by
    intro j
    have hαj : (1 : ℝ) ≤ α ^ j := one_le_pow₀ hα.le
    have hzj : 1 < z ^ α ^ j := Real.one_lt_rpow hz1 (by linarith)
    have hlog : Real.log (z ^ α ^ j) = α ^ j * Real.log z := Real.log_rpow (by linarith) _
    have h1 := rpow_neg_le_log_rpow_neg hzj hc
    have h2 : Real.log (z ^ α ^ j) ^ (-c) = Real.log z ^ (-c) * (α ^ (-c)) ^ j := by
      rw [hlog, Real.mul_rpow (by positivity) hlz0.le, mul_comm, ← Real.rpow_natCast, ← Real.rpow_natCast (α ^ (-c)),
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), show (j : ℝ) * -c = -c * j by ring]
    linarith
  calc ∑ j ∈ range k, ((z ^ α ^ j) ^ (-c) + Real.log (z ^ α ^ j) ^ (-c))
      ≤ ∑ j ∈ range k, 2 * (Real.log z ^ (-c) * (α ^ (-c)) ^ j) := sum_le_sum fun j _ => hterm j
    _ = 2 * Real.log z ^ (-c) * ∑ j ∈ range k, (α ^ (-c)) ^ j := by
        rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
    _ ≤ 2 * Real.log z ^ (-c) * (1 / (1 - α ^ (-c))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : 0 < 1 - α ^ (-c) := by linarith
        have e : ∑ j ∈ range k, (α ^ (-c)) ^ j = (1 - (α ^ (-c)) ^ k) / (1 - α ^ (-c)) := by
          rw [geom_sum_eq hr1.ne]
          have h2 : α ^ (-c) - 1 ≠ 0 := by linarith
          rw [div_eq_div_iff h2 h1.ne']; ring
        rw [e]
        refine div_le_div_of_nonneg_right ?_ h1.le
        have : 0 ≤ (α ^ (-c)) ^ k := by positivity
        linarith
    _ = 2 / (1 - α ^ (-c)) * Real.log z ^ (-c) := by ring

/-- `B(t) = P(Reach_t(N_{t^α}) ∧ Syr_min(Pass_t(N_{t^α})) ≤ N₀)`. -/
noncomputable def Bf (α : ℝ) (N0 : ℕ) (t : ℝ) : ℝ :=
  Plog (t ^ α) (t ^ α ^ 2) fun N => Reach t N ∧ Low N0 (Pass t N)

/-- **The chain of §3**: under Prop 1.11, `B(z^{α^k}) ≥ B(z) − C·log^{−c} z` for every `k`, once `z` is large. -/
theorem B_chain {α : ℝ} (hα : 1 < α) (h : Prop111 α) : ∃ c : ℝ, 0 < c ∧ ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ z ≥ x0,
    Real.exp 1 ≤ z → ∀ (N0 k : ℕ), Bf α N0 z - C * Real.log z ^ (-c) ≤ Bf α N0 (z ^ α ^ k) := by
  obtain ⟨c, hc, C, x0, hstep⟩ := B_step hα.le h
  refine ⟨c, hc, max C 0 * (2 / (1 - α ^ (-c))), x0, ?_, fun z hz0 hze N0 k => ?_⟩
  · have hr1 : α ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hα (by linarith)
    have : 0 < 1 - α ^ (-c) := by linarith
    positivity
  have hz1 : 1 < z := lt_of_lt_of_le (by have := Real.add_one_le_exp 1; linarith) hze
  have hzj : ∀ j : ℕ, z ≤ z ^ α ^ j := fun j => Real.self_le_rpow_of_one_le hz1.le (one_le_pow₀ hα.le)
  have hnext : ∀ j : ℕ, (z ^ α ^ j) ^ α = z ^ α ^ (j + 1) := by
    intro j; rw [← Real.rpow_mul (by linarith), pow_succ]
  have ht := tele_seq (B := fun j => Bf α N0 (z ^ α ^ j))
    (e := fun j => C * ((z ^ α ^ j) ^ (-c) + Real.log (z ^ α ^ j) ^ (-c))) (fun j => by
      have := hstep (z ^ α ^ j) (le_trans hz0 (hzj j)) (by linarith [hzj j]) N0
      rw [hnext j] at this
      unfold Bf; rw [← hnext j] at this ⊢; refine this) k
  simp only [pow_zero, Real.rpow_one] at ht
  have herr := chain_err_le hα hc hze k
  have hpos : ∀ j, 0 ≤ (z ^ α ^ j) ^ (-c) + Real.log (z ^ α ^ j) ^ (-c) := fun j => by
    have := Real.log_nonneg (show (1 : ℝ) ≤ z ^ α ^ j by linarith [hzj j])
    positivity
  have hS : ∑ j ∈ range k, C * ((z ^ α ^ j) ^ (-c) + Real.log (z ^ α ^ j) ^ (-c)) ≤
      max C 0 * (2 / (1 - α ^ (-c))) * Real.log z ^ (-c) := by
    rw [← mul_sum, mul_assoc]
    calc C * ∑ j ∈ range k, ((z ^ α ^ j) ^ (-c) + Real.log (z ^ α ^ j) ^ (-c))
        ≤ max C 0 * ∑ j ∈ range k, ((z ^ α ^ j) ^ (-c) + Real.log (z ^ α ^ j) ^ (-c)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sum_nonneg fun j _ => hpos j)
      _ ≤ max C 0 * (2 / (1 - α ^ (-c)) * Real.log z ^ (-c)) :=
          mul_le_mul_of_nonneg_left herr (le_max_right _ _)
  linarith

end Riemann.Collatz.Tao.First
