import Riemann.CollatzTaoHold

/-!
# Tao's walk as a probability space (`SESSION 472`)

`Ω = ℕ → ℕ` carries `P = infinitePi Pascal`, so the coordinates `ω j = b_{j+1}` are i.i.d. with Tao's `Pascal` law (`pascalPMF`). The
finite recursions of `CollatzTaoBlack` and `CollatzTaoHold` (`QG`, `hold`, `pc`) are expectations over this walk. Tao's
Prop 7.8 argues with stopping times (first passage over a level) on this space, so the remaining proof needs it.

* `indep` (`iIndepFun_infinitePi`), `law_b`, `indep_B` (`B m = b_{[1,m]}` is independent of `b_{m+1}`), and **`law_B`**:
  `P(B_m = L) = Pascal^{∗m}(L)`.
* **`green`**: `P(b_{j+1} = 3, B_{j+1} = s + 3) = ¼ Pascal^{∗j}(s)`. This is the Green's function of the `Hold` renewal, as a probability.
* **`green_le`**: with `pc_succ_le_gauss`, the Green's function is `≪ j^{−1/2}(e^{−(s−4j)²/(cj)} + e^{−|s−4j|/c})`. This is Tao's
  Lemma 7.7 input.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Riemann.Collatz.Tao.Walk

open Riemann.Collatz.Tao.Hold

/-- The `Pascal` law as a `PMF`. -/
noncomputable def pascalPMF : PMF ℕ := ⟨fun b => ENNReal.ofReal (pascal b), by
  have h := (ENNReal.ofReal_tsum_of_nonneg pascal_nonneg Hold.hasSum_pascal.summable).symm
  rw [Hold.hasSum_pascal.tsum_eq, ENNReal.ofReal_one] at h
  rw [← h]; refine ENNReal.summable.hasSum⟩

/-- Tao's walk: `ω j = b_{j+1}`, i.i.d. `Pascal`. -/
noncomputable def P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => pascalPMF.toMeasure

instance : IsProbabilityMeasure P := by unfold P; infer_instance

theorem indep : iIndepFun (fun j (ω : ℕ → ℕ) => ω j) P :=
  iIndepFun_infinitePi (P := fun _ : ℕ => pascalPMF.toMeasure) (X := fun _ x => x) (fun _ => measurable_id)

theorem law_b (j s : ℕ) : P {ω | ω j = s} = ENNReal.ofReal (pascal s) := by
  have h := Measure.infinitePi_map_eval (fun _ : ℕ => pascalPMF.toMeasure) j
  have e : {ω : ℕ → ℕ | ω j = s} = (fun ω : ℕ → ℕ => ω j) ⁻¹' {s} := rfl
  rw [e, ← Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton s)]
  unfold P; rw [h, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s)]; rfl

/-- `B m = b_{[1,m]}`. -/
def B (m : ℕ) (ω : ℕ → ℕ) : ℕ := ∑ j ∈ range m, ω j

theorem measurable_B (m : ℕ) : Measurable (B m) := by
  unfold B; fun_prop

theorem indep_B (m : ℕ) : IndepFun (B m) (fun ω : ℕ → ℕ => ω m) P := by
  have h := indep.indepFun_finsetSum_of_notMem (fun j => measurable_pi_apply j) (s := range m) (i := m)
    (by simp)
  have e : (∑ j ∈ range m, fun ω : ℕ → ℕ => ω j) = B m := by
    funext ω; simp [B, Finset.sum_apply]
  rwa [e] at h

/-- **The law of `b_{[1,m]}`**: `P(B_m = L) = Pascal^{∗m}(L)`. -/
theorem law_B : ∀ m L, P {ω | B m ω = L} = ENNReal.ofReal (pc m L)
  | 0, L => by
    by_cases h : L = 0
    · subst h; simp [B, pc]
    · have : {ω : ℕ → ℕ | B 0 ω = L} = ∅ := by
        ext ω; simp [B]; omega
      simp [this, pc, h]
  | m + 1, L => by
    have hset : {ω : ℕ → ℕ | B (m + 1) ω = L} =
        ⋃ kl ∈ antidiagonal L, ({ω : ℕ → ℕ | ω m = kl.1} ∩ {ω | B m ω = kl.2}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.HasAntidiagonal.mem_antidiagonal, exists_prop,
        Prod.exists]
      constructor
      · intro h; refine ⟨ω m, B m ω, ?_, rfl, rfl⟩
        rw [← h]; simp [B, Finset.sum_range_succ, add_comm]
      · rintro ⟨a, c, hac, ha, hc⟩
        rw [← hac, ← ha, ← hc]; simp [B, Finset.sum_range_succ, add_comm]
    rw [hset, measure_biUnion_finset]
    · have hi := indep_B m
      have hterm : ∀ kl ∈ antidiagonal L, P ({ω : ℕ → ℕ | ω m = kl.1} ∩ {ω | B m ω = kl.2}) =
          ENNReal.ofReal (pascal kl.1 * pc m kl.2) := by
        intro kl _
        have := hi.measure_inter_preimage_eq_mul {kl.2} {kl.1} (measurableSet_singleton _) (measurableSet_singleton _)
        have e1 : {ω : ℕ → ℕ | ω m = kl.1} ∩ {ω | B m ω = kl.2} = B m ⁻¹' {kl.2} ∩ (fun ω : ℕ → ℕ => ω m) ⁻¹' {kl.1} := by
          ext ω; simp [and_comm]
        rw [e1, this]
        have e2 : B m ⁻¹' {kl.2} = {ω | B m ω = kl.2} := rfl
        have e3 : (fun ω : ℕ → ℕ => ω m) ⁻¹' {kl.1} = {ω | ω m = kl.1} := rfl
        rw [e2, e3, law_B m, law_b, ENNReal.ofReal_mul (pascal_nonneg _), mul_comm]
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg]
      · rfl
      · intro kl _; refine mul_nonneg (pascal_nonneg _) ?_
        rcases m with _ | m
        · simp only [pc]; split_ifs <;> norm_num
        · rw [pc_succ]; positivity
    · intro x hx y hy hxy
      simp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hy' := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
      apply hxy
      simp only [Set.mem_ofPred_eq] at h1 h2 h3 h4
      ext <;> omega
    · intro kl _
      refine (measurableSet_singleton _ |>.preimage (measurable_pi_apply m)).inter
        (measurableSet_singleton _ |>.preimage (measurable_B m))


/-- **The `Hold`-renewal Green's function**: `(j+1, s+3)` is a renewal point (`b_{j+1} = 3`, `b_{[1,j+1]} = s+3`) with probability
`¼ Pascal^{∗j}(s)`. -/
theorem green (j s : ℕ) : P {ω | ω j = 3 ∧ B (j + 1) ω = s + 3} = ENNReal.ofReal (1 / 4 * pc j s) := by
  have e : {ω : ℕ → ℕ | ω j = 3 ∧ B (j + 1) ω = s + 3} = B j ⁻¹' {s} ∩ (fun ω : ℕ → ℕ => ω j) ⁻¹' {3} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, B, Finset.sum_range_succ]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩; refine ⟨h2, by omega⟩
  rw [e, (indep_B j).measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) (measurableSet_singleton _)]
  have e2 : B j ⁻¹' {s} = {ω | B j ω = s} := rfl
  have e3 : (fun ω : ℕ → ℕ => ω j) ⁻¹' {3} = {ω | ω j = 3} := rfl
  have hp3 : pascal 3 = 1 / 4 := by norm_num [pascal]
  have hpc : 0 ≤ pc j s := by
    rcases j with _ | j
    · simp only [pc]; split_ifs <;> norm_num
    · rw [pc_succ]; positivity
  rw [e2, e3, law_B, law_b, hp3, ← ENNReal.ofReal_mul hpc, mul_comm]

/-- **Tao's Lemma 7.7 input, as a probability**: `P((m+2, L+4)` is a renewal point`) ≤ (1/(4√(2m+2)))(e^{−(L−2k)²/(8k)} + e^{−|L−2k|/8})`,
`k = 2m+1`. The renewal is centred at `l ≈ 4j`. -/
theorem green_le (m L : ℕ) :
    P {ω | ω (m + 1) = 3 ∧ B (m + 2) ω = L + 1 + 3} ≤ ENNReal.ofReal (1 / 4 * (1 / Real.sqrt (2 * m + 2) *
      (Real.exp (-(((L : ℝ) - 2 * (2 * m + 1)) ^ 2 / (8 * (2 * m + 1)))) +
        Real.exp (-(|(L : ℝ) - 2 * (2 * m + 1)| / 8))))) := by
  rw [green]
  refine ENNReal.ofReal_le_ofReal ?_
  have := pc_succ_le_gauss m L
  linarith

end Riemann.Collatz.Tao.Walk
