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
* `559`: `oddSet_nonempty`, `Plog_add_compl`, `Plog_eq_zero`, `low_of_pass`, `pass_le`, `log_rpow_neg_le`, and **`thm31_block`**:
  under `Prop111 α` with `α > 1`, `P(Syr_min(N) > N₀) ≤ C·log^{−c} N₀` for `N ~ Log(2ℕ+1 ∩ [x, x^α])`, uniformly in `x ≥ 2`
  and `N₀ ≥ 2` (Tao's Theorem 3.1, first part).
* `560`: `sum_Icc_inv_le` (`Σ_{a≤m≤b} 1/m ≤ 1/a + log(b/a)`), `oddSet_mass_le`, `num_le_Plog_mul`, `sum_le_sum_cover`,
  `log_two_rpow`, and **`thm31_odd`**: under `Prop111 α`, the odd `m ≤ X` with `Syr_min(m) > N₀` have weight
  `Σ 1/m ≤ C·log^{−c} N₀·(1 + log X)` (Tao's Theorem 3.1, second part, for odd `m`).
* `561`: `CLow`, `clow_of_low`, `clow_two_pow_mul`, `sum_le_sum_param`, `bad_le_two_odd` (even `N` through their odd parts),
  `log_succ_le_sum_Icc`, `sum_Icc_one_le`, and **`tao_of_prop111`**: for any `α > 1`, `Prop111 α → TaoAlmostBounded`.
  Tao's Theorem 1.3 therefore rests on Proposition 1.11 alone.
* `562` (§5 begun): `vvec` (valuation vector of the first `n` Syracuse steps), `padicVal_pos_of_odd`, `syr_iterate_odd`,
  `matches_vvec`, `F_le` (`F l ≤ 3^{|l|}·2^{Σl}`), **`syr_iterate_le`** (`2^{|a|}·Syr^n N ≤ 3^n(N + 2^{|a|})`),
  `vvec_eq_of_matches`, `sum_PN_eq` (valuation events as sums of `PN`).
* `563`: `Pr_vsum_lt` (`P(Σ(b_i+1) < k) ≤ (7/13)^n(10/7)^k`), `rho17`, `rho17_nonneg`, `rho17_lt_one`, and **`Pr_vsum_lt_rho`**:
  `10k ≤ 17n` gives `P(Σ(b_i+1) < k) ≤ ρ^n` with `ρ = (10^{17}/(13^{10}·7^7))^{1/10} < 1`.
* `564`: `prog_sum_bounds` (telescoping bounds for `Σ_{i≤m} 1/(r+Mi)`), and **`class_sum_bounds`**: for odd `c < M`, `M` even,
  `M ≤ a` and `a + M ≤ b`, the odd `N ∈ [a,b]` with `N ≡ c (mod M)` satisfy `|Σ 1/N − log(b/a)/M| ≤ 1/a`.
* `565`: `card_odd_range_two_mul`, and **`delta_le`**: the total-variation error of `N mod 2^k` under the logarithmic weight on
  `[a, b]` (Prop 1.9's `δ`) is at most `2^k/(a·W)`, `W` the block mass, for `k ≥ 1`, `2^k ≤ a` and `a + 2^k ≤ b`.
* `566`: **`reach_of_vsum`** (valuation sum `≥ κ`, `N ≤ b` and `3^n(b/2^κ + 1) ≤ x` give `Reach x N`) and **`plog_small_le`**
  (under `Plog a b`, `P(valuation sum < κ) ≤ ρ^n + 2·2^{3n}/(aW) + 2(8/9)^n` for `10κ ≤ 17n`, combining `sum_PN_eq`, `prop19`,
  `delta_le` and `Pr_vsum_lt_rho`).
* `567`: `rho17_le`, `eight_ninths_le`, `pow_le_P`, `three_pow_le_P`, `three_div_two_le_P`, `exists_n_119`, **`eq119_block`**
  (for `1 < α`, `α³ ≤ 201/200`, `x ≤ y ≤ x^{α²}`: `Plog y y^α (¬Reach x) ≤ 6x^{−1/1000}`) and **`eq119`** (Tao's (1.19), in the form
  of the first two clauses of `Prop111`).
* `568` ((1.20) begun): `inv_one_sub_sq_le_exp`, `Pr_Ssum_upper`, `Pr_Ssum_lower` (`exp(2(j+1)δ² − λδ/2)` and
  `exp(2(j+1)δ² − λδ)` tails), and **`Pr_Ssum_dev`** (Tao's Lemma 2.2: `P(|Ssum − 2(j+1)| ≥ λ) ≤ 2exp(−λ²/(32(j+1)))` for
  `0 ≤ λ ≤ 4(j+1)`).
* `569`: `Pr_Ssum_dev_n`, **`Pr_dev_uniform`** (model (5.12): some partial sum deviates by `≥ λ` with probability
  `≤ 2n·exp(−λ²/(32n))`, `0 ≤ λ ≤ 4n`), `Pr_add_compl`, and **`plog_event_le`** (an event of `vvec n N` with complement in a
  finite set has `Plog ≤ P_{Geom} + 2·2^k/(aW) + 2·3^n(2/3)^k`).
* `570`: `syr_iterate_ge` (`3^n N ≤ 2^{|a|} Syr^n N`), `vsum_eq_Ssum`, **`syr_track`**
  (`(3^j/2^s) N ≤ Syr^j N ≤ (3^j/2^s) N + 3^j`), `DevEv`, and **`plog_dev_le`** (Tao's (5.12) on a logarithmic block).
* `571`: `matches_of_affine`, **`vvec_syr_iff`** (for odd `N`, `M`: `vvec n N = a ∧ Syr^n N = M` iff
  `3^n N + F(a) = 2^{|a|} M`, both directions in `First.vvec_syr_iff`), and `vvec_syr_unique` (at most one `N` per pair
  `(a, M)`).
* `572`: `FirstAt`, `pass_of_firstAt`, `firstAt_find`, `firstAt_unique`, `InE'` (Tao's `E'` with window factor `Λ`),
  **`window_iff`** (Prop 5.2's event identity, deterministic: under tracking within `Γ` up to step `n ≥ m₀ ≥ 1` and
  `(4/3)Γ² ≤ Λ`, `ΛΓ² < (4/3)^{m₀}`, first passage at `n` into `E` matches `Syr^{n−m₀} N ∈ E'`, both directions in
  `First.window_iff`), and **`track_of_not_dev`** (Tao's (5.14): off `DevEv λ`, tracking within `2^{λ+1}` for `N ≥ 4^{n₀}`).
* `573`: `Plog_congr`, `Plog_eq_sum` (a disjoint union splits `Plog`), `dev_prefix`, `pass_iff_window` (deterministic: under
  tracking and `Γ(4/3)^{m₀}x < N ≤ (4/3)^{n₀}x/Γ`, `Pass ∈ E` is a unique window event over `n ∈ [m₀, n₀]`, both directions in
  `First.pass_iff_window`), and **`plog_pass_window`** (Prop 5.2 before the sum over `a`: `Plog(Pass ∈ E)` lies between
  `Σ_n Plog(Syr^{n−m₀} ∈ E' ∧ ¬Dev)` and that sum plus `Plog(Dev)`).
* `574`: `mem_box_of_not_dev` (extracted from `plog_dev_le`), `Plog_eq_sum` over any index type, **`plog_point`** (the mass of
  `{vvec k N = v ∧ Syr^k N = M}` is `3^k/(2^{|v|}M − F(v))` over the normaliser when the block holds the affine preimage,
  else `0`), and **`plog_split_aM`** (`P(Syr^k ∈ E' ∧ ¬Dev_k)` as a finite sum of those masses).
* `575`: **`preimage_iff`** (Tao's (5.18): a preimage exists iff `M` reduces to `syracValue k v` mod `3^k` and
  `F(v) ≤ 2^{|v|}M`, both directions in `First.preimage_iff`), **`plog_point_le`** (mass `≤ [M ≡ syracValue] 3^k/(2^{|v|}M − F)`
  over the normaliser) and **`plog_point_eq`** (equality when the preimage lies in the block).
* `576`: `weight_eq_vlist`, **`inv_affine_bounds`** (`3^k2^{−s}/M ≤ 3^k/(2^sM − F) ≤ (1 + 2·3^k/M)3^k2^{−s}/M`),
  `sum_filter_product`, `cfun` (Tao's `c_n` over the finite range of `E'`), and **`plog_window_le`**
  (`P(Syr^k ∈ E' ∧ ¬Dev_k) ≤ (1 + 2·3^k/M₋)W^{−1} Σ_{v∉Dev} weight(v)·c(syracValue k v)`).
* `577`: **`plog_window_ge`** (lower half of (5.20), for congruent pairs whose preimage lies in the block), `glaw_true`, and
  **`tsum_weight_syrac`** (`E g(syracValue k v) = Σ_X g(X)·glaw k X`, which aligns the orientation for `prop114`).
* `578`: `div_le_log_div_sub`, **`harmonic_ap_le`** (Tao's (5.25): `q Σ_{M≡r (q), M∈[M₀,M₁]} 1/M ≤ q/M₀ + log(M₁/M₀)`), and
  **`cfun_le`** (`c(X) ≤ 3^kΛ/((4/3)^{m₀}x) + 2 log Λ`, which stands in for Lemma 5.3).
* `579`: `Zval` (Tao's `Z`), `cfun_nonneg`, **`sum_cfun_avgm`** (the `m₀`-average of the `c`-sum is `Z`, independent of `k`),
  **`sum_cfun_glaw_sub_Z`** (`|Σ_X c(X)P(X_k = X) − Z| ≤ B·Osc_{m₀,k}`), `notDev_sum_close`, and **`notDev_sum_sub_Z`**
  (`|Σ_{v∉Dev} weight(v)c(syracValue k v) − Z| ≤ B(P(Dev_k) + Osc_{m₀,k})`).
* `580`: `plog_dev_shift` (moving `Dev` from `vvec n₀` to a prefix costs `≤ P(Dev_{n₀})`) and **`pass_assembly`** (with `R` the
  steps that can carry mass and `I ⊆ R` those with preimages in the block: `#I(W^{−1}(Z − ε) − P(Dev)) ≤ P(Pass ∈ E) ≤
  #R(1 + δ)W^{−1}(Z + ε) + P(Dev)`).
* `581`: `pow_bounds_of_not_dev` (`2^{|v|} ≤ 2^λ4^k`, `4^k ≤ 2^λ2^{|v|}` off `Dev`), **`window_location`** (off `Dev_{n₀}`,
  `Syr^{n−m₀}N ∈ E'` forces `N ≤ ΓΛ(4/3)^n x ≤ Γ²Λ²N`, which gives the vanishing set for `pass_assembly`), and **`preimage_window`**
  (for `ΓΛa ≤ (4/3)^n x ≤ b/(ΓΛ)`, every preimage lies in `[3^k a, 3^k b]` after scaling, which gives the `hwin` hypothesis).
* `582`: **`pass_block`** (`pass_assembly` with `R`, `I` the passage steps `n ∈ [2m₀, n₀]` where `(4/3)^n x` lies in the block
  up to `ΓΛ`, hypotheses `hvan` and `hwin` discharged), `card_le_of_mem_Icc_real`, `card_ge_of_Icc_real`, `le_pow43_iff` and
  `pow43_le_iff` (counting naturals in a real interval, and turning `(4/3)^n x` bounds into bounds on `n`).
* `583`: `oddSet_mass_near` (`|W − log(b/a)/2| ≤ 1/a`), `card_inner_ge` and `card_outer_le` (the two step counts within
  `(2 log G)/log(4/3) + 1` of `log(b/a)/log(4/3)`), and **`approx_of_sandwich`** (the bounds of `pass_block` give
  `|P − κZ| ≤ κ(ε + δ(B + ε)) + D(1 + δ)(B + ε)/W + (1 + R_max)P(Dev)` when both counts are within `D` of `κW`).
* `584`: `Zval_nonneg`, `Zval_le` (`Z ≤ B`, as an average of `c`), and **`pass_block_approx`** (one block:
  `|P(Pass ∈ E) − κZ| ≤ κ(ε + δ(B + ε)) + D(1 + δ)(B + ε)/W₀ + (n₀ + 2)P(Dev)`, with `Z` independent of the block).
* `585`: `pass_block_approx` restated. `Z` is now bounded through the block itself (`Z ≤ log(4/3) + W·P(Dev) + ε`, from the
  lower half of the sandwich and `P ≤ 1`, given `2D ≤ κW₀`) instead of by the sup bound `B` on `c`.
* `586`: Tao's parameters `lamP` (`λ = log^{3/5} x`), `LamP` (`Λ = 2Γ²`), `n0P` ((5.1)), `m0P` ((5.2)), the regime `TaoBig`,
  and the size hypotheses of `pass_block_approx` for every block `[x^β, x^{βα}]` with `α ≤ β`, `βα ≤ α³ ≤ 201/200`
  (`sz_m0`, `sz_hm`, `sz_ha4`, `sz_h2m`, `sz_hb`, `sz_ha2`, `sz_hab`, `sz_hMlo`, `sz_hlo`, `sz_hhi`, `sz_hW0`, `sz_hD2`).
* `587`: `tao_hB` (`c ≤ 1 + 2 log Λ`), `tao_lam_le` (`λ ≤ 4m₀`), `dev_tail_mono`, **`tao_hε`** (`ε = B(2n₀e^{−λ²/(32n₀)} + K/m₀)`
  with `K` from Prop 1.14) and **`tao_Pd`** (`P(Dev_{n₀}) ≤ 2n₀e^{−λ²/(32n₀)} + 2·16^{n₀}/(aW) + 2(16/27)^{n₀}`).
* `588`: `block_arith` and **`tao_block`** (an absolute `K` such that, in the regime `TaoBig` plus four smallness conditions,
  each block has `|P(Pass ∈ E) − κZ| ≤ (600 + 4800K)(λ + 2)/((α − 1) log x)`).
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

/-! ## Theorem 3.1, first part, from Prop 1.11 (`SESSION 559`) -/

theorem oddSet_nonempty {a b : ℝ} (ha : 0 ≤ a) (hab : a + 2 ≤ b) : (oddSet a b).Nonempty := by
  set m := ⌈a⌉₊ with hm
  have hm1 : a ≤ m := Nat.le_ceil a
  have hm2 : (m : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
  have hb0 : 0 ≤ b := by linarith
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · refine ⟨m + 1, (mem_oddSet hb0).mpr ⟨by omega, by push_cast; linarith, by push_cast; linarith⟩⟩
  · refine ⟨m, (mem_oddSet hb0).mpr ⟨h1, hm1, by linarith⟩⟩

open Classical in
theorem Plog_add_compl (a b : ℝ) (P : ℕ → Prop) (hne : (oddSet a b).Nonempty) :
    Plog a b P + Plog a b (fun N => ¬P N) = 1 := by
  unfold Plog
  have hS : 0 < ∑ N ∈ oddSet a b, 1 / (N : ℝ) := by
    obtain ⟨N0, hN0⟩ := hne
    have hpos : ∀ N ∈ oddSet a b, 0 < 1 / (N : ℝ) := by
      intro N hN
      have : N % 2 = 1 := (mem_filter.mp hN).2.1
      have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      positivity
    refine sum_pos hpos ⟨N0, hN0⟩
  rw [← add_div, ← sum_add_distrib, div_eq_one_iff_eq hS.ne']
  refine sum_congr rfl fun N _ => by by_cases h : P N <;> simp [h]

theorem Plog_eq_zero {a b : ℝ} {P : ℕ → Prop} (h : ∀ N ∈ oddSet a b, ¬P N) : Plog a b P = 0 := by
  classical
  unfold Plog
  rw [sum_eq_zero fun N hN => if_neg (h N hN), zero_div]

/-- The first passage point lies on the orbit. -/
theorem low_of_pass {x : ℝ} {N0 N : ℕ} (hr : Reach x N) (hl : Low N0 (Pass x N)) : Low N0 N := by
  classical
  unfold Pass at hl
  rw [dif_pos hr] at hl
  obtain ⟨m, hm⟩ := hl
  refine ⟨m + Nat.find hr, ?_⟩
  rw [Function.iterate_add_apply]; refine hm

theorem pass_le {x : ℝ} {N : ℕ} (hr : Reach x N) : (Pass x N : ℝ) ≤ x := by
  classical
  unfold Pass; rw [dif_pos hr]; refine Nat.find_spec hr

theorem log_rpow_neg_le {L L0 c a : ℝ} (hL0 : 0 < L0) (ha : 0 < a) (hL : L0 / a ≤ L) (hc : 0 ≤ c) :
    L ^ (-c) ≤ a ^ c * L0 ^ (-c) := by
  have hLp : 0 < L0 / a := by positivity
  calc L ^ (-c) ≤ (L0 / a) ^ (-c) := Real.rpow_le_rpow_of_nonpos hLp hL (by linarith)
    _ = a ^ c * L0 ^ (-c) := by
        rw [Real.div_rpow hL0.le ha.le, Real.rpow_neg ha.le, div_inv_eq_mul, mul_comm]

set_option maxHeartbeats 1000000 in
/-- **Tao's Theorem 3.1, first part** (from Prop 1.11): `P(Syr_min(N_x) > N₀) ≪ log^{−c} N₀`, `N_x ≡ Log(2ℕ+1 ∩ [x, x^α])`. -/
theorem thm31_block {α : ℝ} (hα : 1 < α) (h : Prop111 α) : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ N0 : ℕ, 2 ≤ N0 → ∀ x : ℝ, 2 ≤ x → Plog x (x ^ α) (fun N => ¬Low N0 N) ≤ C * Real.log N0 ^ (-c) := by
  obtain ⟨c1, hc1, C1, x1, hC1, hchain⟩ := B_chain hα h
  obtain ⟨c2, hc2, C2, x2, hx2⟩ := h
  set cm := min c1 c2 with hcm
  have hcm0 : 0 < cm := lt_min hc1 hc2
  have hα0 : 0 < α := by linarith
  set X := max (max x1 x2) (max (Real.exp 1) ((2 : ℝ) ^ (1 / (α - 1)) + 2)) with hX
  have hXe : Real.exp 1 ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hX1 : 1 < X := lt_of_lt_of_le (by have := Real.add_one_le_exp 1; linarith) hXe
  have hX3 : 1 < X ^ α ^ 3 := Real.one_lt_rpow hX1 (by positivity)
  set K := Real.log (X ^ α ^ 3) with hK
  have hK0 : 0 < K := Real.log_pos hX3
  set C := max ((C1 + max C2 0) * α ^ (3 * cm)) (K ^ cm) with hC
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_right _ _)
  refine ⟨cm, hcm0, C, hC0, fun N0 hN0 x hx => ?_⟩
  have hN0R : (2 : ℝ) ≤ N0 := by exact_mod_cast hN0
  have hL0 : 0 < Real.log N0 := Real.log_pos (by linarith)
  have hRHS : 0 ≤ C * Real.log N0 ^ (-cm) := mul_nonneg hC0 (Real.rpow_nonneg hL0.le _)
  -- small `N₀`
  by_cases hsmall : (N0 : ℝ) < X ^ α ^ 3
  · refine le_trans (Plog_le_one _ _ _) ?_
    have hlog : Real.log N0 ≤ K := Real.log_le_log (by linarith) hsmall.le
    have h1 : K ^ (-cm) ≤ Real.log N0 ^ (-cm) := Real.rpow_le_rpow_of_nonpos hL0 hlog (by linarith)
    have h2 : K ^ cm * K ^ (-cm) = 1 := by rw [← Real.rpow_add hK0]; simp
    calc (1 : ℝ) = K ^ cm * K ^ (-cm) := h2.symm
      _ ≤ C * Real.log N0 ^ (-cm) :=
          mul_le_mul (le_max_right _ _) h1 (Real.rpow_nonneg hK0.le _) hC0
  push Not at hsmall
  have hx0 : 0 < x := by linarith
  -- trivial case `x^α ≤ N₀`
  by_cases htriv : x ^ α ≤ N0
  · rw [Plog_eq_zero fun N hN => ?_]; refine hRHS
    have := ((mem_oddSet (by positivity)).mp hN).2.2
    push Not; refine low_of_le (by exact_mod_cast this.trans htriv)
  push Not at htriv
  -- the choice of `k`
  set ℓ := Real.log x with hℓ
  set Lam := Real.log N0 with hLam
  have hℓ0 : 0 < ℓ := Real.log_pos (by linarith)
  have hαℓ : Lam < α * ℓ := by
    have := Real.log_lt_log (by positivity) htriv
    rwa [Real.log_rpow hx0] at this
  have hex : ∃ k : ℕ, ℓ ≤ α ^ k * (Lam / α ^ 2) := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (ℓ / (Lam / α ^ 2)) hα
    refine ⟨k, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hk; linarith
  classical
  set k := Nat.find hex with hkdef
  have hkP : ℓ ≤ α ^ k * (Lam / α ^ 2) := Nat.find_spec hex
  have hk1 : 1 ≤ k := by
    by_contra h0; push Not at h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, one_mul] at hkP
    have : α * ℓ ≤ α * (Lam / α ^ 2) := mul_le_mul_of_nonneg_left hkP hα0.le
    have e : α * (Lam / α ^ 2) = Lam / α := by field_simp
    rw [e] at this
    have : Lam / α < Lam := div_lt_self hL0 hα
    linarith
  have hkm : ¬ℓ ≤ α ^ (k - 1) * (Lam / α ^ 2) := Nat.find_min hex (by omega)
  push Not at hkm
  set z := x ^ (α ^ k)⁻¹ with hz
  have hαk : 0 < α ^ k := by positivity
  have hlogz : Real.log z = ℓ / α ^ k := by rw [hz, Real.log_rpow hx0]; ring
  have hz0 : 0 < z := by positivity
  -- `log z ≥ λ₀/α³` and `α² log z ≤ λ₀`
  have hlz_lo : Lam / α ^ 3 ≤ Real.log z := by
    rw [hlogz, le_div_iff₀ hαk]
    have e : α ^ k = α ^ (k - 1) * α := by rw [← pow_succ]; congr 1; omega
    rw [e]
    have : α ^ (k - 1) * (Lam / α ^ 2) = Lam / α ^ 3 * (α ^ (k - 1) * α) := by field_simp
    linarith
  have hlz_hi : α ^ 2 * Real.log z ≤ Lam := by
    rw [hlogz]
    have : ℓ / α ^ k ≤ Lam / α ^ 2 := by rw [div_le_iff₀ hαk]; linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ α ^ 2)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have hzX : X ≤ z := by
    have hlX : Real.log X ≤ Real.log z := by
      have h3 : Real.log (X ^ α ^ 3) ≤ Lam := Real.log_le_log (by positivity) hsmall
      rw [Real.log_rpow (by linarith)] at h3
      have : Real.log X ≤ Lam / α ^ 3 := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    refine (Real.log_le_log_iff (by linarith) hz0).mp hlX
  have hz1 : x1 ≤ z := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hzX
  have hz2 : x2 ≤ z := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hzX
  have hze : Real.exp 1 ≤ z := hXe.trans hzX
  have hzg : (2 : ℝ) ^ (1 / (α - 1)) + 2 ≤ z := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hzX
  have hlz1 : 1 ≤ Real.log z := by rw [← Real.log_exp 1]; refine Real.log_le_log (Real.exp_pos 1) hze
  have hzN0 : z ^ α ^ 2 ≤ N0 := by
    have : Real.log (z ^ α ^ 2) ≤ Real.log N0 := by rw [Real.log_rpow hz0]; linarith
    refine (Real.log_le_log_iff (by positivity) (by linarith)).mp this
  -- start: `B(z) ≥ 1 − C₂ z^{−c₂}`
  have hz1' : 1 < z := lt_of_lt_of_le hX1 hzX
  have hzle : z ≤ z ^ α ^ 2 := Real.self_le_rpow_of_one_le hz1'.le (one_le_pow₀ hα.le)
  have hne : (oddSet (z ^ α) (z ^ α ^ 2)).Nonempty := by
    refine oddSet_nonempty (by positivity) ?_
    set y := z ^ α with hy
    have hyz : z ≤ y := Real.self_le_rpow_of_one_le hz1'.le hα.le
    have hy2 : (2 : ℝ) ^ (1 / (α - 1)) ≤ y := by linarith
    have hyα : y ^ α = y * y ^ (α - 1) := by
      rw [← Real.rpow_one_add' (by linarith) (by linarith)]; ring_nf
    have hpow : (2 : ℝ) ≤ y ^ (α - 1) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / (α - 1))) ^ (α - 1) := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one]
        _ ≤ y ^ (α - 1) := Real.rpow_le_rpow (by positivity) hy2 (by linarith)
    have e : z ^ α ^ 2 = y ^ α := by rw [hy, ← Real.rpow_mul hz0.le]; ring_nf
    have hy2' : 2 ≤ y := by
      have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / (α - 1)); linarith
    rw [e, hyα]; nlinarith [mul_le_mul_of_nonneg_left hpow (by linarith : (0 : ℝ) ≤ y)]
  have hstart : 1 - C2 * z ^ (-c2) ≤ Bf α N0 z := by
    have hR := Plog_add_compl (z ^ α) (z ^ α ^ 2) (Reach z) hne
    have h119 := (hx2 z hz2).1
    have hmono : Plog (z ^ α) (z ^ α ^ 2) (Reach z) ≤ Bf α N0 z :=
      Plog_mono _ _ fun N hN => ⟨hN, low_of_le (by
        have := (pass_le hN).trans (hzle.trans hzN0); exact_mod_cast this)⟩
    linarith
  -- end: `z^{α^{k−1}} = x^{1/α}`
  have hend : z ^ α ^ (k - 1) = x ^ α⁻¹ := by
    rw [hz, ← Real.rpow_mul hx0.le]
    congr 1
    have e : α ^ k = α ^ (k - 1) * α := by rw [← pow_succ]; congr 1; omega
    rw [e]; field_simp
  have hchain' := hchain z hz1 hze N0 (k - 1)
  rw [hend] at hchain'
  have hBend : Bf α N0 (x ^ α⁻¹) = Plog x (x ^ α) (fun N => Reach (x ^ α⁻¹) N ∧ Low N0 (Pass (x ^ α⁻¹) N)) := by
    unfold Bf
    have e1 : (x ^ α⁻¹) ^ α = x := by rw [← Real.rpow_mul hx0.le, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
    have e2 : (x ^ α⁻¹) ^ α ^ 2 = x ^ α := by rw [← Real.rpow_mul hx0.le]; congr 1; field_simp
    rw [e1, e2]
  rw [hBend] at hchain'
  -- conclude
  have hfin : Plog x (x ^ α) (fun N => ¬Low N0 N) ≤ C2 * z ^ (-c2) + C1 * Real.log z ^ (-c1) := by
    by_cases hne' : (oddSet x (x ^ α)).Nonempty
    · have hc := Plog_add_compl x (x ^ α) (fun N => Reach (x ^ α⁻¹) N ∧ Low N0 (Pass (x ^ α⁻¹) N)) hne'
      have hm : Plog x (x ^ α) (fun N => ¬Low N0 N) ≤
          Plog x (x ^ α) (fun N => ¬(Reach (x ^ α⁻¹) N ∧ Low N0 (Pass (x ^ α⁻¹) N))) :=
        Plog_mono _ _ fun N hN h' => hN (low_of_pass h'.1 h'.2)
      linarith
    · rw [not_nonempty_iff_eq_empty] at hne'
      rw [Plog_eq_zero (by rw [hne']; simp)]
      have h1 : 0 ≤ C2 * z ^ (-c2) := le_trans (Plog_nonneg _ _ _) (hx2 z hz2).1
      have h2 : 0 ≤ C1 * Real.log z ^ (-c1) := mul_nonneg hC1 (Real.rpow_nonneg (by linarith) _)
      linarith
  have hlz0 : 0 < Real.log z := by linarith
  have e1 : z ^ (-c2) ≤ Real.log z ^ (-cm) :=
    (rpow_neg_le_log_rpow_neg hz1' hc2).trans
      (Real.rpow_le_rpow_of_exponent_le hlz1 (by linarith [min_le_right c1 c2]))
  have e2 : Real.log z ^ (-c1) ≤ Real.log z ^ (-cm) :=
    Real.rpow_le_rpow_of_exponent_le hlz1 (by linarith [min_le_left c1 c2])
  have e3 := log_rpow_neg_le hL0 (by positivity : (0 : ℝ) < α ^ 3) hlz_lo hcm0.le
  rw [← Real.rpow_natCast, ← Real.rpow_mul hα0.le] at e3
  have hC2z : C2 * z ^ (-c2) ≤ max C2 0 * Real.log z ^ (-cm) := by
    rcases le_or_gt 0 C2 with hC2 | hC2
    · rw [max_eq_left hC2]; refine mul_le_mul_of_nonneg_left e1 hC2
    · rw [max_eq_right hC2.le, zero_mul]; nlinarith [Real.rpow_nonneg hz0.le (-c2)]
  calc Plog x (x ^ α) (fun N => ¬Low N0 N) ≤ C2 * z ^ (-c2) + C1 * Real.log z ^ (-c1) := hfin
    _ ≤ (C1 + max C2 0) * Real.log z ^ (-cm) := by
        nlinarith [mul_le_mul_of_nonneg_left e2 hC1]
    _ ≤ (C1 + max C2 0) * (α ^ ((3 : ℕ) * cm) * Real.log N0 ^ (-cm)) :=
        mul_le_mul_of_nonneg_left (by push_cast at e3 ⊢; refine e3) (by positivity)
    _ ≤ C * Real.log N0 ^ (-cm) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL0.le _)
        push_cast; refine le_max_left _ _

/-! ## Theorem 3.1, second part: covering `[1, X]` by blocks (`SESSION 560`) -/

/-- Harmonic sums over an interval: `Σ_{a ≤ m ≤ b} 1/m ≤ 1/a + log(b/a)`. -/
theorem sum_Icc_inv_le {a : ℕ} (ha : 1 ≤ a) : ∀ b : ℕ, a ≤ b →
    ∑ m ∈ Icc a b, 1 / (m : ℝ) ≤ 1 / a + Real.log (b / a)
  | b, hb => by
    induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
      have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
      rw [← insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp), add_comm]
      have hstep : 1 / ((b + 1 : ℕ) : ℝ) ≤ Real.log ((b + 1 : ℕ) / b) := by
        have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((b + 1 : ℕ) : ℝ) / b by positivity)
        have e : 1 - (((b + 1 : ℕ) : ℝ) / b)⁻¹ = 1 / ((b + 1 : ℕ) : ℝ) := by
          rw [inv_div]; push_cast; field_simp; ring
        linarith
      have hlog : Real.log ((b + 1 : ℕ) / a) = Real.log ((b + 1 : ℕ) / b) + Real.log (b / a) := by
        rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
      rw [hlog]; linarith

/-- The logarithmic mass of a block: `Σ_{odd N ∈ [a,b]} 1/N ≤ 1 + log(b/a)` for `1 ≤ a ≤ b`. -/
theorem oddSet_mass_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ N ∈ oddSet a b, 1 / (N : ℝ) ≤ 1 + Real.log (b / a) := by
  have hb0 : 0 ≤ b := by linarith
  have hsub : oddSet a b ⊆ Icc ⌈a⌉₊ ⌊b⌋₊ := by
    intro N hN
    obtain ⟨-, h1, h2⟩ := (mem_oddSet hb0).mp hN
    rw [mem_Icc]; refine ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩
  have hca : 1 ≤ ⌈a⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; have := Nat.le_ceil a; rw [h] at this; push_cast at this; linarith)
  have hcar : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
  have hfb : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb0
  have hmono : ∑ N ∈ oddSet a b, 1 / (N : ℝ) ≤ ∑ m ∈ Icc ⌈a⌉₊ ⌊b⌋₊, 1 / (m : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  rcases le_or_gt ⌈a⌉₊ ⌊b⌋₊ with hle | hlt
  · have h := sum_Icc_inv_le hca _ hle
    have hca0 : (0 : ℝ) < ⌈a⌉₊ := by exact_mod_cast hca
    have hfb0 : (0 : ℝ) < ⌊b⌋₊ := by exact_mod_cast (show 0 < ⌊b⌋₊ by omega)
    have h1 : 1 / (⌈a⌉₊ : ℝ) ≤ 1 := by rw [div_le_one hca0]; exact_mod_cast hca
    have h2 : Real.log (⌊b⌋₊ / ⌈a⌉₊) ≤ Real.log (b / a) :=
      Real.log_le_log (by positivity) (div_le_div₀ hb0 hfb (by linarith) hcar)
    linarith
  · rw [Icc_eq_empty (by omega), sum_empty] at hmono
    have : 0 ≤ Real.log (b / a) := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
    linarith

open Classical in
/-- The weighted count of an event in a block is at most `Plog · mass`. -/
theorem num_le_Plog_mul (a b : ℝ) (P : ℕ → Prop) :
    ∑ N ∈ oddSet a b, (if P N then 1 / (N : ℝ) else 0) ≤ Plog a b P * ∑ N ∈ oddSet a b, 1 / (N : ℝ) := by
  have hle : ∑ N ∈ oddSet a b, (if P N then 1 / (N : ℝ) else 0) ≤ ∑ N ∈ oddSet a b, 1 / (N : ℝ) :=
    sum_le_sum fun N _ => by by_cases h : P N <;> simp [h]
  have hnn : 0 ≤ ∑ N ∈ oddSet a b, (if P N then 1 / (N : ℝ) else 0) :=
    sum_nonneg fun N _ => by split_ifs <;> positivity
  have hW : 0 ≤ ∑ N ∈ oddSet a b, 1 / (N : ℝ) := sum_nonneg fun N _ => by positivity
  rcases hW.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; linarith
  · unfold Plog; rw [div_mul_cancel₀ _ hpos.ne']

/-- Union bound for a finite cover by finsets, for nonnegative weights. -/
theorem sum_le_sum_cover {T : Finset ℕ} {J : ℕ} {S : ℕ → Finset ℕ} {g : ℕ → ℝ} (hg : ∀ m, 0 ≤ g m)
    (hcov : ∀ m ∈ T, ∃ j < J, m ∈ S j) : ∑ m ∈ T, g m ≤ ∑ j ∈ range J, ∑ m ∈ S j, g m := by
  classical
  calc ∑ m ∈ T, g m ≤ ∑ m ∈ T, ∑ j ∈ range J, (if m ∈ S j then g m else 0) := by
        refine sum_le_sum fun m hm => ?_
        obtain ⟨j, hj, hmj⟩ := hcov m hm
        have := single_le_sum (f := fun j => if m ∈ S j then g m else 0)
          (fun j _ => by split_ifs <;> simp [hg m]) (mem_range.mpr hj)
        simpa [hmj] using this
    _ = ∑ j ∈ range J, ∑ m ∈ T, (if m ∈ S j then g m else 0) := sum_comm
    _ ≤ ∑ j ∈ range J, ∑ m ∈ S j, g m := by
        refine sum_le_sum fun j _ => ?_
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg (fun m hm => (mem_filter.mp hm).2) fun m _ _ => hg m

theorem log_two_rpow (t : ℝ) : Real.log ((2 : ℝ) ^ t) = t * Real.log 2 := Real.log_rpow (by norm_num) t

open Classical in
set_option maxHeartbeats 1000000 in
/-- **Tao's Theorem 3.1, second part** (from Prop 1.11): the odd `m ≤ X` whose Syracuse orbit stays above `N₀` have
logarithmic weight `≤ C·log^{−c} N₀·(1 + log X)`. -/
theorem thm31_odd {α : ℝ} (hα : 1 < α) (h : Prop111 α) : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ N0 : ℕ, 2 ≤ N0 → ∀ X : ℕ,
      ∑ m ∈ (range (X + 1)).filter (fun m => m % 2 = 1 ∧ ¬Low N0 m), 1 / (m : ℝ) ≤
        C * Real.log N0 ^ (-c) * (1 + Real.log X) := by
  obtain ⟨c, hc, C, hC, hblk⟩ := thm31_block hα h
  have hα0 : 0 < α := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K := 1 + 1 / ((α - 1) * Real.log 2) + α with hK
  have hK0 : 0 ≤ K := by have : 0 < (α - 1) * Real.log 2 := by nlinarith
                         positivity
  refine ⟨c, hc, C * K, mul_nonneg hC hK0, fun N0 hN0 X => ?_⟩
  have hN0R : (2 : ℝ) ≤ N0 := by exact_mod_cast hN0
  have hL : 0 ≤ C * Real.log N0 ^ (-c) := mul_nonneg hC (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  set T := (range (X + 1)).filter (fun m => m % 2 = 1 ∧ ¬Low N0 m) with hT
  have hT3 : ∀ m ∈ T, 3 ≤ m ∧ m ≤ X := by
    intro m hm
    obtain ⟨hmX, hodd, hlow⟩ := by simpa [hT] using hm
    refine ⟨?_, by omega⟩
    by_contra h3; push Not at h3
    exact_mod_cast hlow (low_of_le (by omega))
  rcases lt_or_ge X 2 with hX2 | hX2
  · have : T = ∅ := by
      refine eq_empty_of_forall_notMem fun m hm => ?_
      have := hT3 m hm; omega
    rw [this, sum_empty]
    have : 0 ≤ 1 + Real.log X := by
      have := Real.log_natCast_nonneg X; linarith
    nlinarith [mul_nonneg hL this, mul_nonneg hC hK0]
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  set y : ℕ → ℝ := fun j => (2 : ℝ) ^ α ^ j with hy
  have hyα : ∀ j, y j ^ α = y (j + 1) := fun j => by
    simp only [hy]; rw [← Real.rpow_mul (by norm_num), pow_succ]
  have hy2 : ∀ j, 2 ≤ y j := fun j => by
    simp only [hy]
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := by norm_num
      _ ≤ 2 ^ α ^ j := Real.rpow_le_rpow_of_exponent_le (by norm_num) (one_le_pow₀ hα.le)
  have hlogy : ∀ j, Real.log (y j) = α ^ j * Real.log 2 := fun j => log_two_rpow _
  have hex : ∃ J, (X : ℝ) ≤ y J := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (Real.log X / Real.log 2) hα
    refine ⟨J, ?_⟩
    rw [div_lt_iff₀ hl2] at hJ
    rw [← Real.log_le_log_iff (by linarith) (by linarith [hy2 J]), hlogy]; linarith
  classical
  set J := Nat.find hex with hJdef
  have hJX : (X : ℝ) ≤ y J := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos J with hJ0 | hJ1
  · have : T = ∅ := by
      refine eq_empty_of_forall_notMem fun m hm => ?_
      have h3 := hT3 m hm
      rw [hJ0] at hJX
      simp only [hy, pow_zero, Real.rpow_one] at hJX
      have : (m : ℝ) ≤ X := by exact_mod_cast h3.2
      have : (3 : ℝ) ≤ m := by exact_mod_cast h3.1
      linarith
    rw [this, sum_empty]
    nlinarith [mul_nonneg hL hlX.le, mul_nonneg hC hK0, mul_nonneg (mul_nonneg hC hK0) (Real.rpow_nonneg
      (Real.log_nonneg (by linarith : (1 : ℝ) ≤ N0)) (-c))]
  set S : ℕ → Finset ℕ := fun j => (oddSet (y j) (y j ^ α)).filter fun m => ¬Low N0 m with hS
  have hcov : ∀ m ∈ T, ∃ j < J, m ∈ S j := by
    intro m hm
    obtain ⟨h3, hmX⟩ := hT3 m hm
    have hodd : m % 2 = 1 := (mem_filter.mp hm).2.1
    have hbad : ¬Low N0 m := (mem_filter.mp hm).2.2
    have hmR : (m : ℝ) ≤ X := by exact_mod_cast hmX
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast h3
    have hexm : ∃ k, (m : ℝ) ≤ y k := ⟨J, hmR.trans hJX⟩
    set k := Nat.find hexm with hkdef
    have hk : (m : ℝ) ≤ y k := Nat.find_spec hexm
    have hkJ : k ≤ J := Nat.find_min' hexm (hmR.trans hJX)
    have hk1 : 1 ≤ k := by
      by_contra h0; push Not at h0
      have : k = 0 := by omega
      rw [this] at hk; simp only [hy, pow_zero, Real.rpow_one] at hk; linarith
    have hkm : ¬(m : ℝ) ≤ y (k - 1) := Nat.find_min hexm (by omega)
    push Not at hkm
    have hyk1 : (1 : ℝ) ≤ y (k - 1) := by linarith [hy2 (k - 1)]
    have hyk2 : 0 ≤ y (k - 1) ^ α := by linarith [Real.self_le_rpow_of_one_le hyk1 hα.le]
    refine ⟨k - 1, by omega, mem_filter.mpr ⟨(mem_oddSet hyk2).mpr ⟨hodd, hkm.le, ?_⟩, hbad⟩⟩
    rw [hyα, show k - 1 + 1 = k by omega]; refine hk
  have hblock : ∀ j, ∑ m ∈ S j, 1 / (m : ℝ) ≤ C * Real.log N0 ^ (-c) * (1 + (α - 1) * Real.log 2 * α ^ j) := by
    intro j
    have h1 : ∑ m ∈ S j, 1 / (m : ℝ) = ∑ m ∈ oddSet (y j) (y j ^ α), (if ¬Low N0 m then 1 / (m : ℝ) else 0) := by
      simp only [hS]; rw [sum_filter]
    rw [h1]
    refine le_trans (le_of_eq (sum_congr rfl fun N _ => by congr)) ((num_le_Plog_mul (y j) (y j ^ α) fun N => ¬Low N0 N).trans ?_)
    have hP := hblk N0 hN0 (y j) (hy2 j)
    have hyj : 1 ≤ y j := by linarith [hy2 j]
    have hW := oddSet_mass_le hyj (Real.self_le_rpow_of_one_le hyj hα.le)
    have hratio : Real.log (y j ^ α / y j) = (α - 1) * Real.log 2 * α ^ j := by
      rw [Real.log_div (by positivity) (by linarith), Real.log_rpow (by linarith), hlogy]; ring
    rw [hratio] at hW
    have hWn : 0 ≤ ∑ N ∈ oddSet (y j) (y j ^ α), 1 / (N : ℝ) := sum_nonneg fun _ _ => by positivity
    calc Plog (y j) (y j ^ α) (fun N => ¬Low N0 N) * ∑ N ∈ oddSet (y j) (y j ^ α), 1 / (N : ℝ)
        ≤ C * Real.log N0 ^ (-c) * ∑ N ∈ oddSet (y j) (y j ^ α), 1 / (N : ℝ) :=
          mul_le_mul_of_nonneg_right hP hWn
      _ ≤ C * Real.log N0 ^ (-c) * (1 + (α - 1) * Real.log 2 * α ^ j) := mul_le_mul_of_nonneg_left hW hL
  have hsumj : ∑ j ∈ range J, (1 + (α - 1) * Real.log 2 * α ^ j) = J + Real.log 2 * (α ^ J - 1) := by
    rw [sum_add_distrib, ← mul_sum, ← geom_sum_mul]; simp; ring
  -- bounds on `J`
  have hprev : ¬(X : ℝ) ≤ y (J - 1) := Nat.find_min hex (by omega)
  push Not at hprev
  have hprevl : α ^ (J - 1) * Real.log 2 < Real.log X := by
    rw [← hlogy]; refine Real.log_lt_log (by linarith [hy2 (J - 1)]) hprev
  have hbern : 1 + ((J - 1 : ℕ) : ℝ) * (α - 1) ≤ α ^ (J - 1) := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ α - 1 by linarith) (J - 1)
    rwa [show 1 + (α - 1) = α by ring] at this
  have hJc : ((J - 1 : ℕ) : ℝ) = J - 1 := by rw [Nat.cast_sub hJ1]; simp
  rw [hJc] at hbern
  have hαJ : α ^ J = α * α ^ (J - 1) := by rw [← pow_succ']; congr 1; omega
  have hd : 0 < (α - 1) * Real.log 2 := mul_pos (by linarith) hl2
  have hJb : (J : ℝ) - 1 ≤ Real.log X / ((α - 1) * Real.log 2) := by
    rw [le_div_iff₀ hd]; nlinarith
  have htot : (J : ℝ) + Real.log 2 * (α ^ J - 1) ≤ K * (1 + Real.log X) := by
    have h1 : Real.log 2 * α ^ J ≤ α * Real.log X := by rw [hαJ]; nlinarith
    have h2 : Real.log X / ((α - 1) * Real.log 2) = 1 / ((α - 1) * Real.log 2) * Real.log X := by ring
    have h3 : 0 ≤ 1 / ((α - 1) * Real.log 2) := by positivity
    rw [hK]; nlinarith
  calc ∑ m ∈ T, 1 / (m : ℝ) ≤ ∑ j ∈ range J, ∑ m ∈ S j, 1 / (m : ℝ) :=
        sum_le_sum_cover (fun m => by positivity) hcov
    _ ≤ ∑ j ∈ range J, C * Real.log N0 ^ (-c) * (1 + (α - 1) * Real.log 2 * α ^ j) := sum_le_sum fun j _ => hblock j
    _ = C * Real.log N0 ^ (-c) * (J + Real.log 2 * (α ^ J - 1)) := by rw [← mul_sum, hsumj]
    _ ≤ C * Real.log N0 ^ (-c) * (K * (1 + Real.log X)) := mul_le_mul_of_nonneg_left htot hL
    _ = C * K * Real.log N0 ^ (-c) * (1 + Real.log X) := by ring

/-! ## Even `N`, the limit, and `TaoAlmostBounded` from Prop 1.11 (`SESSION 561`) -/

open Riemann.Collatz

/-- `Collatz_min(N) ≤ N₀`: some Collatz iterate of `N` is at most `N₀`. -/
def CLow (N0 N : ℕ) : Prop := ∃ k, collatz^[k] N ≤ N0

/-- On odd numbers, the Syracuse orbit lies inside the Collatz orbit. -/
theorem clow_of_low {N0 m : ℕ} (hm : m % 2 = 1) (h : Low N0 m) : CLow N0 m := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨k, hk⟩ := exists_collatz_iterate_eq_syr i hm
  refine ⟨k, hk ▸ hi⟩

/-- Halving reaches the odd part, so a low orbit of `m` gives a low orbit of `2^v m`. -/
theorem clow_two_pow_mul {N0 m : ℕ} (v : ℕ) (h : CLow N0 m) : CLow N0 (2 ^ v * m) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + v, ?_⟩
  rw [Function.iterate_add_apply, iterate_collatz_two_pow_mul]; refine hk

/-- A sum over a finset covered by the image of `φ` is at most the sum over the parameters. -/
theorem sum_le_sum_param {ι : Type*} [DecidableEq ι] {B : Finset ℕ} {P : Finset ι} {φ : ι → ℕ} {g : ℕ → ℝ}
    (hg : ∀ m, 0 ≤ g m) (hcov : ∀ N ∈ B, ∃ p ∈ P, φ p = N) : ∑ N ∈ B, g N ≤ ∑ p ∈ P, g (φ p) := by
  classical
  calc ∑ N ∈ B, g N ≤ ∑ N ∈ B, ∑ p ∈ P, (if φ p = N then g N else 0) := by
        refine sum_le_sum fun N hN => ?_
        obtain ⟨p, hp, hpN⟩ := hcov N hN
        have := single_le_sum (f := fun p => if φ p = N then g N else 0)
          (fun p _ => by split_ifs <;> simp [hg N]) hp
        simpa [hpN] using this
    _ = ∑ p ∈ P, ∑ N ∈ B, (if φ p = N then g N else 0) := sum_comm
    _ ≤ ∑ p ∈ P, g (φ p) := by
        refine sum_le_sum fun p _ => ?_
        rw [sum_ite_eq]; split_ifs <;> simp [hg]

open Classical in
/-- **From odd to all `N`**: the `N ≤ X` whose Collatz orbit stays above `N₀` weigh at most twice the odd `m ≤ X` whose Syracuse orbit
stays above `N₀`. -/
theorem bad_le_two_odd (N0 X : ℕ) :
    ∑ N ∈ (Icc 1 X).filter (fun N => ¬CLow N0 N), 1 / (N : ℝ) ≤
      2 * ∑ m ∈ (range (X + 1)).filter (fun m => m % 2 = 1 ∧ ¬Low N0 m), 1 / (m : ℝ) := by
  set T := (range (X + 1)).filter (fun m => m % 2 = 1 ∧ ¬Low N0 m) with hT
  have hcov : ∀ N ∈ (Icc 1 X).filter (fun N => ¬CLow N0 N), ∃ p ∈ range (X + 1) ×ˢ T, 2 ^ p.1 * p.2 = N := by
    intro N hN
    obtain ⟨hN1, hNX⟩ := mem_Icc.mp (mem_filter.mp hN).1
    have hbad := (mem_filter.mp hN).2
    obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show N ≠ 0 by omega)
    have hmo : m % 2 = 1 := Nat.odd_iff.mp hm
    have hm0 : 0 < m := hm.pos
    have hvle : v < 2 ^ v := Nat.lt_two_pow_self
    have h2v : 2 ^ v ≤ 2 ^ v * m := Nat.le_mul_of_pos_right _ hm0
    have hmle : m ≤ 2 ^ v * m := Nat.le_mul_of_pos_left _ (by positivity)
    refine ⟨(v, m), mem_product.mpr ⟨mem_range.mpr (by omega), ?_⟩, rfl⟩
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), hmo, fun hl => hbad (clow_two_pow_mul v (clow_of_low hmo hl))⟩
  refine (sum_le_sum_param (fun m => by positivity) hcov).trans ?_
  rw [sum_product]
  have e : ∀ v ∈ range (X + 1), ∑ m ∈ T, 1 / (((2 ^ v * m : ℕ)) : ℝ) = (1 / 2) ^ v * ∑ m ∈ T, 1 / (m : ℝ) := by
    intro v _
    rw [mul_sum]; refine sum_congr rfl fun m _ => ?_
    push_cast; rw [one_div_pow, one_div_mul_one_div]
  rw [sum_congr rfl e, ← sum_mul]
  have hT0 : 0 ≤ ∑ m ∈ T, 1 / (m : ℝ) := sum_nonneg fun _ _ => by positivity
  refine mul_le_mul_of_nonneg_right ?_ hT0
  have := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) (X + 1)
  rw [this]
  have : 0 ≤ (1 / 2 : ℝ) ^ (X + 1) := by positivity
  rw [div_le_iff_of_neg (by norm_num)]; linarith

/-- The harmonic sum is at least `log(X+1)`. -/
theorem log_succ_le_sum_Icc : ∀ X : ℕ, Real.log (X + 1) ≤ ∑ N ∈ Icc 1 X, 1 / (N : ℝ)
  | 0 => by simp
  | X + 1 => by
    have ih := log_succ_le_sum_Icc X
    rw [← insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]
    have hX : (0 : ℝ) < X + 1 := by positivity
    have hstep : Real.log ((X + 1 + 1 : ℝ) / (X + 1)) ≤ 1 / ((X + 1 : ℕ) : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (X + 1 + 1) / (X + 1) by positivity)
      have e : (X + 1 + 1 : ℝ) / (X + 1) - 1 = 1 / ((X + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
      linarith
    have hlog : Real.log ((X + 1 : ℕ) + 1 : ℝ) = Real.log ((X + 1 + 1 : ℝ) / (X + 1)) + Real.log (X + 1) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; push_cast; field_simp
    rw [hlog]; push_cast at ih hstep ⊢; linarith

theorem sum_Icc_one_le (X : ℕ) : ∑ N ∈ Icc 1 X, 1 / (N : ℝ) ≤ 1 + Real.log X := by
  rcases Nat.eq_zero_or_pos X with h0 | hX
  · subst h0; simp
  · have := sum_Icc_inv_le (le_refl 1) X hX
    simpa using this

open Classical in
set_option maxHeartbeats 1000000 in
/-- **Tao's Theorem 1.3 from Proposition 1.11**: for any fixed `α > 1`, `Prop111 α` implies `TaoAlmostBounded`. -/
theorem tao_of_prop111 {α : ℝ} (hα : 1 < α) (h : Prop111 α) : TaoAlmostBounded := by
  obtain ⟨c, hc, C, hC, hodd⟩ := thm31_odd hα h
  intro f hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- choose `N₀` with `C log^{−c} N₀ ≤ ε/8`
  have hlim : Filter.Tendsto (fun N : ℕ => Real.log N ^ (-c)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hc).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ N : ℕ in Filter.atTop, C * Real.log N ^ (-c) < ε / 8 ∧ 2 ≤ N := by
    refine Filter.Eventually.and ?_ (Filter.eventually_ge_atTop 2)
    have : Filter.Tendsto (fun N : ℕ => C * Real.log N ^ (-c)) Filter.atTop (nhds 0) := by
      simpa using hlim.const_mul C
    exact_mod_cast this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N0, hN0, hN02⟩ := hev.exists
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hf.eventually_ge_atTop (N0 : ℝ))
  set L := Real.log N0 ^ (-c) with hL
  have hL0 : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N0 by omega))) _
  set D := ∑ N ∈ Icc 1 M, 1 / (N : ℝ) with hD
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => by positivity
  set R := 2 * D / ε + 1 / ε + 1 with hR
  refine ⟨⌈Real.exp R⌉₊ + 1, fun X hX => ?_⟩
  have hXR : Real.exp R ≤ X := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp R⌉₊ ≤ X by omega))
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le (Real.exp_pos R) hXR
  have hlogX : R ≤ Real.log X := by rw [← Real.log_exp R]; refine Real.log_le_log (Real.exp_pos R) hXR
  have hR1 : 1 ≤ R := by have : 0 ≤ 2 * D / ε + 1 / ε := by positivity
                         linarith
  have hlX0 : 0 < Real.log X := by linarith
  -- the total, good and bad weights
  set good : ℕ → Prop := fun N => ∃ k, (collatz^[k] N : ℝ) ≤ f N with hgood
  set G := ∑ N ∈ (Icc 1 X).filter good, 1 / (N : ℝ) with hG
  have hsplit := sum_filter_add_sum_filter_not (Icc 1 X) good (fun N => 1 / (N : ℝ))
  have hbad : ∑ N ∈ (Icc 1 X).filter (fun N => ¬good N), 1 / (N : ℝ) ≤ D + 2 * (C * L * (1 + Real.log X)) := by
    have hpt : ∀ N ∈ Icc 1 X, (if ¬good N then 1 / (N : ℝ) else 0) ≤
        (if N ≤ M then 1 / (N : ℝ) else 0) + (if ¬CLow N0 N then 1 / (N : ℝ) else 0) := by
      intro N _
      by_cases hg : good N
      · rw [if_neg (not_not.mpr hg)]; split_ifs <;> positivity
      · rw [if_pos hg]
        by_cases hNM : N ≤ M
        · rw [if_pos hNM]; split_ifs <;> simp
        · have hcl : ¬CLow N0 N := by
            rintro ⟨k, hk⟩
            refine hg ⟨k, le_trans (by exact_mod_cast hk) (hM N (by omega))⟩
          rw [if_neg hNM, if_pos hcl]; simp
    rw [sum_filter]
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, ← sum_filter, ← sum_filter]
    have h1 : ∑ N ∈ (Icc 1 X).filter (fun N => N ≤ M), 1 / (N : ℝ) ≤ D := by
      refine sum_le_sum_of_subset_of_nonneg (fun N hN => ?_) fun _ _ _ => by positivity
      obtain ⟨h1, h2⟩ := mem_filter.mp hN
      rw [mem_Icc] at h1 ⊢; omega
    have h2 := (bad_le_two_odd N0 X).trans (mul_le_mul_of_nonneg_left (hodd N0 hN02 X) (by norm_num))
    linarith
  have hlow := log_succ_le_sum_Icc X
  have hup := sum_Icc_one_le X
  have hlogmono : Real.log X ≤ Real.log (X + 1) := Real.log_le_log hX0 (by linarith)
  have hCL : C * L < ε / 8 := hN0
  have hGlo : Real.log X - D - 2 * C * L - 2 * C * L * Real.log X ≤ G := by nlinarith
  have hGhi : G ≤ 1 + Real.log X := by
    have : 0 ≤ ∑ N ∈ (Icc 1 X).filter (fun N => ¬good N), 1 / (N : ℝ) := sum_nonneg fun _ _ => by positivity
    linarith
  rw [Real.dist_eq, abs_lt]
  have hεR : 2 * D + 1 + ε ≤ ε * Real.log X := by
    have : ε * R = 2 * D + 1 + ε := by rw [hR]; field_simp
    nlinarith
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hlX0]
    have hCLl : 2 * C * L * Real.log X ≤ ε / 4 * Real.log X := by nlinarith
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hlX0]
    nlinarith

/-! ## §5 begun: valuation vectors and the deterministic step of (1.19) (`SESSION 562`) -/

open Riemann.Collatz.Tao.Val

/-- The valuation vector of the first `n` Syracuse steps, shifted down by one: `b_i = ν₂(3·Syr^i N + 1) − 1`. -/
def vvec (n N : ℕ) : Fin n → ℕ := fun i => padicValNat 2 (3 * syr^[i] N + 1) - 1

theorem padicVal_pos_of_odd {N : ℕ} (hN : N % 2 = 1) : 1 ≤ padicValNat 2 (3 * N + 1) := by
  have h2 : 2 ∣ 3 * N + 1 := by omega
  have := one_le_padicValNat_of_dvd (by omega) h2
  exact_mod_cast this

theorem syr_iterate_odd {N : ℕ} (hN : N % 2 = 1) : ∀ i, syr^[i] N % 2 = 1
  | 0 => hN
  | i + 1 => by rw [Function.iterate_succ_apply']; refine syr_odd _

/-- An odd `N` matches its own valuation vector. -/
theorem matches_vvec : ∀ (n : ℕ) {N : ℕ}, N % 2 = 1 → Matches (vlist (vvec n N)) N
  | 0, N, hN => by simp [vlist, Matches, hN]
  | n + 1, N, hN => by
    have e : vlist (vvec (n + 1) N) = padicValNat 2 (3 * N + 1) :: vlist (vvec n (syr N)) := by
      simp only [vlist, vvec, List.ofFn_succ, Fin.val_zero, Function.iterate_zero, id, Fin.val_succ,
        Function.iterate_succ_apply]
      rw [Nat.sub_add_cancel (padicVal_pos_of_odd hN)]
    rw [e]
    refine ⟨rfl, matches_vvec n (syr_odd N)⟩

/-- `F l ≤ 3^{|l|}·2^{Σl}`. -/
theorem F_le : ∀ l : List ℕ, F l ≤ 3 ^ l.length * 2 ^ l.sum
  | [] => by simp [F]
  | a :: l => by
    have ih := F_le l
    simp only [F, List.length_cons, List.sum_cons]
    obtain ⟨P, hP⟩ : ∃ P, P = 3 ^ l.length := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 ^ a * 2 ^ l.sum := ⟨_, rfl⟩
    have e1 : 3 ^ (l.length + 1) * 2 ^ (a + l.sum) = 3 * (P * Q) := by rw [hP, hQ, pow_succ, pow_add]; ring
    have e2 : 2 ^ a * (3 ^ l.length * 2 ^ l.sum) = P * Q := by rw [hP, hQ]; ring
    have h2 : 2 ^ a * F l ≤ P * Q := e2 ▸ Nat.mul_le_mul_left (2 ^ a) ih
    have hQ1 : 1 ≤ Q := hQ ▸ Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h3 : P ≤ P * Q := Nat.le_mul_of_pos_right P hQ1
    rw [e1, ← hP]; omega

/-- **The deterministic step of (1.19)**: `2^{|a|}·Syr^n N ≤ 3^n (N + 2^{|a|})` for odd `N`, where `|a|` is the valuation sum. -/
theorem syr_iterate_le {N : ℕ} (hN : N % 2 = 1) (n : ℕ) :
    2 ^ (vlist (vvec n N)).sum * syr^[n] N ≤ 3 ^ n * (N + 2 ^ (vlist (vvec n N)).sum) := by
  have h := affine_of_matches _ N (matches_vvec n hN)
  rw [vlist_length] at h
  have hF := F_le (vlist (vvec n N))
  rw [vlist_length] at hF
  rw [h, mul_add]; omega

/-- The valuation vector is unique: if `N` matches `vlist b`, then `b` is `vvec n N`. -/
theorem vvec_eq_of_matches {n N : ℕ} {b : Fin n → ℕ} (h : Matches (vlist b) N) : b = vvec n N := by
  have hN := matches_odd (vlist_pos b) h
  have := matches_unique (by rw [vlist_length, vlist_length]) h (matches_vvec n hN)
  refine vlist_inj this

open Classical in
/-- An event of the valuation vector, weighted by `μ` on a set of odd numbers, is the sum of `PN` over the event. -/
theorem sum_PN_eq {μ : ℕ → ℝ} {S : Finset ℕ} (hS : ∀ N ∈ S, N % 2 = 1) {n : ℕ} (F : Finset (Fin n → ℕ)) :
    ∑ b ∈ F, PN μ S b = ∑ N ∈ S, if vvec n N ∈ F then μ N else 0 := by
  unfold PN
  rw [sum_comm]
  refine sum_congr rfl fun N hN => ?_
  by_cases hF : vvec n N ∈ F
  · rw [if_pos hF, sum_ite, sum_const_zero, add_zero]
    have : F.filter (fun b => Matches (vlist b) N) = {vvec n N} := by
      ext b; simp only [mem_filter, mem_singleton]
      refine ⟨fun h => vvec_eq_of_matches h.2, fun h => h ▸ ⟨hF, matches_vvec n (hS N hN)⟩⟩
    rw [this, sum_singleton]
  · rw [if_neg hF]
    refine sum_eq_zero fun b hb => if_neg fun hm => hF (vvec_eq_of_matches hm ▸ hb)

/-! ## (1.19): the lower Chernoff tail of the valuation sum (`SESSION 563`) -/

open Riemann.Collatz.Tao.Mix

/-- Lower Chernoff tail of the valuation sum: `P(Σ(b_i+1) < k) ≤ (7/13)^n (10/7)^k`. -/
theorem Pr_vsum_lt (n k : ℕ) : Pr n (fun b => ∑ i, (b i + 1) < k) ≤ (7 / 13 : ℝ) ^ n * (10 / 7 : ℝ) ^ k := by
  have h := hasSum_weight_mul_prod n (fun _ => 7 / 10) (fun _ => by norm_num) (fun _ => by norm_num)
  have e1 : ∏ _i : Fin n, (7 / 10 : ℝ) / (2 - 7 / 10) = (7 / 13) ^ n := by
    rw [prod_const, card_univ, Fintype.card_fin]; norm_num
  rw [e1] at h
  have hE := h.mul_right ((10 / 7 : ℝ) ^ k)
  have h0 : ∀ b : Fin n → ℕ, (0 : ℝ) ≤ (∏ i, (7 / 10 : ℝ) ^ (b i + 1)) * (10 / 7) ^ k := fun b => by positivity
  have h1 : ∀ b : Fin n → ℕ, (∑ i, (b i + 1)) < k → (1 : ℝ) ≤ (∏ i, (7 / 10 : ℝ) ^ (b i + 1)) * (10 / 7) ^ k := by
    intro b hb
    rw [prod_pow_eq_pow_sum]
    calc (1 : ℝ) = (7 / 10 : ℝ) ^ k * (10 / 7) ^ k := by rw [← mul_pow]; norm_num
      _ ≤ (7 / 10 : ℝ) ^ (∑ i, (b i + 1)) * (10 / 7) ^ k :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb.le) (by positivity)
  refine Pr_le_moment n (fun b => ∑ i, (b i + 1) < k) h0 h1 (hE.congr_fun fun b => by ring)

/-- The Chernoff rate below `1.7n`: `ρ = (10^{17}/(13^{10}·7^7))^{1/10} < 1`. -/
noncomputable def rho17 : ℝ := ((10 : ℝ) ^ 17 / (13 ^ 10 * 7 ^ 7)) ^ (1 / 10 : ℝ)

theorem rho17_nonneg : 0 ≤ rho17 := by unfold rho17; positivity

theorem rho17_lt_one : rho17 < 1 := by
  unfold rho17
  refine Real.rpow_lt_one (by positivity) (by norm_num) (by norm_num)

/-- **Lower tail of the valuation sum below `1.7n`**: if `10k ≤ 17n` then `P(Σ(b_i+1) < k) ≤ ρ^n` with `ρ = rho17 < 1`. -/
theorem Pr_vsum_lt_rho (n k : ℕ) (hk : 10 * k ≤ 17 * n) : Pr n (fun b => ∑ i, (b i + 1) < k) ≤ rho17 ^ n := by
  have h := Pr_vsum_lt n k
  set P := Pr n (fun b => ∑ i, (b i + 1) < k) with hP
  have hP0 : 0 ≤ P := Pr_nonneg _ _
  set q : ℝ := (10 : ℝ) ^ 17 / (13 ^ 10 * 7 ^ 7) with hq
  have hq0 : 0 ≤ q := by positivity
  have h10 : P ^ 10 ≤ q ^ n := by
    have hb : ((7 / 13 : ℝ) ^ n * (10 / 7 : ℝ) ^ k) ^ 10 ≤ q ^ n := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have : (10 / 7 : ℝ) ^ (k * 10) ≤ (10 / 7 : ℝ) ^ (17 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc ((7 / 13 : ℝ) ^ (n * 10)) * (10 / 7 : ℝ) ^ (k * 10) ≤ (7 / 13 : ℝ) ^ (n * 10) * (10 / 7 : ℝ) ^ (17 * n) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = q ^ n := by
            rw [hq, pow_mul, show 17 * n = n * 17 by ring, pow_mul', ← pow_mul, pow_mul', ← mul_pow]
            congr 1; norm_num
    exact_mod_cast (pow_le_pow_left₀ hP0 h 10).trans hb
  have e : rho17 ^ n = (q ^ n) ^ (1 / 10 : ℝ) := by
    unfold rho17; rw [← hq, ← Real.rpow_natCast, ← Real.rpow_mul hq0, ← Real.rpow_natCast q n, ← Real.rpow_mul hq0,
      mul_comm]
  rw [e]
  calc P = (P ^ 10) ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP0]; norm_num
    _ ≤ (q ^ n) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) h10 (by norm_num)

/-! ## (1.19): residue classes of a logarithmic block (`SESSION 564`) -/

/-- Telescoping bounds for an arithmetic progression of reciprocals:
`(1/M) log((r+M(m+1))/r) ≤ Σ_{i≤m} 1/(r+Mi) ≤ 1/r + (1/M) log((r+Mm)/r)`. -/
theorem prog_sum_bounds {r M : ℝ} (hr : 0 < r) (hM : 0 < M) : ∀ m : ℕ,
    (1 / M) * Real.log ((r + M * (m + 1)) / r) ≤ ∑ i ∈ range (m + 1), 1 / (r + M * i) ∧
      ∑ i ∈ range (m + 1), 1 / (r + M * i) ≤ 1 / r + (1 / M) * Real.log ((r + M * m) / r)
  | 0 => by
    simp only [zero_add, range_one, sum_singleton, Nat.cast_zero, mul_zero, add_zero, div_self hr.ne', Real.log_one,
      mul_one]
    refine ⟨?_, le_rfl⟩
    have := Real.log_le_sub_one_of_pos (show 0 < (r + M) / r by positivity)
    rw [div_sub_one hr.ne', add_sub_cancel_left] at this
    have h := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / M)
    have e : 1 / M * (M / r) = 1 / r := by field_simp
    linarith
  | m + 1 => by
    obtain ⟨ih1, ih2⟩ := prog_sum_bounds hr hM m
    rw [sum_range_succ]
    set t := r + M * ((m + 1 : ℕ) : ℝ) with ht
    have ht0 : 0 < t := by positivity
    have htprev : r + M * (m : ℝ) = t - M := by rw [ht]; push_cast; ring
    have htnext : r + M * (((m + 1 : ℕ) : ℝ) + 1) = t + M := by rw [ht]; ring
    have hprev0 : 0 < t - M := by rw [← htprev]; positivity
    -- `log((t+M)/t) ≤ M/t` and `M/t ≤ log(t/(t−M))`
    have hup : Real.log ((t + M) / t) ≤ M / t := by
      have := Real.log_le_sub_one_of_pos (show 0 < (t + M) / t by positivity)
      rwa [div_sub_one ht0.ne', add_sub_cancel_left] at this
    have hlo : M / t ≤ Real.log (t / (t - M)) := by
      have := Real.one_sub_inv_le_log_of_pos (show 0 < t / (t - M) by positivity)
      rwa [inv_div, one_sub_div ht0.ne', sub_sub_cancel] at this
    have hsplit1 : Real.log ((t + M) / r) = Real.log ((t + M) / t) + Real.log (t / r) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    have hsplit2 : Real.log (t / r) = Real.log (t / (t - M)) + Real.log ((t - M) / r) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    have e1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [htprev] at ih2
    rw [show r + M * ((m : ℝ) + 1) = t by rw [ht, e1]] at ih1
    rw [htnext, hsplit1]
    have hMt : 1 / M * (M / t) = 1 / t := by field_simp
    constructor
    · have := mul_le_mul_of_nonneg_left hup (by positivity : (0 : ℝ) ≤ 1 / M)
      rw [hMt] at this
      rw [mul_add]; linarith
    · have := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 1 / M)
      rw [hMt] at this
      rw [hsplit2, mul_add]; linarith

open Classical in
/-- **One residue class of a block**: for odd `c < M` with `M` even, `M ≤ a` and `a + M ≤ b`,
`|Σ_{N ∈ [a,b] odd, N ≡ c (M)} 1/N − log(b/a)/M| ≤ 1/a`. -/
theorem class_sum_bounds {M c : ℕ} (hc : c < M) (hco : c % 2 = 1) (hM2 : M % 2 = 0) {a b : ℝ} (ha : (M : ℝ) ≤ a)
    (hab : a + M ≤ b) :
    |∑ N ∈ (oddSet a b).filter (fun N => N % M = c), 1 / (N : ℝ) - Real.log (b / a) / M| ≤ 1 / a := by
  have hM0 : 0 < M := by omega
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM0
  have hcR : (c : ℝ) < M := by exact_mod_cast hc
  have ha0 : 0 < a := lt_of_lt_of_le hMR ha
  have hb0 : 0 < b := by linarith
  set t0 := ⌈(a - c) / M⌉₊ with ht0
  set t1 := ⌊(b - c) / M⌋₊ with ht1
  have hac : 0 < a - c := by linarith
  have ht0a : (a - c) / M ≤ t0 := Nat.le_ceil _
  have ht0b : (t0 : ℝ) < (a - c) / M + 1 := Nat.ceil_lt_add_one (by positivity)
  have ht1a : (t1 : ℝ) ≤ (b - c) / M := Nat.floor_le (by
    have : 0 ≤ b - c := by linarith
    positivity)
  have ht1b : (b - c) / M < t1 + 1 := Nat.lt_floor_add_one _
  have hr_lo : a ≤ c + M * t0 := by
    have := mul_le_mul_of_nonneg_left ht0a hMR.le; rw [mul_div_cancel₀ _ hMR.ne'] at this; linarith
  have hr_hi : (c : ℝ) + M * t0 < a + M := by
    have := mul_lt_mul_of_pos_left ht0b hMR; rw [mul_add, mul_div_cancel₀ _ hMR.ne'] at this; linarith
  have hl_hi : (c : ℝ) + M * t1 ≤ b := by
    have := mul_le_mul_of_nonneg_left ht1a hMR.le; rw [mul_div_cancel₀ _ hMR.ne'] at this; linarith
  have hl_lo : b < (c : ℝ) + M * (t1 + 1) := by
    have := mul_lt_mul_of_pos_left ht1b hMR; rw [mul_div_cancel₀ _ hMR.ne'] at this; linarith
  have htt : t0 ≤ t1 := by
    have : (t0 : ℝ) < t1 + 1 := by
      have h1 : (c : ℝ) + M * t0 < c + M * (t1 + 1) := by linarith
      have := lt_of_add_lt_add_left h1
      refine lt_of_mul_lt_mul_left this hMR.le
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  -- the class as an image
  have hset : (oddSet a b).filter (fun N => N % M = c) = (Icc t0 t1).image (fun t => c + M * t) := by
    ext N
    simp only [mem_filter, mem_oddSet hb0.le, mem_image, mem_Icc]
    constructor
    · rintro ⟨⟨-, hNa, hNb⟩, hNc⟩
      refine ⟨N / M, ⟨?_, ?_⟩, ?_⟩
      · have e : (N : ℝ) = c + M * ((N / M : ℕ) : ℝ) := by
          have := Nat.mod_add_div N M; rw [hNc] at this; exact_mod_cast this.symm
        have : (a - c) / M ≤ ((N / M : ℕ) : ℝ) := by
          rw [div_le_iff₀ hMR]; linarith
        exact_mod_cast Nat.ceil_le.mpr this
      · have e : (N : ℝ) = c + M * ((N / M : ℕ) : ℝ) := by
          have := Nat.mod_add_div N M; rw [hNc] at this; exact_mod_cast this.symm
        refine Nat.le_floor ?_
        rw [le_div_iff₀ hMR]; linarith
      · have := Nat.mod_add_div N M; rw [hNc] at this; omega
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      have h0R : (t0 : ℝ) ≤ t := by exact_mod_cast h0
      have h1R : (t : ℝ) ≤ t1 := by exact_mod_cast h1
      refine ⟨⟨by rw [Nat.add_mod, Nat.mul_mod, hM2]; simp [hco], ?_, ?_⟩, ?_⟩
      · push_cast; nlinarith
      · push_cast; nlinarith
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have hinj : Set.InjOn (fun t => c + M * t) (Icc t0 t1 : Set ℕ) := by
    intro t _ t' _ h; simp only at h
    exact_mod_cast Nat.eq_of_mul_eq_mul_left hM0 (by omega)
  rw [hset, sum_image hinj]
  -- reindex to a progression
  have hre : ∑ t ∈ Icc t0 t1, 1 / (((c + M * t : ℕ)) : ℝ) =
      ∑ i ∈ range (t1 - t0 + 1), 1 / (((c : ℝ) + M * t0) + M * i) := by
    rw [show Icc t0 t1 = Ico t0 (t1 + 1) by ext; simp, sum_Ico_eq_sum_range,
      show t1 + 1 - t0 = t1 - t0 + 1 by omega]
    refine sum_congr rfl fun i _ => by push_cast; ring_nf
  rw [hre]
  set r := (c : ℝ) + M * t0 with hr
  have hr0 : 0 < r := by linarith
  obtain ⟨hlo, hhi⟩ := prog_sum_bounds hr0 hMR (t1 - t0)
  have hcast : ((t1 - t0 : ℕ) : ℝ) = t1 - t0 := by rw [Nat.cast_sub htt]
  have hend : r + M * ((t1 - t0 : ℕ) : ℝ) = c + M * t1 := by rw [hcast, hr]; ring
  have hend1 : r + M * (((t1 - t0 : ℕ) : ℝ) + 1) = c + M * (t1 + 1) := by rw [hcast, hr]; ring
  rw [hend] at hhi; rw [hend1] at hlo
  -- compare logs
  have hlogab : Real.log ((a + M) / a) ≤ M / a := by
    have := Real.log_le_sub_one_of_pos (show 0 < (a + M) / a by positivity)
    rwa [div_sub_one ha0.ne', add_sub_cancel_left] at this
  have hl0 : (0 : ℝ) < c + M * t1 := by
    have : (0 : ℝ) ≤ M * t1 := by positivity
    linarith
  have hu : Real.log ((c + M * t1) / r) ≤ Real.log (b / a) :=
    Real.log_le_log (by positivity) (div_le_div₀ hb0.le hl_hi ha0 hr_lo)
  have hl : Real.log (b / a) - M / a ≤ Real.log ((c + M * (t1 + 1)) / r) := by
    have h1 : Real.log (b / (a + M)) ≤ Real.log ((c + M * (t1 + 1)) / r) :=
      Real.log_le_log (by positivity) (div_le_div₀ (by positivity) hl_lo.le hr0 hr_hi.le)
    have h2 : Real.log (b / a) = Real.log (b / (a + M)) + Real.log ((a + M) / a) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    linarith
  have hiM : 0 ≤ 1 / (M : ℝ) := by positivity
  have hra : 1 / r ≤ 1 / a := one_div_le_one_div_of_le ha0 hr_lo
  have eM : 1 / (M : ℝ) * (M / a) = 1 / a := by field_simp
  rw [abs_le, div_eq_mul_one_div (Real.log (b / a)), mul_comm (Real.log (b / a))]
  constructor
  · have := mul_le_mul_of_nonneg_left hl hiM
    rw [mul_sub, eM] at this; linarith
  · have := mul_le_mul_of_nonneg_left hu hiM
    linarith

/-! ## (1.19): `N_y mod 2^k` is close to uniform (`SESSION 565`) -/

theorem card_odd_range_two_mul : ∀ m : ℕ, ((range (2 * m)).filter fun c => c % 2 = 1).card = m
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, range_add_one, filter_insert, range_add_one, filter_insert,
      if_pos (by omega), if_neg (by omega), card_insert_of_notMem (by simp), card_odd_range_two_mul m]

open Classical in
/-- **`N_y mod 2^k` is close to uniform**: with `W` the block mass and `M = 2^k` (`k ≥ 1`, `M ≤ a`, `a + M ≤ b`), the
total-variation error of Prop 1.9 is at most `M/(aW)`. -/
theorem delta_le {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (ha : ((2 : ℝ) ^ k) ≤ a) (hab : a + 2 ^ k ≤ b)
    (hW : 0 < ∑ N ∈ oddSet a b, 1 / (N : ℝ)) :
    ∑ c ∈ (range (2 ^ k)).filter (fun c => c % 2 = 1),
        |(∑ N ∈ oddSet a b, if N % 2 ^ k = c then (1 / (N : ℝ)) / ∑ N ∈ oddSet a b, 1 / (N : ℝ) else 0) -
          (1 / 2 : ℝ) ^ (k - 1)| ≤ 2 ^ k / (a * ∑ N ∈ oddSet a b, 1 / (N : ℝ)) := by
  set W := ∑ N ∈ oddSet a b, 1 / (N : ℝ) with hWdef
  set M : ℕ := 2 ^ k with hMdef
  have hM2 : M % 2 = 0 := by
    rw [hMdef]; obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]; simp
  have hM0 : 0 < M := by positivity
  have hMR : ((M : ℕ) : ℝ) = 2 ^ k := by rw [hMdef]; push_cast; ring
  have hMpos : (0 : ℝ) < M := by rw [hMR]; positivity
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have haM : (M : ℝ) ≤ a := by rw [hMR]; refine ha
  have habM : a + M ≤ b := by rw [hMR]; refine hab
  set T := (range M).filter (fun c => c % 2 = 1) with hT
  have hcardT : (T.card : ℝ) = M / 2 := by
    have : M = 2 * 2 ^ (k - 1) := by rw [hMdef, ← pow_succ']; congr 1; omega
    rw [hT, this, card_odd_range_two_mul]; push_cast; ring
  set s : ℕ → ℝ := fun c => ∑ N ∈ (oddSet a b).filter (fun N => N % M = c), 1 / (N : ℝ) with hs
  set L := Real.log (b / a) with hL
  have hcls : ∀ c ∈ T, |s c - L / M| ≤ 1 / a := fun c hc => by
    have hc' := mem_filter.mp hc
    refine class_sum_bounds (mem_range.mp hc'.1) hc'.2 hM2 haM habM
  -- `W = Σ_c s c`
  have hWs : W = ∑ c ∈ T, s c := by
    rw [hWdef]
    refine (sum_fiberwise_of_maps_to (g := fun N => N % M) (fun N hN => ?_) _).symm
    have hNo := (mem_filter.mp hN).2.1
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hM0), ?_⟩
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hM2)]; refine hNo
  have h2W : |2 * W - L| ≤ M / a := by
    have e : 2 * W - L = ∑ c ∈ T, (2 * (s c - L / M)) := by
      rw [hWs, sum_congr rfl fun c _ => show 2 * (s c - L / M) = 2 * s c - 2 * L / M by ring, sum_sub_distrib,
        ← mul_sum, sum_const, nsmul_eq_mul, hcardT]
      field_simp
    rw [e]
    calc |∑ c ∈ T, 2 * (s c - L / M)| ≤ ∑ c ∈ T, |2 * (s c - L / M)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ T, 2 * (1 / a) := sum_le_sum fun c hc => by rw [abs_mul, abs_two]; linarith [hcls c hc]
      _ = M / a := by rw [sum_const, nsmul_eq_mul, hcardT]; field_simp
  have hper : ∀ c ∈ T, |(∑ N ∈ oddSet a b, if N % 2 ^ k = c then (1 / (N : ℝ)) / W else 0) - (1 / 2 : ℝ) ^ (k - 1)| ≤
      2 / (a * W) := by
    intro c hc
    have e1 : (∑ N ∈ oddSet a b, if N % 2 ^ k = c then (1 / (N : ℝ)) / W else 0) = s c / W := by
      rw [hs, ← sum_filter, sum_div]
    have e2 : (1 / 2 : ℝ) ^ (k - 1) = 2 / M := by
      rw [hMR, one_div_pow, show (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) by rw [← pow_succ']; congr 1; omega]; field_simp
    rw [e1, e2]
    have e3 : s c / W - 2 / M = ((M * s c - L) - (2 * W - L)) / (M * W) := by field_simp; ring
    rw [e3, abs_div, abs_of_pos (mul_pos hMpos hW)]
    have hMs : |M * s c - L| ≤ M / a := by
      have : M * s c - L = M * (s c - L / M) := by field_simp
      rw [this, abs_mul, abs_of_pos hMpos]
      calc (M : ℝ) * |s c - L / M| ≤ M * (1 / a) := mul_le_mul_of_nonneg_left (hcls c hc) hMpos.le
        _ = M / a := by ring
    rw [div_le_div_iff₀ (mul_pos hMpos hW) (mul_pos ha0 hW)]
    have := abs_sub (M * s c - L) (2 * W - L)
    calc |M * s c - L - (2 * W - L)| * (a * W) ≤ (M / a + M / a) * (a * W) :=
          mul_le_mul_of_nonneg_right (this.trans (add_le_add hMs h2W)) (mul_pos ha0 hW).le
      _ = 2 * (M * W) := by field_simp; ring
  calc ∑ c ∈ T, |(∑ N ∈ oddSet a b, if N % 2 ^ k = c then (1 / (N : ℝ)) / W else 0) - (1 / 2 : ℝ) ^ (k - 1)|
      ≤ ∑ c ∈ T, 2 / (a * W) := sum_le_sum hper
    _ = 2 ^ k / (a * W) := by rw [sum_const, nsmul_eq_mul, hcardT, hMR]; field_simp

/-! ## (1.19): the deterministic and probabilistic steps (`SESSION 566`) -/

/-- **The deterministic step of (1.19)**, real form: a large valuation sum brings the orbit below `x`. -/
theorem reach_of_vsum {x b : ℝ} {N n κ : ℕ} (hN : N % 2 = 1) (hNb : (N : ℝ) ≤ b) (hκ : κ ≤ (vlist (vvec n N)).sum)
    (hx : 3 ^ n * (b / 2 ^ κ + 1) ≤ x) : Reach x N := by
  refine ⟨n, ?_⟩
  set s := (vlist (vvec n N)).sum with hs
  have h := syr_iterate_le hN n
  rw [← hs] at h
  have hR : (2 : ℝ) ^ s * (syr^[n] N : ℝ) ≤ 3 ^ n * (N + 2 ^ s) := by exact_mod_cast h
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hκs : (2 : ℝ) ^ κ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hκ
  have hb0 : 0 ≤ b := le_trans (Nat.cast_nonneg N) hNb
  have h1 : (syr^[n] N : ℝ) ≤ 3 ^ n * (N / 2 ^ s + 1) := by
    have e : (2 : ℝ) ^ s * (3 ^ n * (N / 2 ^ s + 1)) = 3 ^ n * (N + 2 ^ s) := by field_simp
    rw [← e] at hR
    refine le_of_mul_le_mul_left hR h2s
  have h2 : (N : ℝ) / 2 ^ s ≤ b / 2 ^ κ :=
    div_le_div₀ hb0 hNb (by positivity) hκs
  calc (syr^[n] N : ℝ) ≤ 3 ^ n * (N / 2 ^ s + 1) := h1
    _ ≤ 3 ^ n * (b / 2 ^ κ + 1) := by gcongr
    _ ≤ x := hx

open Classical in
/-- **The probabilistic step of (1.19)**: under the logarithmic law on `[a, b]`, a valuation sum below `κ` over `n` steps
(`10κ ≤ 17n`) has probability at most `ρ^n + 2·2^{3n}/(aW) + 2(8/9)^n`. -/
theorem plog_small_le {a b : ℝ} {n κ : ℕ} (hn : 1 ≤ n) (hκ : 10 * κ ≤ 17 * n) (ha : (2 : ℝ) ^ (3 * n) ≤ a)
    (hab : a + 2 ^ (3 * n) ≤ b) :
    Plog a b (fun N => (vlist (vvec n N)).sum < κ) ≤
      rho17 ^ n + 2 * ((2 : ℝ) ^ (3 * n) / (a * ∑ N ∈ oddSet a b, 1 / (N : ℝ))) + 2 * (8 / 9 : ℝ) ^ n := by
  set S := oddSet a b with hS
  set W := ∑ N ∈ S, 1 / (N : ℝ) with hW
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 ≤ b := by have : (0 : ℝ) < 2 ^ (3 * n) := by positivity
                         linarith
  have hSodd : ∀ N ∈ S, N % 2 = 1 := fun N hN => ((mem_oddSet hb0).mp hN).1
  have hW0 : 0 < W := by
    have h8 : (2 : ℝ) ≤ 2 ^ (3 * n) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (3 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨N0, hN0⟩ := oddSet_nonempty ha0.le (show a + 2 ≤ b by linarith)
    refine sum_pos (fun N hN => ?_) ⟨N0, hN0⟩
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := hSodd N hN; omega)
    positivity
  set μ : ℕ → ℝ := fun N => 1 / (N : ℝ) / W with hμ
  have hμ0 : ∀ N, 0 ≤ μ N := fun N => by positivity
  have hμ1 : ∑ N ∈ S, μ N = 1 := by rw [hμ, ← sum_div, div_self hW0.ne']
  -- the event as a sum of `PN`
  have hev : Plog a b (fun N => (vlist (vvec n N)).sum < κ) = ∑ b ∈ smallSet n κ, PN μ S b := by
    rw [sum_PN_eq hSodd]
    unfold Plog
    rw [← hS, ← hW, sum_div]
    refine sum_congr rfl fun N _ => ?_
    have : (vlist (vvec n N)).sum < κ ↔ vvec n N ∈ smallSet n κ := by rw [mem_smallSet, vlist_sum]
    by_cases h : (vlist (vvec n N)).sum < κ
    · rw [if_pos h, if_pos (this.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (this.mpr h')), zero_div]
  rw [hev]
  -- weights of the small set
  have hwt : ∑ b ∈ smallSet n κ, weight n b ≤ rho17 ^ n := by
    have h1 : ∑ b ∈ smallSet n κ, weight n b = ∑ b ∈ smallSet n κ,
        weight n b * (if ∑ i, (b i + 1) < κ then (1 : ℝ) else 0) :=
      sum_congr rfl fun b hb => by rw [if_pos ((mem_smallSet b).mp hb), mul_one]
    have h2 : ∑ b ∈ smallSet n κ, weight n b * (if ∑ i, (b i + 1) < κ then (1 : ℝ) else 0) ≤
        Pr n (fun b => ∑ i, (b i + 1) < κ) := by
      rw [Pr_eq_tsum]
      refine (summable_weight_ite _).sum_le_tsum _ fun b _ => mul_nonneg (weight_nonneg n b) (by split_ifs <;> norm_num)
    rw [h1]; refine h2.trans (Pr_vsum_lt_rho n κ hκ)
  -- Prop 1.9 with `k = 3n`
  have h19 := prop19 μ S hμ0 hμ1 n (3 * n) (smallSet n κ)
  have hδ := delta_le (k := 3 * n) (by omega) ha hab hW0
  have e89 : (3 : ℝ) ^ n * (2 / 3) ^ (3 * n) = (8 / 9) ^ n := by
    rw [pow_mul, ← mul_pow]; norm_num
  rw [e89] at h19
  have hδ' : ∑ c ∈ (range (2 ^ (3 * n))).filter (fun c => c % 2 = 1),
      |(∑ N ∈ S, if N % 2 ^ (3 * n) = c then μ N else 0) - (1 / 2 : ℝ) ^ (3 * n - 1)| ≤ 2 ^ (3 * n) / (a * W) := hδ
  have hsplit : ∑ b ∈ smallSet n κ, PN μ S b ≤ ∑ b ∈ smallSet n κ, weight n b +
      ∑ b ∈ smallSet n κ, |PN μ S b - weight n b| := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun b _ => by linarith [le_abs_self (PN μ S b - weight n b)]
  linarith

/-! ## Tao's (1.19) (`SESSION 567`) -/

theorem rho17_le : rho17 ≤ (2 : ℝ) ^ (-(1 / 100 : ℝ)) := by
  set q : ℝ := (10 : ℝ) ^ 17 / (13 ^ 10 * 7 ^ 7) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq10 : q ^ (10 : ℕ) ≤ 1 / 2 := by rw [hq]; norm_num
  have hq' : q ≤ (1 / 2 : ℝ) ^ (1 / 10 : ℝ) := by
    calc q = (q ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]; norm_num
      _ ≤ (1 / 2 : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hq10 (by norm_num)
  unfold rho17
  rw [← hq]
  calc q ^ (1 / 10 : ℝ) ≤ ((1 / 2 : ℝ) ^ (1 / 10 : ℝ)) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow hq0 hq' (by norm_num)
    _ = (2 : ℝ) ^ (-(1 / 100 : ℝ)) := by
        rw [← Real.rpow_mul (by norm_num), one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        norm_num

theorem eight_ninths_le : (8 / 9 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 100 : ℝ)) := by
  have h : (8 / 9 : ℝ) ^ (100 : ℕ) ≤ 1 / 2 := by norm_num
  calc (8 / 9 : ℝ) = ((8 / 9 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ (1 / 2 : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = (2 : ℝ) ^ (-(1 / 100 : ℝ)) := by rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]

/-- `r^n ≤ (2^n)^{−1/100}` whenever `0 ≤ r ≤ 2^{−1/100}`. -/
theorem pow_le_P {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ (2 : ℝ) ^ (-(1 / 100 : ℝ))) (n : ℕ) :
    r ^ n ≤ ((2 : ℝ) ^ n) ^ (-(1 / 100 : ℝ)) := by
  calc r ^ n ≤ ((2 : ℝ) ^ (-(1 / 100 : ℝ))) ^ n := pow_le_pow_left₀ h0 h n
    _ = ((2 : ℝ) ^ n) ^ (-(1 / 100 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 n, ← Real.rpow_mul (by norm_num),
          mul_comm]

/-- `3^n ≤ (2^n)^{8/5}`, from `3^{10} ≤ 2^{16}`. -/
theorem three_pow_le_P (n : ℕ) : (3 : ℝ) ^ n ≤ ((2 : ℝ) ^ n) ^ (8 / 5 : ℝ) := by
  have h : ((3 : ℝ) ^ n) ^ (10 : ℕ) ≤ ((2 : ℝ) ^ n) ^ (16 : ℕ) := by
    rw [← pow_mul, ← pow_mul, mul_comm, pow_mul, mul_comm n 16, pow_mul]
    refine pow_le_pow_left₀ (by norm_num) (by norm_num) n
  calc (3 : ℝ) ^ n = (((3 : ℝ) ^ n) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ n) 10, ← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ (((2 : ℝ) ^ n) ^ (16 : ℕ)) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = ((2 : ℝ) ^ n) ^ (8 / 5 : ℝ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ n) 16, ← Real.rpow_mul (by positivity)]; norm_num

/-- `3^n / 2^κ ≤ 2·(2^n)^{−1/10}` when `17n ≤ 10κ + 9`, from `2·3^{10} ≤ 2^{17}`. -/
theorem three_div_two_le_P {n κ : ℕ} (hκ : 17 * n ≤ 10 * κ + 9) :
    (3 : ℝ) ^ n / 2 ^ κ ≤ 2 * ((2 : ℝ) ^ n) ^ (-(1 / 10 : ℝ)) := by
  set P : ℝ := (2 : ℝ) ^ n with hP
  have hP0 : 0 < P := by positivity
  have h10 : ((3 : ℝ) ^ n / 2 ^ κ) ^ (10 : ℕ) ≤ 2 ^ 9 / P := by
    rw [div_pow, ← pow_mul, ← pow_mul, div_le_div_iff₀ (by positivity) hP0]
    have h1 : (3 : ℝ) ^ (n * 10) * 2 ^ n ≤ (2 : ℝ) ^ (17 * n) := by
      rw [mul_comm n 10, pow_mul, mul_comm 17 n, pow_mul', ← mul_pow]
      refine pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h2 : (2 : ℝ) ^ (17 * n) ≤ 2 ^ 9 * 2 ^ (κ * 10) := by
      rw [← pow_add]; refine pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hP]; linarith
  calc (3 : ℝ) ^ n / 2 ^ κ = (((3 : ℝ) ^ n / 2 ^ κ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ n / 2 ^ κ) 10, ← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ (2 ^ 9 / P) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) h10 (by norm_num)
    _ = (2 : ℝ) ^ (9 / 10 : ℝ) * P ^ (-(1 / 10 : ℝ)) := by
        rw [Real.div_rpow (by norm_num) hP0.le, Real.rpow_neg hP0.le, div_eq_mul_inv]
        congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ 2 * P ^ (-(1 / 10 : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (2 : ℝ) ^ (9 / 10 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2

/-- The step count of (1.19): for `x ≥ 2^{10}` there is `n ≥ 1` with `2^n ≤ x^{1/10} ≤ 2·2^n`. -/
theorem exists_n_119 {x : ℝ} (hx : (2 : ℝ) ^ (10 : ℕ) ≤ x) :
    ∃ n : ℕ, 1 ≤ n ∧ (2 : ℝ) ^ n ≤ x ^ (1 / 10 : ℝ) ∧ x ^ (1 / 10 : ℝ) ≤ 2 * 2 ^ n := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  set t := x ^ (1 / 10 : ℝ) with ht
  have ht2 : 2 ≤ t := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ t := Real.rpow_le_rpow (by positivity) hx (by norm_num)
  set n := ⌊Real.logb 2 t⌋₊ with hn
  have hl1 : 1 ≤ Real.logb 2 t := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using ht2
  refine ⟨n, Nat.le_floor (by simpa using hl1), ?_, ?_⟩
  · calc (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
      _ ≤ 2 ^ (Real.logb 2 t) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by linarith))
      _ = t := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  · have hlt : Real.logb 2 t < n + 1 := Nat.lt_floor_add_one _
    calc t = 2 ^ (Real.logb 2 t) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      _ ≤ 2 ^ ((n : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt.le
      _ = 2 * 2 ^ n := by rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast]; ring

set_option maxHeartbeats 2000000 in
/-- **Tao's (1.19)**, per block: for `1 < α` with `α³ ≤ 201/200`, the orbit of `N ~ Log(2ℕ+1 ∩ [y, y^α])` fails to reach
`[1, x]` with probability `≤ C x^{−1/1000}`, uniformly for `x ≤ y ≤ x^{α²}`. -/
theorem eq119_block {α : ℝ} (hα : 1 < α) (hα3 : α ^ 3 ≤ 201 / 200) : ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ y : ℝ, x ≤ y →
    y ≤ x ^ (α ^ 2) → Plog y (y ^ α) (fun N => ¬Reach x N) ≤ C * x ^ (-(1 / 1000 : ℝ)) := by
  refine ⟨6, max (Real.exp (4 / (α - 1))) ((2 : ℝ) ^ (1000 : ℕ)), fun x hx y hxy hyx => ?_⟩
  have hxe : Real.exp (4 / (α - 1)) ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ^ (1000 : ℕ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx2
  have hx1 : 1 ≤ x := le_trans (one_le_pow₀ (by norm_num)) hx2
  obtain ⟨n, hn1, hP1, hP2⟩ := exists_n_119 (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hx2)
  have h100 : (2 : ℝ) ^ (100 : ℕ) ≤ x ^ (1 / 10 : ℝ) := by
    calc (2 : ℝ) ^ (100 : ℕ) = ((2 : ℝ) ^ (1000 : ℕ)) ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ x ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hx2 (by norm_num)
  clear hx hx2
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  set P : ℝ := (2 : ℝ) ^ n with hP
  have hP0 : 0 < P := by positivity
  -- `P^{10} ≤ x ≤ 2^{10} P^{10}`
  have hx10 : x = (x ^ (1 / 10 : ℝ)) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hPx : P ^ (10 : ℕ) ≤ x := by rw [hx10]; refine pow_le_pow_left₀ hP0.le hP1 10
  have hxP : x ≤ (2 * P) ^ (10 : ℕ) := by
    rw [hx10]; refine pow_le_pow_left₀ (by positivity) hP2 10
  -- `P ≥ 2^{99}`
  have hPbig : (2 : ℝ) ^ (99 : ℕ) ≤ P := by
    have h := h100.trans hP2
    rw [show (2 : ℝ) ^ (100 : ℕ) = 2 * 2 ^ (99 : ℕ) by norm_num] at h
    refine le_of_mul_le_mul_left h (by norm_num)
  clear h100
  have hP1' : 1 ≤ P := le_trans (one_le_pow₀ (by norm_num)) hPbig
  -- the block
  set b := y ^ α with hb
  have hyb : Real.log (b / y) = (α - 1) * Real.log y := by
    rw [hb, Real.log_div (by positivity) hy0.ne', Real.log_rpow hy0]; ring
  have hlogy : 4 / (α - 1) ≤ Real.log y := by
    rw [← Real.log_exp (4 / (α - 1))]; refine Real.log_le_log (Real.exp_pos _) (hxe.trans hxy)
  have hlb : 4 ≤ Real.log (b / y) := by
    rw [hyb]; have h := mul_le_mul_of_nonneg_left hlogy (by linarith : (0 : ℝ) ≤ α - 1)
    rwa [mul_div_cancel₀ _ (by linarith)] at h
  have hb2 : 2 * y ≤ b := by
    have : (2 : ℝ) ≤ b / y := by
      have h := Real.add_one_le_exp (Real.log (b / y))
      rw [Real.exp_log (by positivity)] at h; linarith
    rw [le_div_iff₀ hy0] at this; linarith
  have hP3 : P ^ (3 : ℕ) ≤ y := by
    have : P ^ (3 : ℕ) ≤ P ^ (10 : ℕ) := pow_le_pow_right₀ hP1' (by norm_num)
    linarith
  have h23 : (2 : ℝ) ^ (3 * n) = P ^ (3 : ℕ) := by rw [hP, ← pow_mul, mul_comm]
  -- `W ≥ 1`
  have hy2 : (2 : ℝ) ≤ y := by
    have h2P : (2 : ℝ) ≤ P := le_trans (by norm_num) hPbig
    have : P ≤ P ^ (3 : ℕ) := by
      calc P = P ^ (1 : ℕ) := (pow_one P).symm
        _ ≤ P ^ (3 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hW : 1 ≤ ∑ N ∈ oddSet y b, 1 / (N : ℝ) := by
    have hc := class_sum_bounds (M := 2) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast hy2)
      (show y + ((2 : ℕ) : ℝ) ≤ b by push_cast; linarith)
    have hfil : (oddSet y b).filter (fun N => N % 2 = 1) = oddSet y b :=
      filter_true_of_mem fun N hN => ((mem_oddSet (by linarith)).mp hN).1
    rw [hfil, abs_le] at hc
    have : 1 / y ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hy2
    push_cast at hc; linarith [hc.1]
  -- the probabilistic bound
  set κ := 17 * n / 10 with hκ
  have hκ1 : 10 * κ ≤ 17 * n := by omega
  have hκ2 : 17 * n ≤ 10 * κ + 9 := by omega
  have hsmall := plog_small_le (a := y) (b := b) hn1 hκ1 (by rw [h23]; refine hP3) (by rw [h23]; linarith)
  rw [h23] at hsmall
  -- `¬Reach x` implies a small valuation sum
  have hmono : Plog y b (fun N => ¬Reach x N) ≤ Plog y b (fun N => (vlist (vvec n N)).sum < κ) := by
    classical
    unfold Plog
    refine div_le_div_of_nonneg_right (sum_le_sum fun N hN => ?_) (sum_nonneg fun _ _ => by positivity)
    obtain ⟨hNo, -, hNb⟩ := (mem_oddSet (by linarith)).mp hN
    by_cases hr : Reach x N
    · rw [if_neg (not_not.mpr hr)]; split_ifs <;> positivity
    · rw [if_pos hr, if_pos]
      by_contra hk; push Not at hk
      refine hr (reach_of_vsum hNo hNb hk ?_)
      -- `3^n (b/2^κ + 1) ≤ x`
      have h3 := three_pow_le_P n
      have hd := three_div_two_le_P hκ2
      rw [← hP] at h3 hd
      have hbx : b ≤ x * (2 * P) ^ (1 / 20 : ℝ) := by
        have h1 : b ≤ x ^ (α ^ 3) := by
          rw [hb]
          calc y ^ α ≤ (x ^ (α ^ 2)) ^ α := Real.rpow_le_rpow hy0.le hyx (by linarith)
            _ = x ^ (α ^ 3) := by rw [← Real.rpow_mul hx0.le]; ring_nf
        have h2 : x ^ (α ^ 3) ≤ x ^ (1 + 1 / 200 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        have h3 : x ^ (1 + 1 / 200 : ℝ) = x * x ^ (1 / 200 : ℝ) := by rw [Real.rpow_add hx0, Real.rpow_one]
        have h4 : x ^ (1 / 200 : ℝ) ≤ (2 * P) ^ (1 / 20 : ℝ) := by
          calc x ^ (1 / 200 : ℝ) ≤ ((2 * P) ^ (10 : ℕ)) ^ (1 / 200 : ℝ) := Real.rpow_le_rpow hx0.le hxP (by norm_num)
            _ = (2 * P) ^ (1 / 20 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        calc b ≤ x ^ (α ^ 3) := h1
          _ ≤ x * x ^ (1 / 200 : ℝ) := h3 ▸ h2
          _ ≤ x * (2 * P) ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_left h4 hx0.le
      -- `(2P)^{1/20}·2·P^{−1/10} ≤ 1/2`
      have hkey : (2 * P) ^ (1 / 20 : ℝ) * (2 * P ^ (-(1 / 10 : ℝ))) ≤ 1 / 2 := by
        rw [Real.mul_rpow (by norm_num) hP0.le]
        have e : (2 : ℝ) ^ (1 / 20 : ℝ) * P ^ (1 / 20 : ℝ) * (2 * P ^ (-(1 / 10 : ℝ))) =
            2 * 2 ^ (1 / 20 : ℝ) * P ^ (-(1 / 20 : ℝ)) := by
          rw [show (-(1 / 20 : ℝ)) = 1 / 20 + -(1 / 10) by norm_num, Real.rpow_add hP0]; ring
        rw [e]
        have h22 : (2 : ℝ) ^ (1 / 20 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / 20 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        have hPn : P ^ (-(1 / 20 : ℝ)) ≤ 1 / 8 := by
          calc P ^ (-(1 / 20 : ℝ)) ≤ ((2 : ℝ) ^ (99 : ℕ)) ^ (-(1 / 20 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hPbig (by norm_num)
            _ ≤ ((2 : ℝ) ^ (60 : ℕ)) ^ (-(1 / 20 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by norm_num)
            _ = 1 / 8 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        have : 0 ≤ P ^ (-(1 / 20 : ℝ)) := by positivity
        nlinarith
      have h3x : P ^ (8 / 5 : ℝ) ≤ x / 2 := by
        have : P ^ (8 / 5 : ℝ) * 2 ≤ P ^ (10 : ℕ) := by
          rw [← Real.rpow_natCast, show ((10 : ℕ) : ℝ) = 8 / 5 + 42 / 5 by norm_num, Real.rpow_add hP0]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (2 : ℝ) ≤ P := le_trans (by norm_num) hPbig
            _ = P ^ (1 : ℝ) := (Real.rpow_one P).symm
            _ ≤ P ^ (42 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1' (by norm_num)
        linarith
      have hb0 : 0 ≤ b := by linarith
      calc (3 : ℝ) ^ n * (b / 2 ^ κ + 1) = b * ((3 : ℝ) ^ n / 2 ^ κ) + 3 ^ n := by ring
        _ ≤ x * (2 * P) ^ (1 / 20 : ℝ) * (2 * P ^ (-(1 / 10 : ℝ))) + P ^ (8 / 5 : ℝ) := by
            gcongr
        _ ≤ x * (1 / 2) + x / 2 := by
            rw [mul_assoc]; gcongr
        _ = x := by ring
  -- the error terms
  have hρ := pow_le_P rho17_nonneg rho17_le n
  have h89 := pow_le_P (by norm_num) eight_ninths_le n
  rw [← hP] at hρ h89
  have hmid : P ^ (3 : ℕ) / (y * ∑ N ∈ oddSet y b, 1 / (N : ℝ)) ≤ P ^ (-(1 / 100 : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : P ^ (3 : ℕ) * P ^ (1 / 100 : ℝ) ≤ y := by
      have : P ^ (3 : ℕ) * P ^ (1 / 100 : ℝ) ≤ P ^ (10 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hP0, ← Real.rpow_natCast P 10]
        refine Real.rpow_le_rpow_of_exponent_le hP1' (by norm_num)
      linarith
    have h2 : P ^ (-(1 / 100 : ℝ)) * P ^ (1 / 100 : ℝ) = 1 := by rw [← Real.rpow_add hP0]; simp
    calc P ^ (3 : ℕ) = P ^ (3 : ℕ) * P ^ (1 / 100 : ℝ) * P ^ (-(1 / 100 : ℝ)) := by
          rw [mul_assoc, mul_comm (P ^ (1 / 100 : ℝ)), h2, mul_one]
      _ ≤ y * P ^ (-(1 / 100 : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ P ^ (-(1 / 100 : ℝ)) * (y * ∑ N ∈ oddSet y b, 1 / (N : ℝ)) := by
          rw [mul_comm]; refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hy0.le hW) (by positivity)
  -- `P^{−1/100} ≤ 2^{1/100} x^{−1/1000}`
  have hPx' : P ^ (-(1 / 100 : ℝ)) ≤ 2 ^ (1 / 100 : ℝ) * x ^ (-(1 / 1000 : ℝ)) := by
    have hh : x ^ (1 / 10 : ℝ) / 2 ≤ P := by linarith
    calc P ^ (-(1 / 100 : ℝ)) ≤ (x ^ (1 / 10 : ℝ) / 2) ^ (-(1 / 100 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hh (by norm_num)
      _ = 2 ^ (1 / 100 : ℝ) * x ^ (-(1 / 1000 : ℝ)) := by
          rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hx0.le,
            show (1 / 10 : ℝ) * -(1 / 100) = -(1 / 1000) by norm_num, div_eq_mul_inv,
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
  have h2c : (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 6 / 5 := by
    have : ((2 : ℝ) ^ (1 / 100 : ℝ)) ^ (100 : ℕ) ≤ (6 / 5) ^ (100 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact_mod_cast (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp this
  have hxc : 0 ≤ x ^ (-(1 / 1000 : ℝ)) := by positivity
  calc Plog y b (fun N => ¬Reach x N) ≤ rho17 ^ n + 2 * (P ^ (3 : ℕ) / (y * ∑ N ∈ oddSet y b, 1 / (N : ℝ))) +
        2 * (8 / 9 : ℝ) ^ n := hmono.trans hsmall
    _ ≤ 5 * P ^ (-(1 / 100 : ℝ)) := by linarith
    _ ≤ 5 * (2 ^ (1 / 100 : ℝ) * x ^ (-(1 / 1000 : ℝ))) := by linarith
    _ ≤ 6 * x ^ (-(1 / 1000 : ℝ)) := by nlinarith

/-- **Tao's (1.19)** in the form of `Prop111`: for `1 < α` with `α³ ≤ 201/200`, both blocks `[x^α, x^{α²}]` and
`[x^{α²}, x^{α³}]` fail to reach `[1, x]` with probability `≤ C x^{−c}`. -/
theorem eq119 {α : ℝ} (hα : 1 < α) (hα3 : α ^ 3 ≤ 201 / 200) : ∃ c : ℝ, 0 < c ∧ ∃ C x0 : ℝ, ∀ x ≥ x0,
    Plog (x ^ α) (x ^ α ^ 2) (fun N => ¬Reach x N) ≤ C * x ^ (-c) ∧
    Plog (x ^ α ^ 2) (x ^ α ^ 3) (fun N => ¬Reach x N) ≤ C * x ^ (-c) := by
  obtain ⟨C, x0, h⟩ := eq119_block hα hα3
  refine ⟨1 / 1000, by norm_num, C, max x0 1, fun x hx => ?_⟩
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 ≤ x := by linarith
  have hα1 : 1 ≤ α ^ 2 := one_le_pow₀ hα.le
  have e1 : (x ^ α) ^ α = x ^ α ^ 2 := by rw [← Real.rpow_mul hxpos]; ring_nf
  have e2 : (x ^ α ^ 2) ^ α = x ^ α ^ 3 := by rw [← Real.rpow_mul hxpos]; ring_nf
  constructor
  · have := h x hx0 (x ^ α) (Real.self_le_rpow_of_one_le hx1 hα.le)
      (Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith))
    rwa [e1] at this
  · have := h x hx0 (x ^ α ^ 2) (Real.self_le_rpow_of_one_le hx1 hα1) le_rfl
    rwa [e2] at this

/-! ## (1.20) begun: Tao's Lemma 2.2, sub-linear deviations of valuation sums (`SESSION 568`) -/

theorem inv_one_sub_sq_le_exp {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) : (1 - δ ^ 2)⁻¹ ≤ Real.exp (2 * δ ^ 2) := by
  have hu : δ ^ 2 ≤ 1 / 4 := by nlinarith
  have hpos : 0 < 1 - δ ^ 2 := by linarith
  calc (1 - δ ^ 2)⁻¹ ≤ 1 + 2 * δ ^ 2 := by
        rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith [sq_nonneg δ]
    _ ≤ Real.exp (2 * δ ^ 2) := by have := Real.add_one_le_exp (2 * δ ^ 2); linarith

/-- **Upper tail of a partial valuation sum** (a sub-linear Chernoff bound): for `0 < δ ≤ 1/2` and real `λ ≥ 0`,
`P(Ssum ≥ 2(j+1) + λ) ≤ exp(2(j+1)δ² − λδ/2)`. -/
theorem Pr_Ssum_upper {n j : ℕ} (hj : j < n) {δ lam : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hlam : 0 ≤ lam) :
    Pr n (fun a => 2 * ((j : ℝ) + 1) + lam ≤ Ssum (ext a) j) ≤ Real.exp (2 * ((j : ℝ) + 1) * δ ^ 2 - lam * δ / 2) := by
  set t := 1 + δ with ht
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  set T := 2 * ((j : ℝ) + 1) + lam with hT
  have hE := (hasSum_pow_Ssum hj ht0.le (by linarith)).div_const (t ^ T)
  have hmom := Pr_le_moment n (fun a => T ≤ Ssum (ext a) j) (f := fun a => t ^ Ssum (ext a) j / t ^ T)
    (fun a => by positivity) (fun a ha => by
      rw [le_div_iff₀ (by positivity), one_mul, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le ht1 ha) (hE.congr_fun fun a => by ring)
  refine hmom.trans ?_
  -- `(t/(2−t))^{j+1}/t^T = (1−δ²)^{−(j+1)} t^{−λ}`
  have h2t : 2 - t = 1 - δ := by rw [ht]; ring
  have hT' : t ^ T = (t ^ (2 : ℕ)) ^ (j + 1) * t ^ lam := by
    rw [hT, Real.rpow_add ht0, ← Real.rpow_natCast, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; push_cast; ring_nf
  have e : (t / (2 - t)) ^ (j + 1) / t ^ T = ((1 - δ ^ 2)⁻¹) ^ (j + 1) / t ^ lam := by
    have hb : (1 + δ) / (1 - δ) / (1 + δ) ^ 2 = (1 - δ ^ 2)⁻¹ := by
      have h1 : 1 - δ ≠ 0 := by linarith
      have h2 : 1 - δ ^ 2 ≠ 0 := by nlinarith
      have h3 : 1 + δ ≠ 0 := by linarith
      field_simp; ring
    rw [hT', h2t, ← hb, ht, div_pow, div_pow, div_pow]; field_simp
  rw [e]
  have h1 : ((1 - δ ^ 2)⁻¹) ^ (j + 1) ≤ Real.exp (2 * ((j : ℝ) + 1) * δ ^ 2) := by
    calc ((1 - δ ^ 2)⁻¹) ^ (j + 1) ≤ (Real.exp (2 * δ ^ 2)) ^ (j + 1) :=
          pow_le_pow_left₀ (by have : δ ^ 2 < 1 := by nlinarith
                               positivity) (inv_one_sub_sq_le_exp hδ0.le hδ1) _
      _ = Real.exp (2 * ((j : ℝ) + 1) * δ ^ 2) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h2 : Real.exp (lam * δ / 2) ≤ t ^ lam := by
    rw [Real.rpow_def_of_pos ht0]
    refine Real.exp_le_exp.mpr ?_
    have hlog : δ / 2 ≤ Real.log t := by
      have := Real.one_sub_inv_le_log_of_pos ht0
      have e2 : 1 - t⁻¹ = δ / t := by rw [ht]; field_simp; ring
      rw [e2] at this
      have : δ / 2 ≤ δ / t := div_le_div_of_nonneg_left hδ0.le ht0 (by linarith)
      linarith
    nlinarith
  rw [Real.exp_sub, div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
  calc ((1 - δ ^ 2)⁻¹) ^ (j + 1) * Real.exp (lam * δ / 2) ≤ Real.exp (2 * ((j : ℝ) + 1) * δ ^ 2) * t ^ lam :=
        mul_le_mul h1 h2 (by positivity) (by positivity)

/-- **Lower tail of a partial valuation sum**: for `0 < δ ≤ 1/2` and real `λ ≥ 0`,
`P(Ssum ≤ 2(j+1) − λ) ≤ exp(2(j+1)δ² − λδ)`. -/
theorem Pr_Ssum_lower {n j : ℕ} (hj : j < n) {δ lam : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hlam : 0 ≤ lam) :
    Pr n (fun a => (Ssum (ext a) j : ℝ) ≤ 2 * ((j : ℝ) + 1) - lam) ≤ Real.exp (2 * ((j : ℝ) + 1) * δ ^ 2 - lam * δ) := by
  set t := 1 - δ with ht
  have ht1 : t ≤ 1 := by linarith
  have ht0 : 0 < t := by linarith
  set T := 2 * ((j : ℝ) + 1) - lam with hT
  have hE := (hasSum_pow_Ssum hj ht0.le (by linarith)).div_const (t ^ T)
  have hmom := Pr_le_moment n (fun a => (Ssum (ext a) j : ℝ) ≤ T) (f := fun a => t ^ Ssum (ext a) j / t ^ T)
    (fun a => by positivity) (fun a ha => by
      rw [le_div_iff₀ (by positivity), one_mul, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ha) (hE.congr_fun fun a => by ring)
  refine hmom.trans ?_
  have h2t : 2 - t = 1 + δ := by rw [ht]; ring
  have hT' : t ^ T = (t ^ (2 : ℕ)) ^ (j + 1) / t ^ lam := by
    rw [hT, Real.rpow_sub ht0, ← Real.rpow_natCast, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; push_cast; ring_nf
  have e : (t / (2 - t)) ^ (j + 1) / t ^ T = ((1 - δ ^ 2)⁻¹) ^ (j + 1) * t ^ lam := by
    have hb : (1 - δ) / (1 + δ) / (1 - δ) ^ 2 = (1 - δ ^ 2)⁻¹ := by
      have h1 : 1 - δ ≠ 0 := by linarith
      have h2 : 1 - δ ^ 2 ≠ 0 := by nlinarith
      have h3 : 1 + δ ≠ 0 := by linarith
      field_simp; ring
    rw [hT', h2t, ← hb, ht, div_pow, div_pow, div_pow]; field_simp
  rw [e]
  have h1 : ((1 - δ ^ 2)⁻¹) ^ (j + 1) ≤ Real.exp (2 * ((j : ℝ) + 1) * δ ^ 2) := by
    calc ((1 - δ ^ 2)⁻¹) ^ (j + 1) ≤ (Real.exp (2 * δ ^ 2)) ^ (j + 1) :=
          pow_le_pow_left₀ (by have : δ ^ 2 < 1 := by nlinarith
                               positivity) (inv_one_sub_sq_le_exp hδ0.le hδ1) _
      _ = Real.exp (2 * ((j : ℝ) + 1) * δ ^ 2) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h2 : t ^ lam ≤ Real.exp (-(lam * δ)) := by
    rw [Real.rpow_def_of_pos ht0]
    refine Real.exp_le_exp.mpr ?_
    have hlog : Real.log t ≤ -δ := by
      have := Real.log_le_sub_one_of_pos ht0; rw [ht] at this ⊢; linarith
    nlinarith
  rw [show 2 * ((j : ℝ) + 1) * δ ^ 2 - lam * δ = 2 * ((j : ℝ) + 1) * δ ^ 2 + -(lam * δ) by ring, Real.exp_add]
  refine mul_le_mul h1 h2 (by positivity) (by positivity)

/-- **Tao's Lemma 2.2, two-sided**: for `0 ≤ λ ≤ 4(j+1)`,
`P(|Ssum − 2(j+1)| ≥ λ) ≤ 2 exp(−λ²/(32(j+1)))`. -/
theorem Pr_Ssum_dev {n j : ℕ} (hj : j < n) {lam : ℝ} (hlam : 0 ≤ lam) (hlam4 : lam ≤ 4 * ((j : ℝ) + 1)) :
    Pr n (fun a => 2 * ((j : ℝ) + 1) + lam ≤ Ssum (ext a) j ∨ (Ssum (ext a) j : ℝ) ≤ 2 * ((j : ℝ) + 1) - lam) ≤
      2 * Real.exp (-(lam ^ 2 / (32 * ((j : ℝ) + 1)))) := by
  set m : ℝ := (j : ℝ) + 1 with hm
  have hm0 : 0 < m := by positivity
  rcases hlam.eq_or_lt with h0 | hpos
  · subst h0
    have := Pr_le_one n (fun a => 2 * m + 0 ≤ Ssum (ext a) j ∨ (Ssum (ext a) j : ℝ) ≤ 2 * m - 0)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero, Real.exp_zero,
      mul_one] at this ⊢
    linarith
  set δ := lam / (8 * m) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by rw [hδ, div_le_iff₀ (by positivity)]; linarith
  have hu := Pr_Ssum_upper hj hδ0 hδ1 hlam
  have hl := Pr_Ssum_lower hj hδ0 hδ1 hlam
  have eu : 2 * m * δ ^ 2 - lam * δ / 2 = -(lam ^ 2 / (32 * m)) := by rw [hδ]; field_simp; ring
  have el : 2 * m * δ ^ 2 - lam * δ ≤ -(lam ^ 2 / (32 * m)) := by
    rw [hδ]
    have : 2 * m * (lam / (8 * m)) ^ 2 - lam * (lam / (8 * m)) = -(3 * (lam ^ 2 / (32 * m))) := by field_simp; ring
    rw [this]
    have : 0 ≤ lam ^ 2 / (32 * m) := by positivity
    linarith
  rw [← hm, eu] at hu
  rw [← hm] at hl
  have hl' := hl.trans (Real.exp_le_exp.mpr el)
  refine (Pr_or_le n _ _).trans ?_
  linarith

/-! ## (1.20): uniform deviations and the transfer from the model to a block (`SESSION 569`) -/

/-- One deviation event, for any `j < n`, when `λ ≤ 4n`: `P(|Ssum − 2(j+1)| ≥ λ) ≤ 2exp(−λ²/(32n))`. -/
theorem Pr_Ssum_dev_n {n j : ℕ} (hj : j < n) {lam : ℝ} (hlam : 0 ≤ lam) (hlamn : lam ≤ 4 * n) :
    Pr n (fun a => 2 * ((j : ℝ) + 1) + lam ≤ Ssum (ext a) j ∨ (Ssum (ext a) j : ℝ) ≤ 2 * ((j : ℝ) + 1) - lam) ≤
      2 * Real.exp (-(lam ^ 2 / (32 * n))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
  rcases le_or_gt lam (4 * ((j : ℝ) + 1)) with hsmall | hbig
  · refine (Pr_Ssum_dev hj hlam hsmall).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    refine neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  · -- the lower event is empty; the upper one has `exp((j+1)/2 − λ/4) ≤ exp(−λ/8)`
    have hlow : ∀ a : Fin n → ℕ, ¬((Ssum (ext a) j : ℝ) ≤ 2 * ((j : ℝ) + 1) - lam) := by
      intro a h
      have : (0 : ℝ) ≤ Ssum (ext a) j := Nat.cast_nonneg _
      linarith
    have hu := Pr_Ssum_upper hj (δ := 1 / 2) (by norm_num) le_rfl hlam
    have he : 2 * ((j : ℝ) + 1) * (1 / 2) ^ 2 - lam * (1 / 2) / 2 ≤ -(lam ^ 2 / (32 * n)) := by
      have h1 : lam ^ 2 / (32 * n) ≤ lam / 8 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    calc Pr n (fun a => 2 * ((j : ℝ) + 1) + lam ≤ Ssum (ext a) j ∨ (Ssum (ext a) j : ℝ) ≤ 2 * ((j : ℝ) + 1) - lam)
        ≤ Pr n (fun a => 2 * ((j : ℝ) + 1) + lam ≤ Ssum (ext a) j) :=
          Pr_mono n fun a h => h.resolve_right (hlow a)
      _ ≤ Real.exp (-(lam ^ 2 / (32 * n))) := hu.trans (Real.exp_le_exp.mpr he)
      _ ≤ 2 * Real.exp (-(lam ^ 2 / (32 * n))) := by have := Real.exp_pos (-(lam ^ 2 / (32 * n))); linarith

/-- **(5.12) for the model**: under `Geom(2)^n`, some partial sum deviates by `≥ λ` with probability
`≤ 2n·exp(−λ²/(32n))`, for `0 ≤ λ ≤ 4n`. -/
theorem Pr_dev_uniform {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (hlamn : lam ≤ 4 * n) :
    Pr n (fun a => ∃ j ∈ range n,
      2 * ((j : ℝ) + 1) + lam ≤ Ssum (ext a) j ∨ (Ssum (ext a) j : ℝ) ≤ 2 * ((j : ℝ) + 1) - lam) ≤
      2 * n * Real.exp (-(lam ^ 2 / (32 * n))) := by
  refine (Pr_exists_le n (range n) _).trans ?_
  calc ∑ j ∈ range n, Pr n (fun a => 2 * ((j : ℝ) + 1) + lam ≤ Ssum (ext a) j ∨
        (Ssum (ext a) j : ℝ) ≤ 2 * ((j : ℝ) + 1) - lam)
      ≤ ∑ _j ∈ range n, 2 * Real.exp (-(lam ^ 2 / (32 * n))) :=
        sum_le_sum fun j hj => Pr_Ssum_dev_n (mem_range.mp hj) hlam hlamn
    _ = 2 * n * Real.exp (-(lam ^ 2 / (32 * n))) := by rw [sum_const, card_range, nsmul_eq_mul]; ring

theorem Pr_add_compl (n : ℕ) (Ev : (Fin n → ℕ) → Prop) : Pr n Ev + Pr n (fun b => ¬Ev b) = 1 := by
  classical
  rw [Pr_eq_tsum, Pr_eq_tsum, ← Summable.tsum_add (summable_weight_ite _) (summable_weight_ite _)]
  calc ∑' b, (weight n b * (if Ev b then (1 : ℝ) else 0) + weight n b * (if ¬Ev b then (1 : ℝ) else 0))
      = ∑' b, weight n b := tsum_congr fun b => by by_cases h : Ev b <;> simp [h]
    _ = 1 := (hasSum_weight n).tsum_eq

open Classical in
/-- **Transfer of a valuation event from the model to the integers of a block**: if the complement of `Ev` lies in a finite set, then under the
logarithmic law on `[a, b]`, `P(Ev(vvec n N)) ≤ P_{Geom}(Ev) + 2·2^k/(aW) + 2·3^n(2/3)^k`. -/
theorem plog_event_le {n k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (ha : (2 : ℝ) ^ k ≤ a) (hab : a + 2 ^ k ≤ b)
    (Ev : (Fin n → ℕ) → Prop) (F0 : Finset (Fin n → ℕ)) (hF : ∀ v, ¬Ev v → v ∈ F0) :
    Plog a b (fun N => Ev (vvec n N)) ≤
      Pr n Ev + 2 * ((2 : ℝ) ^ k / (a * ∑ N ∈ oddSet a b, 1 / (N : ℝ))) + 2 * (3 ^ n * (2 / 3 : ℝ) ^ k) := by
  set S := oddSet a b with hS
  set W := ∑ N ∈ S, 1 / (N : ℝ) with hW
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have h2k : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hb0 : 0 ≤ b := by linarith
  have hSodd : ∀ N ∈ S, N % 2 = 1 := fun N hN => ((mem_oddSet hb0).mp hN).1
  have hne : S.Nonempty := oddSet_nonempty ha0.le (by linarith)
  have hW0 : 0 < W := by
    obtain ⟨N0, hN0⟩ := hne
    refine sum_pos (fun N hN => ?_) ⟨N0, hN0⟩
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := hSodd N hN; omega)
    positivity
  set μ : ℕ → ℝ := fun N => 1 / (N : ℝ) / W with hμ
  have hμ0 : ∀ N, 0 ≤ μ N := fun N => by positivity
  have hμ1 : ∑ N ∈ S, μ N = 1 := by rw [hμ, ← sum_div, div_self hW0.ne']
  set F := F0.filter fun v => ¬Ev v with hFdef
  have hmemF : ∀ v, v ∈ F ↔ ¬Ev v := fun v => by
    rw [hFdef, mem_filter]
    constructor
    · intro h; refine h.2
    · intro h; refine ⟨hF v h, h⟩
  -- `Plog(¬Ev) = Σ_F PN`
  have hcompl : Plog a b (fun N => ¬Ev (vvec n N)) = ∑ v ∈ F, PN μ S v := by
    rw [sum_PN_eq hSodd]
    unfold Plog
    rw [← hS, ← hW, sum_div]
    refine sum_congr rfl fun N _ => ?_
    by_cases h : Ev (vvec n N)
    · rw [if_neg (not_not.mpr h), if_neg (fun h' => (hmemF _).mp h' h), zero_div]
    · rw [if_pos h, if_pos ((hmemF _).mpr h)]
  -- `Σ_F weight = Pr(¬Ev)`
  have hwF : ∑ v ∈ F, weight n v = Pr n (fun v => ¬Ev v) := by
    rw [Pr_eq_tsum, tsum_eq_sum (s := F) fun v hv => by rw [if_neg (fun h => hv ((hmemF v).mpr h)), mul_zero]]
    refine sum_congr rfl fun v hv => by rw [if_pos ((hmemF v).mp hv), mul_one]
  have h19 := prop19 μ S hμ0 hμ1 n k F
  have hδ := delta_le hk ha hab hW0
  have hδ' : ∑ c ∈ (range (2 ^ k)).filter (fun c => c % 2 = 1),
      |(∑ N ∈ S, if N % 2 ^ k = c then μ N else 0) - (1 / 2 : ℝ) ^ (k - 1)| ≤ 2 ^ k / (a * W) := hδ
  have hlow : ∑ v ∈ F, weight n v - ∑ v ∈ F, |PN μ S v - weight n v| ≤ ∑ v ∈ F, PN μ S v := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun v _ => by linarith [neg_abs_le (PN μ S v - weight n v)]
  have hP := Plog_add_compl a b (fun N => Ev (vvec n N)) hne
  have hPr := Pr_add_compl n Ev
  linarith

/-! ## (1.20): orbit tracking and (5.12) on a block (`SESSION 570`) -/

/-- The lower half of the affine formula: `3^n N ≤ 2^{|a|} Syr^n N`. -/
theorem syr_iterate_ge {N : ℕ} (hN : N % 2 = 1) (n : ℕ) :
    3 ^ n * N ≤ 2 ^ (vlist (vvec n N)).sum * syr^[n] N := by
  have h := affine_of_matches _ N (matches_vvec n hN)
  rw [vlist_length] at h
  rw [h]; omega

/-- The valuation sum of the first `j` steps is the partial sum `Ssum` of the longer vector. -/
theorem vsum_eq_Ssum {N n j : ℕ} (hj : j + 1 ≤ n) :
    (vlist (vvec (j + 1) N)).sum = Ssum (ext (vvec n N)) j := by
  rw [vlist_sum, Ssum, ← Fin.sum_univ_eq_sum_range (fun i => Mix.ext (vvec n N) i + 1)]
  refine sum_congr rfl fun i _ => ?_
  simp only [Mix.ext, dif_pos (show (i : ℕ) < n by omega), vvec]

/-- **The orbit tracks `3^j 2^{−s_j} N`** (Tao's (5.13) before error estimates): for odd `N`,
`(3^j/2^{s}) N ≤ Syr^j N ≤ (3^j/2^{s}) N + 3^j`, `s` the valuation sum of the first `j` steps. -/
theorem syr_track {N : ℕ} (hN : N % 2 = 1) (j : ℕ) :
    (3 : ℝ) ^ j / 2 ^ (vlist (vvec j N)).sum * N ≤ syr^[j] N ∧
      (syr^[j] N : ℝ) ≤ (3 : ℝ) ^ j / 2 ^ (vlist (vvec j N)).sum * N + 3 ^ j := by
  set s := (vlist (vvec j N)).sum
  have h1 : (3 : ℝ) ^ j * N ≤ 2 ^ s * (syr^[j] N : ℝ) := by exact_mod_cast syr_iterate_ge hN j
  have h2 : (2 : ℝ) ^ s * (syr^[j] N : ℝ) ≤ 3 ^ j * (N + 2 ^ s) := by exact_mod_cast syr_iterate_le hN j
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ h2s]; linarith
  · have e : (3 : ℝ) ^ j / 2 ^ s * N + 3 ^ j = 3 ^ j * (N + 2 ^ s) / 2 ^ s := by field_simp
    rw [e, le_div_iff₀ h2s]; linarith

/-- The deviation event of the partial valuation sums. -/
def DevEv {n : ℕ} (lam : ℝ) (v : Fin n → ℕ) : Prop :=
  ∃ j ∈ range n, 2 * ((j : ℝ) + 1) + lam ≤ Ssum (ext v) j ∨ (Ssum (ext v) j : ℝ) ≤ 2 * ((j : ℝ) + 1) - lam

/-- Off the deviation event, each entry of `v` is below `⌈2n + λ⌉ + 1`. -/
theorem mem_box_of_not_dev {n : ℕ} {lam : ℝ} {v : Fin n → ℕ} (hv : ¬DevEv lam v) :
    v ∈ Fintype.piFinset fun _ => range (⌈2 * (n : ℝ) + lam⌉₊ + 1) := by
  rw [Fintype.mem_piFinset]
  intro i
  rw [mem_range]
  have hn : 0 < n := by have := i.2; omega
  have hnot : ¬(2 * (((n - 1 : ℕ) : ℝ) + 1) + lam ≤ Ssum (ext v) (n - 1)) := fun h =>
    hv ⟨n - 1, mem_range.mpr (by omega), Or.inl h⟩
  push Not at hnot
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by rw [Nat.cast_sub (by omega)]; simp
  rw [hcast] at hnot
  have hle : v i + 1 ≤ Ssum (ext v) (n - 1) := by
    unfold Ssum
    have := single_le_sum (f := fun i' => ext v i' + 1) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (show (i : ℕ) < n - 1 + 1 by omega))
    simpa [Mix.ext, i.2] using this
  have h1 : ((v i : ℕ) : ℝ) < 2 * n + lam := by
    have : ((v i + 1 : ℕ) : ℝ) ≤ Ssum (ext v) (n - 1) := by exact_mod_cast hle
    push_cast at this; linarith
  have h2 : (2 * (n : ℝ) + lam) ≤ ⌈2 * (n : ℝ) + lam⌉₊ := Nat.le_ceil _
  have : ((v i : ℕ) : ℝ) < ⌈2 * (n : ℝ) + lam⌉₊ := lt_of_lt_of_le h1 h2
  have : v i < ⌈2 * (n : ℝ) + lam⌉₊ := by exact_mod_cast this
  omega

/-- **Tao's (5.12)** on a logarithmic block: some partial valuation sum of `N` deviates by `≥ λ` with probability at most
`2n e^{−λ²/(32n)} + 2·2^k/(aW) + 2·3^n(2/3)^k`, for `0 ≤ λ ≤ 4n`. -/
theorem plog_dev_le {n k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (ha : (2 : ℝ) ^ k ≤ a) (hab : a + 2 ^ k ≤ b) {lam : ℝ}
    (hlam : 0 ≤ lam) (hlamn : lam ≤ 4 * n) :
    Plog a b (fun N => DevEv lam (vvec n N)) ≤ 2 * n * Real.exp (-(lam ^ 2 / (32 * n))) +
      2 * ((2 : ℝ) ^ k / (a * ∑ N ∈ oddSet a b, 1 / (N : ℝ))) + 2 * (3 ^ n * (2 / 3 : ℝ) ^ k) := by
  classical
  have hF : ∀ v : Fin n → ℕ, ¬DevEv lam v → v ∈ Fintype.piFinset fun _ => range (⌈2 * (n : ℝ) + lam⌉₊ + 1) :=
    fun v hv => mem_box_of_not_dev hv
  refine (plog_event_le hk ha hab (DevEv lam) _ hF).trans ?_
  have := Pr_dev_uniform (n := n) hlam hlamn
  unfold DevEv
  linarith

/-! ## (1.20): the affine event identity behind (5.18) (`SESSION 571`) -/

/-- **Lemma 2.1 in affine form**: for odd `M`, the equation `3^n N + F(a) = 2^{|a|} M` forces `N` to match `a` and
`Syr^n N = M`. -/
theorem matches_of_affine {n : ℕ} (a : Fin n → ℕ) {N M : ℕ} (hM : M % 2 = 1)
    (h : 3 ^ n * N + F (vlist a) = 2 ^ (vlist a).sum * M) : Matches (vlist a) N ∧ syr^[n] N = M := by
  have hm : Matches (vlist a) N := by
    rw [matches_iff _ (vlist_pos a), vlist_length, h]
    obtain ⟨q, rfl⟩ : ∃ q, M = 2 * q + 1 := ⟨M / 2, by omega⟩
    rw [show 2 ^ (vlist a).sum * (2 * q + 1) = 2 ^ ((vlist a).sum + 1) * q + 2 ^ (vlist a).sum by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
  refine ⟨hm, ?_⟩
  have e := affine_of_matches _ N hm
  rw [vlist_length, h] at e
  exact_mod_cast Nat.eq_of_mul_eq_mul_left (by positivity) e

/-- **The event `vvec = a ∧ Syr^n = M`, pointwise**: for odd `N` and `M`, it holds iff `3^n N + F(a) = 2^{|a|} M`; the reverse direction is
`First.matches_of_affine`. -/
theorem vvec_syr_iff {n : ℕ} (a : Fin n → ℕ) {N M : ℕ} (hN : N % 2 = 1) (hM : M % 2 = 1) :
    (vvec n N = a ∧ syr^[n] N = M) ↔ 3 ^ n * N + F (vlist a) = 2 ^ (vlist a).sum * M := by
  constructor
  · rintro ⟨rfl, rfl⟩
    have e := affine_of_matches _ N (matches_vvec n hN)
    rw [vlist_length] at e
    rw [← e, mul_comm]
  · intro h
    obtain ⟨hm, hs⟩ := matches_of_affine a hM h
    refine ⟨(vvec_eq_of_matches hm).symm, hs⟩

/-- Uniqueness: for given `a` and `M`, at most one `N` has `vvec n N = a` and `Syr^n N = M`. -/
theorem vvec_syr_unique {n : ℕ} (a : Fin n → ℕ) {N N' M : ℕ} (hN : N % 2 = 1) (hN' : N' % 2 = 1) (hM : M % 2 = 1)
    (h : vvec n N = a ∧ syr^[n] N = M) (h' : vvec n N' = a ∧ syr^[n] N' = M) : N = N' := by
  have e := (vvec_syr_iff a hN hM).mp h
  have e' := (vvec_syr_iff a hN' hM).mp h'
  have : 3 ^ n * N = 3 ^ n * N' := by omega
  exact_mod_cast Nat.eq_of_mul_eq_mul_left (by positivity) this

/-! ## (1.20): first passage, Tao's `E'` and the event identity of Prop 5.2 (`SESSION 572`) -/

/-- First passage of the Syracuse orbit of `N` below `x` happens at step `n`. -/
def FirstAt (x : ℝ) (N n : ℕ) : Prop := (syr^[n] N : ℝ) ≤ x ∧ ∀ i < n, x < (syr^[i] N : ℝ)

theorem pass_of_firstAt {x : ℝ} {N n : ℕ} (h : FirstAt x N n) : Reach x N ∧ Pass x N = syr^[n] N := by
  classical
  have hr : Reach x N := ⟨n, h.1⟩
  refine ⟨hr, ?_⟩
  unfold Pass
  rw [dif_pos hr]
  have : Nat.find hr = n := (Nat.find_eq_iff hr).mpr ⟨h.1, fun m hm => not_le.mpr (h.2 m hm)⟩
  rw [this]

theorem firstAt_find {x : ℝ} {N : ℕ} (h : Reach x N) : FirstAt x N (Nat.find h) :=
  ⟨Nat.find_spec h, fun _ hi => not_le.mp (Nat.find_min h hi)⟩

theorem firstAt_unique {x : ℝ} {N n n' : ℕ} (h : FirstAt x N n) (h' : FirstAt x N n') : n = n' := by
  rcases lt_trichotomy n n' with hl | he | hg
  · refine absurd h.1 (not_le.mpr (h'.2 n hl))
  · refine he
  · refine absurd h'.1 (not_le.mpr (h.2 n' hg))

/-- Tao's set `E'` with window factor `Λ`: odd `M` whose first passage below `x` is at step `m₀`, lands in `E`, and
`M` lies within a factor `Λ` of `(4/3)^{m₀} x`. -/
def InE' (x : ℝ) (m0 : ℕ) (Λ : ℝ) (E : Set ℕ) (M : ℕ) : Prop :=
  M % 2 = 1 ∧ FirstAt x M m0 ∧ syr^[m0] M ∈ E ∧ (4 / 3 : ℝ) ^ m0 * x ≤ Λ * M ∧ (M : ℝ) ≤ Λ * ((4 / 3 : ℝ) ^ m0 * x)

/-- **Tao's event identity in Prop 5.2**, deterministic form: if the orbit of odd `N` stays within a factor `Γ` of
`(3/4)^i N` up to step `n ≥ m₀ ≥ 1`, and `(4/3)Γ² ≤ Λ < (4/3)^{m₀}Γ^{−2}`, then first passage at step `n` into `E` holds iff
`Syr^{n−m₀} N ∈ E'` (both directions in `First.window_iff`). -/
theorem window_iff {x Γ Λ : ℝ} {N n m0 : ℕ} {E : Set ℕ} (hN : N % 2 = 1) (hx : 0 < x) (hΓ : 0 < Γ)
    (hm0 : 1 ≤ m0) (hmn : m0 ≤ n)
    (htr : ∀ i ≤ n, (3 / 4 : ℝ) ^ i * N ≤ Γ * syr^[i] N ∧ (syr^[i] N : ℝ) ≤ Γ * ((3 / 4 : ℝ) ^ i * N))
    (hΛ : 4 / 3 * Γ ^ 2 ≤ Λ) (hm : Λ * Γ ^ 2 < (4 / 3 : ℝ) ^ m0) :
    (FirstAt x N n ∧ syr^[n] N ∈ E) ↔ InE' x m0 Λ E (syr^[n - m0] N) := by
  obtain ⟨k, hk⟩ : ∃ k, k = n - m0 := ⟨_, rfl⟩
  rw [← hk]
  have hkn : k + m0 = n := by omega
  have hit : ∀ i, syr^[i] (syr^[k] N) = syr^[i + k] N := fun i => (Function.iterate_add_apply syr i k N).symm
  set u : ℝ := (4 / 3 : ℝ) ^ m0 with hu
  have hu0 : 0 < u := by positivity
  have hpow : ∀ j, (3 / 4 : ℝ) ^ (j + m0) * u = (3 / 4 : ℝ) ^ j := fun j => by
    rw [hu, pow_add, mul_assoc, ← mul_pow]; norm_num
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hΓ2 : Γ ^ 2 ≤ Λ := by nlinarith
  constructor
  · rintro ⟨⟨hle, hgt⟩, hE⟩
    refine ⟨syr_iterate_odd hN k, ⟨by rw [hit, show m0 + k = n by omega]; refine hle,
      fun i hi => by rw [hit]; refine hgt _ (by omega)⟩, by rw [hit, show m0 + k = n by omega]; refine hE, ?_, ?_⟩
    · -- lower window: `u x ≤ Λ M`
      obtain ⟨n1, hn1⟩ : ∃ n1, n = n1 + 1 := ⟨n - 1, by omega⟩
      have hx1 : x < syr^[n1] N := hgt n1 (by omega)
      have h1 := (htr n1 (by omega)).2
      have h2 := (htr k (by omega)).1
      have e1 : (3 / 4 : ℝ) ^ k = (3 / 4 : ℝ) ^ n1 * (3 / 4) * u := by
        rw [← pow_succ, ← hn1, ← hkn, hpow]
      have : u * x ≤ 4 / 3 * Γ ^ 2 * syr^[k] N := by
        have hs : (0 : ℝ) ≤ syr^[k] N := Nat.cast_nonneg _
        calc u * x ≤ u * (Γ * ((3 / 4 : ℝ) ^ n1 * N)) := by nlinarith
          _ = 4 / 3 * Γ * ((3 / 4 : ℝ) ^ k * N) := by rw [e1]; ring
          _ ≤ 4 / 3 * Γ * (Γ * syr^[k] N) := by gcongr
          _ = 4 / 3 * Γ ^ 2 * syr^[k] N := by ring
      have hs : (0 : ℝ) ≤ syr^[k] N := Nat.cast_nonneg _
      nlinarith
    · -- upper window: `M ≤ Λ u x`
      have h1 := (htr n le_rfl).1
      have h2 := (htr k (by omega)).2
      have e1 : (3 / 4 : ℝ) ^ k = (3 / 4 : ℝ) ^ n * u := by rw [← hkn, hpow]
      have hb : (3 / 4 : ℝ) ^ n * N ≤ Γ * x := le_trans h1 (mul_le_mul_of_nonneg_left hle hΓ.le)
      calc (syr^[k] N : ℝ) ≤ Γ * ((3 / 4 : ℝ) ^ n * N * u) := by rw [e1] at h2; linarith
        _ ≤ Γ * (Γ * x * u) := by gcongr
        _ = Γ ^ 2 * (u * x) := by ring
        _ ≤ Λ * (u * x) := by gcongr
  · rintro ⟨-, ⟨hleM, hgtM⟩, hEM, hlo, -⟩
    rw [hit, show m0 + k = n by omega] at hleM hEM
    refine ⟨⟨hleM, fun i hi => ?_⟩, hEM⟩
    rcases lt_or_ge i k with hik | hik
    · have h1 := (htr i (by omega)).1
      have h2 := (htr k (by omega)).2
      have hpk : (3 / 4 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hik.le
      have hM : (syr^[k] N : ℝ) ≤ Γ ^ 2 * syr^[i] N := by
        calc (syr^[k] N : ℝ) ≤ Γ * ((3 / 4 : ℝ) ^ k * N) := h2
          _ ≤ Γ * ((3 / 4 : ℝ) ^ i * N) := by gcongr
          _ ≤ Γ * (Γ * syr^[i] N) := by gcongr
          _ = Γ ^ 2 * syr^[i] N := by ring
      by_contra hc
      push Not at hc
      have hs : (0 : ℝ) ≤ syr^[i] N := Nat.cast_nonneg _
      have hΛ0 : 0 ≤ Λ := le_trans (by positivity) hΛ
      have : u * x ≤ Λ * Γ ^ 2 * x :=
        calc u * x ≤ Λ * syr^[k] N := hlo
          _ ≤ Λ * (Γ ^ 2 * syr^[i] N) := by gcongr
          _ ≤ Λ * (Γ ^ 2 * x) := by gcongr
          _ = Λ * Γ ^ 2 * x := by ring
      nlinarith
    · have := hgtM (i - k) (by omega)
      rwa [hit, show i - k + k = i by omega] at this

/-- **Tao's (5.14)**: off the deviation event, the orbit of odd `N ≥ 4^{n₀}` stays within a factor `2^{λ+1}` of
`(3/4)^i N` for `i ≤ n₀`. -/
theorem track_of_not_dev {N n0 : ℕ} (hN : N % 2 = 1) {lam : ℝ} (hlam : 0 ≤ lam) (hdev : ¬DevEv lam (vvec n0 N))
    (hN4 : (4 : ℝ) ^ n0 ≤ N) :
    ∀ i ≤ n0, (3 / 4 : ℝ) ^ i * N ≤ (2 : ℝ) ^ (lam + 1) * syr^[i] N ∧
      (syr^[i] N : ℝ) ≤ (2 : ℝ) ^ (lam + 1) * ((3 / 4 : ℝ) ^ i * N) := by
  have hA1 : (1 : ℝ) ≤ (2 : ℝ) ^ lam := Real.one_le_rpow (by norm_num) hlam
  have hA2 : (2 : ℝ) ^ (lam + 1) = 2 * (2 : ℝ) ^ lam := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · simp only [pow_zero, one_mul, Function.iterate_zero, id_eq]
    constructor <;> nlinarith
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  unfold DevEv at hdev
  push Not at hdev
  obtain ⟨hup, hdn⟩ := hdev j (mem_range.mpr (by omega))
  rw [← vsum_eq_Ssum (N := N) hi] at hup hdn
  set s := (vlist (vvec (j + 1) N)).sum with hs
  obtain ⟨t1, t2⟩ := syr_track hN (j + 1)
  rw [← hs] at t1 t2
  set A := (2 : ℝ) ^ lam with hA
  set B := (2 : ℝ) ^ s with hB
  set F := (4 : ℝ) ^ (j + 1) with hF
  have hB0 : 0 < B := by positivity
  have hF0 : 0 < F := by positivity
  have hrp : ∀ r : ℕ, (2 : ℝ) ^ r = (2 : ℝ) ^ (r : ℝ) := fun r => (Real.rpow_natCast 2 r).symm
  have hF2 : F = (2 : ℝ) ^ ((2 * (j + 1) : ℕ) : ℝ) := by
    rw [← hrp, hF, pow_mul]; norm_num
  have hBAF : B ≤ A * F := by
    rw [hB, hF2, hA, hrp, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast at hup ⊢; linarith
  have hFAB : F ≤ A * B := by
    rw [hB, hF2, hA, hrp, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast at hdn ⊢; linarith
  have h34 : (3 / 4 : ℝ) ^ (j + 1) = 3 ^ (j + 1) / F := by rw [hF, div_pow]
  have h3 : (0 : ℝ) < 3 ^ (j + 1) := by positivity
  have hFN : F ≤ N := le_trans (pow_le_pow_right₀ (by norm_num) hi) hN4
  constructor
  · have : 3 ^ (j + 1) / F * N ≤ A * (3 ^ (j + 1) / B * N) := by
      rw [← mul_assoc, ← mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hN0
      rw [div_le_div_iff₀ hF0 hB0]; nlinarith
    rw [h34, hA2]
    have hs0 : (0 : ℝ) ≤ syr^[j + 1] N := Nat.cast_nonneg _
    nlinarith
  · have e1 : 3 ^ (j + 1) / B * N ≤ A * (3 ^ (j + 1) / F * N) := by
      rw [← mul_assoc, ← mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hN0
      rw [div_le_div_iff₀ hB0 hF0]; nlinarith
    have e2 : (3 : ℝ) ^ (j + 1) ≤ A * (3 ^ (j + 1) / F * N) := by
      have : (3 : ℝ) ^ (j + 1) ≤ 3 ^ (j + 1) / F * N := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hF0]; nlinarith
      nlinarith [show (0 : ℝ) ≤ 3 ^ (j + 1) / F * N by positivity]
    rw [h34, hA2]
    linarith

/-! ## (1.20): first passage summed over passage steps (`SESSION 573`) -/

theorem Plog_congr (a b : ℝ) {P Q : ℕ → Prop} (h : ∀ N ∈ oddSet a b, P N ↔ Q N) : Plog a b P = Plog a b Q := by
  classical
  unfold Plog
  congr 1
  refine sum_congr rfl fun N hN => ?_
  by_cases hP : P N
  · rw [if_pos hP, if_pos ((h N hN).mp hP)]
  · rw [if_neg hP, if_neg (fun hq => hP ((h N hN).mpr hq))]

/-- **A disjoint union splits `Plog`**: if on the block `P` is the union over `n ∈ s` of pairwise exclusive `Q n`, then
`Plog P = Σ_n Plog (Q n)`. -/
theorem Plog_eq_sum {ι : Type*} (a b : ℝ) (s : Finset ι) {P : ℕ → Prop} {Q : ι → ℕ → Prop}
    (h : ∀ N ∈ oddSet a b, P N ↔ ∃ n ∈ s, Q n N)
    (hu : ∀ N ∈ oddSet a b, ∀ n ∈ s, ∀ n' ∈ s, Q n N → Q n' N → n = n') :
    Plog a b P = ∑ n ∈ s, Plog a b (Q n) := by
  classical
  unfold Plog
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun N hN => ?_
  by_cases hP : P N
  · obtain ⟨n, hn, hq⟩ := (h N hN).mp hP
    rw [if_pos hP, sum_eq_single_of_mem n hn fun n' hn' hne => if_neg fun hq' => hne (hu N hN n' hn' n hn hq' hq),
      if_pos hq]
  · rw [if_neg hP, sum_eq_zero fun n hn => if_neg fun hq => hP ((h N hN).mpr ⟨n, hn, hq⟩)]

/-- A deviation in a prefix is a deviation of the longer vector. -/
theorem dev_prefix {lam : ℝ} {N k n : ℕ} (hkn : k ≤ n) (h : DevEv lam (vvec k N)) : DevEv lam (vvec n N) := by
  obtain ⟨j, hj, hd⟩ := h
  have hj' := mem_range.mp hj
  refine ⟨j, mem_range.mpr (by omega), ?_⟩
  rwa [← vsum_eq_Ssum (N := N) (show j + 1 ≤ k by omega), vsum_eq_Ssum (N := N) (show j + 1 ≤ n by omega)] at hd

/-- **First passage into `E` as a sum over passage steps** (deterministic): under tracking within `Γ` up to `n₀`, with the
orbit start `N` above `Γ(4/3)^{m₀}x` and below `(4/3)^{n₀}x/Γ`, `Pass_x N ∈ E` holds iff `Syr^{n−m₀} N ∈ E'` for some
`n ∈ [m₀, n₀]`, and that `n` is unique (both directions in `First.pass_iff_window`). -/
theorem pass_iff_window {x Γ Λ : ℝ} {N m0 n0 : ℕ} {E : Set ℕ} (hN : N % 2 = 1) (hx : 0 < x) (hΓ : 0 < Γ)
    (hm0 : 1 ≤ m0)
    (htr : ∀ i ≤ n0, (3 / 4 : ℝ) ^ i * N ≤ Γ * syr^[i] N ∧ (syr^[i] N : ℝ) ≤ Γ * ((3 / 4 : ℝ) ^ i * N))
    (hΛ : 4 / 3 * Γ ^ 2 ≤ Λ) (hm : Λ * Γ ^ 2 < (4 / 3 : ℝ) ^ m0)
    (hlow : Γ * ((4 / 3 : ℝ) ^ m0 * x) < N) (hhigh : Γ * N ≤ (4 / 3 : ℝ) ^ n0 * x) :
    (Pass x N ∈ E ↔ ∃ n ∈ Icc m0 n0, InE' x m0 Λ E (syr^[n - m0] N)) ∧
      ∀ n ∈ Icc m0 n0, ∀ n' ∈ Icc m0 n0, InE' x m0 Λ E (syr^[n - m0] N) → InE' x m0 Λ E (syr^[n' - m0] N) →
        n = n' := by
  classical
  have hwin : ∀ n ∈ Icc m0 n0, ((FirstAt x N n ∧ syr^[n] N ∈ E) ↔ InE' x m0 Λ E (syr^[n - m0] N)) :=
    fun n hn => window_iff hN hx hΓ hm0 (mem_Icc.mp hn).1 (fun i hi => htr i (hi.trans (mem_Icc.mp hn).2)) hΛ hm
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hsn0 : (syr^[n0] N : ℝ) ≤ x := by
    have h1 := (htr n0 le_rfl).2
    have e : (4 / 3 : ℝ) ^ n0 * (3 / 4 : ℝ) ^ n0 = 1 := by rw [← mul_pow]; norm_num
    have h2 : Γ * ((3 / 4 : ℝ) ^ n0 * N) ≤ x := by
      calc Γ * ((3 / 4 : ℝ) ^ n0 * N) = (3 / 4 : ℝ) ^ n0 * (Γ * N) := by ring
        _ ≤ (3 / 4 : ℝ) ^ n0 * ((4 / 3 : ℝ) ^ n0 * x) := by gcongr
        _ = x := by rw [← mul_assoc, mul_comm ((3 / 4 : ℝ) ^ n0), e, one_mul]
    linarith
  have hreach : Reach x N := ⟨n0, hsn0⟩
  set T := Nat.find hreach with hT
  have hfa : FirstAt x N T := firstAt_find hreach
  have hTn0 : T ≤ n0 := Nat.find_min' hreach hsn0
  have hTm0 : m0 ≤ T := by
    by_contra hc
    push Not at hc
    have h1 := (htr T hTn0).1
    have hp : (3 / 4 : ℝ) ^ m0 ≤ (3 / 4 : ℝ) ^ T := pow_le_pow_of_le_one (by norm_num) (by norm_num) hc.le
    have e : (4 / 3 : ℝ) ^ m0 * (3 / 4 : ℝ) ^ m0 = 1 := by rw [← mul_pow]; norm_num
    have hs : (syr^[T] N : ℝ) ≤ x := hfa.1
    have : (3 / 4 : ℝ) ^ m0 * N ≤ Γ * x := by
      calc (3 / 4 : ℝ) ^ m0 * N ≤ (3 / 4 : ℝ) ^ T * N := by gcongr
        _ ≤ Γ * syr^[T] N := h1
        _ ≤ Γ * x := by gcongr
    have : (N : ℝ) ≤ Γ * ((4 / 3 : ℝ) ^ m0 * x) := by
      calc (N : ℝ) = (4 / 3 : ℝ) ^ m0 * ((3 / 4 : ℝ) ^ m0 * N) := by rw [← mul_assoc, e, one_mul]
        _ ≤ (4 / 3 : ℝ) ^ m0 * (Γ * x) := by gcongr
        _ = Γ * ((4 / 3 : ℝ) ^ m0 * x) := by ring
    linarith
  have hTI : T ∈ Icc m0 n0 := mem_Icc.mpr ⟨hTm0, hTn0⟩
  have hpass : Pass x N = syr^[T] N := (pass_of_firstAt hfa).2
  refine ⟨⟨fun hE => ⟨T, hTI, (hwin T hTI).mp ⟨hfa, hpass ▸ hE⟩⟩, fun ⟨n, hn, hin⟩ => ?_⟩, fun n hn n' hn' h h' => ?_⟩
  · obtain ⟨hf, hE⟩ := (hwin n hn).mpr hin
    rw [(pass_of_firstAt hf).2]; refine hE
  · refine firstAt_unique ((hwin n hn).mpr h).1 ((hwin n' hn').mpr h').1

/-- **Prop 5.2 before the sum over `a`**: on a block `[a, b]` with `4^{n₀} ≤ a`, `2^{λ+1}(4/3)^{m₀}x < a` and
`2^{λ+1} b ≤ (4/3)^{n₀}x`, the probability of `Pass_x ∈ E` lies between `Σ_{m₀ ≤ n ≤ n₀} P(Syr^{n−m₀} ∈ E' ∧ ¬Dev)` and that
sum plus `P(Dev)`. -/
theorem plog_pass_window {x lam Λ a b : ℝ} {m0 n0 : ℕ} {E : Set ℕ} (hx : 0 < x) (hlam : 0 ≤ lam) (hm0 : 1 ≤ m0)
    (hΛ : 4 / 3 * ((2 : ℝ) ^ (lam + 1)) ^ 2 ≤ Λ) (hm : Λ * ((2 : ℝ) ^ (lam + 1)) ^ 2 < (4 / 3 : ℝ) ^ m0)
    (ha4 : (4 : ℝ) ^ n0 ≤ a) (ha : (2 : ℝ) ^ (lam + 1) * ((4 / 3 : ℝ) ^ m0 * x) < a)
    (hb : (2 : ℝ) ^ (lam + 1) * b ≤ (4 / 3 : ℝ) ^ n0 * x) (hab : a ≤ b) :
    ∑ n ∈ Icc m0 n0, Plog a b (fun N => InE' x m0 Λ E (syr^[n - m0] N) ∧ ¬DevEv lam (vvec n0 N)) ≤
        Plog a b (fun N => Pass x N ∈ E) ∧
      Plog a b (fun N => Pass x N ∈ E) ≤
        ∑ n ∈ Icc m0 n0, Plog a b (fun N => InE' x m0 Λ E (syr^[n - m0] N) ∧ ¬DevEv lam (vvec n0 N)) +
          Plog a b (fun N => DevEv lam (vvec n0 N)) := by
  set Γ := (2 : ℝ) ^ (lam + 1) with hΓdef
  have hΓ : 0 < Γ := by positivity
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha4
  have hb0 : 0 ≤ b := ha0.le.trans hab
  have hsplit : Plog a b (fun N => Pass x N ∈ E ∧ ¬DevEv lam (vvec n0 N)) =
      ∑ n ∈ Icc m0 n0, Plog a b (fun N => InE' x m0 Λ E (syr^[n - m0] N) ∧ ¬DevEv lam (vvec n0 N)) := by
    refine Plog_eq_sum a b _ (fun N hN => ?_) (fun N hN n hn n' hn' h h' => ?_)
    · obtain ⟨hodd, haN, hNb⟩ := (mem_oddSet hb0).mp hN
      by_cases hd : DevEv lam (vvec n0 N)
      · simp only [hd, not_true_eq_false, and_false, false_iff]
        rintro ⟨n, -, -, h⟩
      · have htr := track_of_not_dev hodd hlam hd (ha4.trans haN)
        have hw := (pass_iff_window (E := E) hodd hx hΓ hm0 htr hΛ hm (lt_of_lt_of_le ha haN)
          (le_trans (mul_le_mul_of_nonneg_left hNb hΓ.le) hb)).1
        simp only [hd, not_false_eq_true, and_true]
        refine hw
    · obtain ⟨hodd, haN, hNb⟩ := (mem_oddSet hb0).mp hN
      have htr := track_of_not_dev hodd hlam h.2 (ha4.trans haN)
      refine (pass_iff_window (E := E) hodd hx hΓ hm0 htr hΛ hm (lt_of_lt_of_le ha haN)
        (le_trans (mul_le_mul_of_nonneg_left hNb hΓ.le) hb)).2 n hn n' hn' h.1 h'.1
  rw [← hsplit]
  constructor
  · refine Plog_mono a b fun N h => h.1
  · have h1 := Plog_and_ge a b (fun N => Pass x N ∈ E) (fun N => ¬DevEv lam (vvec n0 N))
    have h2 : Plog a b (fun N => ¬¬DevEv lam (vvec n0 N)) ≤ Plog a b (fun N => DevEv lam (vvec n0 N)) :=
      Plog_mono a b fun N h => not_not.mp h
    linarith

/-! ## (1.20): point masses and the split over `(a, M)` (`SESSION 574`) -/

/-- **The mass of one affine preimage**: for odd `M`, `P(vvec k N = v ∧ Syr^k N = M)` is `3^k/(2^{|v|}M − F(v))` over the
normaliser when the block holds an `N` with `3^k N + F(v) = 2^{|v|} M`, and `0` otherwise. -/
theorem plog_point {a b : ℝ} (hb : 0 ≤ b) {k : ℕ} (v : Fin k → ℕ) {M : ℕ} (hM : M % 2 = 1) :
    Plog a b (fun N => vvec k N = v ∧ syr^[k] N = M) =
      (if ∃ N ∈ oddSet a b, 3 ^ k * N + F (vlist v) = 2 ^ (vlist v).sum * M then
        (3 : ℝ) ^ k / ((2 : ℝ) ^ (vlist v).sum * M - F (vlist v)) else 0) / ∑ N ∈ oddSet a b, 1 / (N : ℝ) := by
  classical
  unfold Plog
  congr 1
  beta_reduce
  have hev : ∀ N ∈ oddSet a b, (vvec k N = v ∧ syr^[k] N = M) ↔ 3 ^ k * N + F (vlist v) = 2 ^ (vlist v).sum * M :=
    fun N hN => vvec_syr_iff v ((mem_oddSet hb).mp hN).1 hM
  by_cases h : ∃ N ∈ oddSet a b, 3 ^ k * N + F (vlist v) = 2 ^ (vlist v).sum * M
  · obtain ⟨N0, hN0, he⟩ := h
    rw [if_pos ⟨N0, hN0, he⟩, sum_eq_single_of_mem N0 hN0]
    swap
    · intro N hN hne
      rw [if_neg]
      intro hq
      have e1 := (hev N hN).mp hq
      have : 3 ^ k * N = 3 ^ k * N0 := by omega
      exact_mod_cast hne (Nat.eq_of_mul_eq_mul_left (by positivity) this)
    rw [if_pos ((hev N0 hN0).mpr he)]
    have hN0pos : (0 : ℝ) < N0 := by
      have := ((mem_oddSet hb).mp hN0).1
      exact_mod_cast (show 0 < N0 by omega)
    have heR : (3 : ℝ) ^ k * N0 = (2 : ℝ) ^ (vlist v).sum * M - F (vlist v) := by
      have : ((3 ^ k * N0 + F (vlist v) : ℕ) : ℝ) = ((2 ^ (vlist v).sum * M : ℕ) : ℝ) := by rw [he]
      push_cast at this; linarith
    rw [← heR]
    field_simp
  · push Not at h
    rw [if_neg (by push Not; refine h)]
    refine sum_eq_zero fun N hN => if_neg fun hq => h N hN ((hev N hN).mp hq)

open Classical in
/-- **Splitting the window event over `(a, M)`**: `P(Syr^k N ∈ E' ∧ ¬Dev_k)` is the sum of the point masses
`P(vvec k N = v ∧ Syr^k N = M)` over pairs with `v` off `Dev` and `M ∈ E'`. -/
theorem plog_split_aM {a b x Λ lam : ℝ} {k m0 : ℕ} {E : Set ℕ} :
    Plog a b (fun N => InE' x m0 Λ E (syr^[k] N) ∧ ¬DevEv lam (vvec k N)) =
      ∑ p ∈ ((Fintype.piFinset fun _ : Fin k => range (⌈2 * (k : ℝ) + lam⌉₊ + 1)) ×ˢ
          range (⌊Λ * ((4 / 3 : ℝ) ^ m0 * x)⌋₊ + 1)).filter (fun p => ¬DevEv lam p.1 ∧ InE' x m0 Λ E p.2),
        Plog a b (fun N => vvec k N = p.1 ∧ syr^[k] N = p.2) := by
  classical
  refine Plog_eq_sum a b _ (fun N _ => ⟨fun ⟨hin, hd⟩ => ⟨(vvec k N, syr^[k] N), ?_, rfl, rfl⟩, ?_⟩)
    (fun N _ p _ p' _ h h' => Prod.ext (h.1.symm.trans h'.1) (h.2.symm.trans h'.2))
  · rw [mem_filter, mem_product]
    refine ⟨⟨mem_box_of_not_dev hd, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hin.2.2.2.2))⟩, hd, hin⟩
  · rintro ⟨p, hp, h1, h2⟩
    rw [mem_filter] at hp
    rw [h1, h2]
    refine ⟨hp.2.2, hp.2.1⟩

/-! ## (1.20): Tao's (5.18), the congruence for an affine preimage (`SESSION 575`) -/

/-- **Tao's (5.18)**: an affine preimage exists iff `M ≡ 2^{−|v|}F(v) (mod 3^k)` (that is, `M` reduces to `syracValue k v`) and
`F(v) ≤ 2^{|v|}M`; both directions are proved in `First.preimage_iff`. -/
theorem preimage_iff {k : ℕ} (v : Fin k → ℕ) (M : ℕ) :
    (∃ N : ℕ, 3 ^ k * N + F (vlist v) = 2 ^ (vlist v).sum * M) ↔
      (M : ZMod (3 ^ k)) = syracValue k v ∧ F (vlist v) ≤ 2 ^ (vlist v).sum * M := by
  have hu := isUnit_two_pow_zmod_three_pow (vlist v).sum k
  have h3 : (3 : ZMod (3 ^ k)) ^ k = 0 := by
    have := ZMod.natCast_self (3 ^ k)
    push_cast at this; refine this
  have hsv : syracValue k v = (F (vlist v) : ZMod (3 ^ k)) * ((2 : ZMod _) ^ (vlist v).sum)⁻¹ := rfl
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨?_, by omega⟩
    have e := congrArg (fun x : ℕ => (x : ZMod (3 ^ k))) hN
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at e
    rw [h3, zero_mul, zero_add] at e
    rw [hsv, e, mul_comm, ← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
  · rintro ⟨hc, hle⟩
    have e : ((2 ^ (vlist v).sum * M - F (vlist v) : ℕ) : ZMod (3 ^ k)) = 0 := by
      rw [Nat.cast_sub hle, Nat.cast_mul, hc, hsv]
      push_cast
      rw [← mul_assoc, mul_comm ((2 : ZMod (3 ^ k)) ^ (vlist v).sum), mul_assoc, ZMod.mul_inv_of_unit _ hu, mul_one,
        sub_self]
    rw [ZMod.natCast_eq_zero_iff] at e
    obtain ⟨N, hN⟩ := e
    refine ⟨N, by omega⟩

/-- **The point mass, upper form**: for odd `M` with `F(v) < 2^{|v|}M`, the mass of `{vvec k N = v ∧ Syr^k N = M}` is at
most `[M ≡ syracValue k v] · 3^k/(2^{|v|}M − F(v))` over the normaliser. -/
theorem plog_point_le {a b : ℝ} (hb : 0 ≤ b) {k : ℕ} (v : Fin k → ℕ) {M : ℕ} (hM : M % 2 = 1)
    (hF : F (vlist v) < 2 ^ (vlist v).sum * M) :
    Plog a b (fun N => vvec k N = v ∧ syr^[k] N = M) ≤
      (if (M : ZMod (3 ^ k)) = syracValue k v then (3 : ℝ) ^ k / ((2 : ℝ) ^ (vlist v).sum * M - F (vlist v)) else 0) /
        ∑ N ∈ oddSet a b, 1 / (N : ℝ) := by
  rw [plog_point hb v hM]
  refine div_le_div_of_nonneg_right ?_ (sum_nonneg fun N _ => by positivity)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (vlist v).sum * M - F (vlist v) := by
    have : ((F (vlist v) : ℕ) : ℝ) < ((2 ^ (vlist v).sum * M : ℕ) : ℝ) := by exact_mod_cast hF
    push_cast at this; linarith
  split_ifs with h1 h2 h2
  · refine le_rfl
  · obtain ⟨N, -, hN⟩ := h1
    refine absurd ((preimage_iff v M).mp ⟨N, hN⟩).1 h2
  · positivity
  · refine le_rfl

/-- **The point mass, refine form inside the window**: if `M ≡ syracValue k v`, `F(v) < 2^{|v|}M` and
`3^k a ≤ 2^{|v|}M − F(v) ≤ 3^k b`, the mass is `3^k/(2^{|v|}M − F(v))` over the normaliser. -/
theorem plog_point_eq {a b : ℝ} (hb : 0 ≤ b) {k : ℕ} (v : Fin k → ℕ) {M : ℕ} (hM : M % 2 = 1)
    (hc : (M : ZMod (3 ^ k)) = syracValue k v) (hF : F (vlist v) < 2 ^ (vlist v).sum * M)
    (hlo : (3 : ℝ) ^ k * a ≤ (2 : ℝ) ^ (vlist v).sum * M - F (vlist v))
    (hhi : (2 : ℝ) ^ (vlist v).sum * M - F (vlist v) ≤ (3 : ℝ) ^ k * b) :
    Plog a b (fun N => vvec k N = v ∧ syr^[k] N = M) =
      (3 : ℝ) ^ k / ((2 : ℝ) ^ (vlist v).sum * M - F (vlist v)) / ∑ N ∈ oddSet a b, 1 / (N : ℝ) := by
  rw [plog_point hb v hM]
  obtain ⟨N, hN⟩ := (preimage_iff v M).mpr ⟨hc, hF.le⟩
  have hNR : (3 : ℝ) ^ k * N = (2 : ℝ) ^ (vlist v).sum * M - F (vlist v) := by
    have : ((3 ^ k * N + F (vlist v) : ℕ) : ℝ) = ((2 ^ (vlist v).sum * M : ℕ) : ℝ) := by rw [hN]
    push_cast at this; linarith
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  have hmem : N ∈ oddSet a b := by
    rw [mem_oddSet hb]
    refine ⟨matches_odd (vlist_pos v) (matches_of_affine v hM hN).1, ?_, ?_⟩
    · rw [← hNR] at hlo; refine le_of_mul_le_mul_left hlo h3
    · rw [← hNR] at hhi; refine le_of_mul_le_mul_left hhi h3
  rw [if_pos ⟨N, hmem, hN⟩]

/-! ## (1.20): the `1/M` approximation and the upper half of (5.20) (`SESSION 576`) -/

theorem weight_eq_vlist {k : ℕ} (v : Fin k → ℕ) : weight k v = 1 / (2 : ℝ) ^ (vlist v).sum := by
  rw [weight, prod_pow_eq_pow_sum, vlist_sum, one_div_pow]

/-- **The `1/M` approximation**: for `F ≤ 3^k 2^s` and `2·3^k ≤ M`,
`3^k 2^{−s}/M ≤ 3^k/(2^s M − F) ≤ (1 + 2·3^k/M)·3^k 2^{−s}/M`. -/
theorem inv_affine_bounds {k s : ℕ} {F M : ℝ} (hF0 : 0 ≤ F) (hF : F ≤ 3 ^ k * 2 ^ s) (hM : 2 * 3 ^ k ≤ M) :
    1 / (2 : ℝ) ^ s * (3 ^ k / M) ≤ 3 ^ k / (2 ^ s * M - F) ∧
      3 ^ k / (2 ^ s * M - F) ≤ (1 + 2 * 3 ^ k / M) * (1 / (2 : ℝ) ^ s * (3 ^ k / M)) := by
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  have h2 : (0 : ℝ) < 2 ^ s := by positivity
  have hM0 : 0 < M := by linarith
  have hD : 2 ^ s * M / 2 ≤ 2 ^ s * M - F := by nlinarith
  have hD0 : 0 < 2 ^ s * M - F := by nlinarith
  constructor
  · rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) hD0]; nlinarith
  · rw [div_le_iff₀ hD0]
    have e : (1 + 2 * 3 ^ k / M) * (1 / (2 : ℝ) ^ s * (3 ^ k / M)) * (2 ^ s * M - F) =
        3 ^ k * (1 + 2 * 3 ^ k / M) * (1 - F / (2 ^ s * M)) := by field_simp
    rw [e]
    have hFM : F / (2 ^ s * M) ≤ 3 ^ k / M := by
      rw [div_le_div_iff₀ (by positivity) hM0]; nlinarith
    have hq : 3 ^ k / M ≤ 1 / 2 := by rw [div_le_iff₀ hM0]; linarith
    have hq0 : 0 ≤ 3 ^ k / M := by positivity
    have : 1 ≤ (1 + 2 * (3 ^ k / M)) * (1 - 3 ^ k / M) := by nlinarith
    have : 1 ≤ (1 + 2 * 3 ^ k / M) * (1 - F / (2 ^ s * M)) := by
      rw [mul_div_assoc]
      nlinarith
    nlinarith

theorem sum_filter_product {α β : Type*} (s : Finset α) (t : Finset β) (P : α → Prop) (Q : β → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred fun p : α × β => P p.1 ∧ Q p.2] (f : α × β → ℝ) :
    ∑ p ∈ (s ×ˢ t).filter (fun p => P p.1 ∧ Q p.2), f p = ∑ v ∈ s.filter P, ∑ M ∈ t.filter Q, f (v, M) := by
  rw [← sum_product]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter, mem_product]
  tauto

open Classical in
/-- Tao's function c_n, restricted to the finite range of `E'`: `c(X) = Σ_{M ∈ E', M ≡ X (3^k)} 3^k/M`. -/
noncomputable def cfun (x : ℝ) (m0 : ℕ) (Λ : ℝ) (E : Set ℕ) (k : ℕ) (X : ZMod (3 ^ k)) : ℝ :=
  ∑ M ∈ (range (⌊Λ * ((4 / 3 : ℝ) ^ m0 * x)⌋₊ + 1)).filter (InE' x m0 Λ E),
    if (M : ZMod (3 ^ k)) = X then (3 : ℝ) ^ k / M else 0

open Classical in
/-- **Tao's (5.20) bound, upper half**: if every `M ∈ E'` is at least `2·3^k`, then
`P(Syr^k ∈ E' ∧ ¬Dev_k) ≤ (1 + 2·3^k/M₋) W^{−1} Σ_{v ∉ Dev} weight(v)·c(syracValue k v)`, with `M₋` a lower bound on `E'`. -/
theorem plog_window_le {a b x Λ lam Mlo : ℝ} (hb : 0 ≤ b) {k m0 : ℕ} {E : Set ℕ}
    (hMlo : 2 * 3 ^ k ≤ Mlo) (hE : ∀ M, InE' x m0 Λ E M → Mlo ≤ M) :
    Plog a b (fun N => InE' x m0 Λ E (syr^[k] N) ∧ ¬DevEv lam (vvec k N)) ≤
      (1 + 2 * 3 ^ k / Mlo) / (∑ N ∈ oddSet a b, 1 / (N : ℝ)) *
        ∑ v ∈ (Fintype.piFinset fun _ : Fin k => range (⌈2 * (k : ℝ) + lam⌉₊ + 1)).filter (fun v => ¬DevEv lam v),
          weight k v * cfun x m0 Λ E k (syracValue k v) := by
  set W := ∑ N ∈ oddSet a b, 1 / (N : ℝ) with hW
  have hW0 : 0 ≤ W := sum_nonneg fun N _ => by positivity
  have hMlo0 : 0 < Mlo := lt_of_lt_of_le (by positivity) hMlo
  have hs := sum_filter_product (Fintype.piFinset fun _ : Fin k => range (⌈2 * (k : ℝ) + lam⌉₊ + 1))
    (range (⌊Λ * ((4 / 3 : ℝ) ^ m0 * x)⌋₊ + 1)) (fun v => ¬DevEv lam v) (InE' x m0 Λ E)
    (fun p => Plog a b (fun N => vvec k N = p.1 ∧ syr^[k] N = p.2))
  beta_reduce at hs
  rw [plog_split_aM, hs]
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [cfun, mul_sum, mul_sum]
  refine sum_le_sum fun M hM => ?_
  rw [mem_filter] at hM
  have hMge : Mlo ≤ M := hE M hM.2
  have hMR : 2 * (3 : ℝ) ^ k ≤ M := hMlo.trans hMge
  have hFle : (F (vlist v) : ℝ) ≤ 3 ^ k * 2 ^ (vlist v).sum := by
    have := F_le (vlist v); rw [vlist_length] at this; exact_mod_cast this
  have hFlt : F (vlist v) < 2 ^ (vlist v).sum * M := by
    have h3 : (0 : ℝ) < 3 ^ k := by positivity
    have : (F (vlist v) : ℝ) < 2 ^ (vlist v).sum * M := by
      calc (F (vlist v) : ℝ) ≤ 3 ^ k * 2 ^ (vlist v).sum := hFle
        _ < M * 2 ^ (vlist v).sum := by gcongr; linarith
        _ = 2 ^ (vlist v).sum * M := by ring
    exact_mod_cast this
  refine (plog_point_le hb v hM.2.1 hFlt).trans ?_
  obtain ⟨-, hup⟩ := inv_affine_bounds (k := k) (s := (vlist v).sum) (Nat.cast_nonneg (F (vlist v))) hFle hMR
  have hmono : (1 + 2 * 3 ^ k / (M : ℝ)) ≤ 1 + 2 * 3 ^ k / Mlo := by
    gcongr
  rw [weight_eq_vlist]
  split_ifs with hc
  · rw [div_eq_mul_inv _ W, div_eq_mul_inv _ W]
    have hWi : 0 ≤ W⁻¹ := inv_nonneg.mpr hW0
    have hpos : 0 ≤ 1 / (2 : ℝ) ^ (vlist v).sum * ((3 : ℝ) ^ k / M) := by positivity
    calc (3 : ℝ) ^ k / ((2 : ℝ) ^ (vlist v).sum * M - F (vlist v)) * W⁻¹
        ≤ (1 + 2 * 3 ^ k / (M : ℝ)) * (1 / (2 : ℝ) ^ (vlist v).sum * (3 ^ k / M)) * W⁻¹ := by gcongr
      _ ≤ (1 + 2 * 3 ^ k / Mlo) * (1 / (2 : ℝ) ^ (vlist v).sum * (3 ^ k / M)) * W⁻¹ := by gcongr
      _ = (1 + 2 * 3 ^ k / Mlo) * W⁻¹ * (1 / 2 ^ (vlist v).sum * (3 ^ k / M)) := by ring
  · rw [zero_div, mul_zero, mul_zero]

/-! ## (1.20): the lower half of (5.20), and the orientation to `glaw` (`SESSION 577`) -/

open Classical in
/-- **Tao's (5.20) bound, lower half**: if `E'` lies above `M₋ ≥ 2·3^k` and every congruent pair `(v, M)` with `v ∉ Dev`,
`M ∈ E'` has its affine preimage in the block, then `W^{−1} Σ_{v∉Dev} weight(v)·c(syracValue k v) ≤ P(Syr^k ∈ E' ∧ ¬Dev_k)`. -/
theorem plog_window_ge {a b x Λ lam Mlo : ℝ} (hb : 0 ≤ b) {k m0 : ℕ} {E : Set ℕ}
    (hMlo : 2 * 3 ^ k ≤ Mlo) (hE : ∀ M, InE' x m0 Λ E M → Mlo ≤ M)
    (hwin : ∀ v : Fin k → ℕ, ¬DevEv lam v → ∀ M, InE' x m0 Λ E M → (M : ZMod (3 ^ k)) = syracValue k v →
      (3 : ℝ) ^ k * a ≤ (2 : ℝ) ^ (vlist v).sum * M - F (vlist v) ∧
        (2 : ℝ) ^ (vlist v).sum * M - F (vlist v) ≤ (3 : ℝ) ^ k * b) :
    (∑ N ∈ oddSet a b, 1 / (N : ℝ))⁻¹ *
        ∑ v ∈ (Fintype.piFinset fun _ : Fin k => range (⌈2 * (k : ℝ) + lam⌉₊ + 1)).filter (fun v => ¬DevEv lam v),
          weight k v * cfun x m0 Λ E k (syracValue k v) ≤
      Plog a b (fun N => InE' x m0 Λ E (syr^[k] N) ∧ ¬DevEv lam (vvec k N)) := by
  set W := ∑ N ∈ oddSet a b, 1 / (N : ℝ) with hW
  have hW0 : 0 ≤ W := sum_nonneg fun N _ => by positivity
  have hs := sum_filter_product (Fintype.piFinset fun _ : Fin k => range (⌈2 * (k : ℝ) + lam⌉₊ + 1))
    (range (⌊Λ * ((4 / 3 : ℝ) ^ m0 * x)⌋₊ + 1)) (fun v => ¬DevEv lam v) (InE' x m0 Λ E)
    (fun p => Plog a b (fun N => vvec k N = p.1 ∧ syr^[k] N = p.2))
  beta_reduce at hs
  rw [plog_split_aM, hs, mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [mem_filter] at hv
  rw [cfun, mul_sum, mul_sum]
  refine sum_le_sum fun M hM => ?_
  rw [mem_filter] at hM
  have hMR : 2 * (3 : ℝ) ^ k ≤ M := hMlo.trans (hE M hM.2)
  have hFle : (F (vlist v) : ℝ) ≤ 3 ^ k * 2 ^ (vlist v).sum := by
    have := F_le (vlist v); rw [vlist_length] at this; exact_mod_cast this
  have hFlt : F (vlist v) < 2 ^ (vlist v).sum * M := by
    have h3 : (0 : ℝ) < 3 ^ k := by positivity
    have : (F (vlist v) : ℝ) < 2 ^ (vlist v).sum * M := by
      calc (F (vlist v) : ℝ) ≤ 3 ^ k * 2 ^ (vlist v).sum := hFle
        _ < M * 2 ^ (vlist v).sum := by gcongr; linarith
        _ = 2 ^ (vlist v).sum * M := by ring
    exact_mod_cast this
  rw [weight_eq_vlist]
  split_ifs with hc
  · obtain ⟨hlo, hhi⟩ := hwin v hv.2 M hM.2 hc
    rw [plog_point_eq hb v hM.2.1 hc hFlt hlo hhi]
    obtain ⟨hlow, -⟩ := inv_affine_bounds (k := k) (s := (vlist v).sum) (Nat.cast_nonneg (F (vlist v))) hFle hMR
    rw [div_eq_mul_inv _ W]
    have hWi : 0 ≤ W⁻¹ := inv_nonneg.mpr hW0
    calc W⁻¹ * (1 / (2 : ℝ) ^ (vlist v).sum * ((3 : ℝ) ^ k / M))
        = 1 / (2 : ℝ) ^ (vlist v).sum * ((3 : ℝ) ^ k / M) * W⁻¹ := by ring
      _ ≤ (3 : ℝ) ^ k / ((2 : ℝ) ^ (vlist v).sum * M - F (vlist v)) * W⁻¹ := by gcongr
  · rw [mul_zero, mul_zero]
    refine Plog_nonneg _ _ _

theorem glaw_true (k : ℕ) (X : ZMod (3 ^ k)) :
    glaw k (fun _ => True) X = ∑' a : Fin k → ℕ, weight k a * if xsN k k (ext a) = X then 1 else 0 := by
  unfold glaw
  refine tsum_congr fun a => ?_
  congr 1
  split_ifs <;> simp_all

/-- **Orientation for Prop 1.14**: averaging `g(syracValue k v)` over `Geom(2)^k` is `Σ_X g(X)·glaw k X`; `glaw` reads the
tuple reversed (`xsN_eq_tval`), and `weight` is invariant under reversal (`weight_comp_rev`). -/
theorem tsum_weight_syrac (k : ℕ) (g : ZMod (3 ^ k) → ℝ) :
    ∑' v : Fin k → ℕ, weight k v * g (syracValue k v) = ∑ X, g X * glaw k (fun _ => True) X := by
  let e : (Fin k → ℕ) ≃ (Fin k → ℕ) := Equiv.arrowCongr Fin.revPerm (Equiv.refl ℕ)
  have he : ∀ a, e a = a ∘ Fin.rev := fun a => by funext i; simp [e, Equiv.arrowCongr, Fin.revPerm]
  rw [← e.tsum_eq]
  have hl : ∀ a, weight k (e a) * g (syracValue k (e a)) = weight k a * g (xsN k k (ext a)) := fun a => by
    rw [he, weight_comp_rev, syracValue_eq_tval, xsN_eq_tval]
  rw [tsum_congr hl]
  simp only [glaw_true]
  have hsum : ∀ X : ZMod (3 ^ k), Summable fun a : Fin k → ℕ =>
      g X * (weight k a * if xsN k k (ext a) = X then (1 : ℝ) else 0) :=
    fun X => (summable_weight_ite (fun a => xsN k k (ext a) = X)).mul_left (g X)
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun X _ => hsum X]
  refine tsum_congr fun a => ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq univ (xsN k k (ext a)) (fun X => g X * weight k a)]
  simp only [mem_univ, if_true]
  ring

/-! ## (1.20): Tao's (5.25), and a sup bound on `cfun` that replaces Lemma 5.3 (`SESSION 578`) -/

/-- `q/a ≤ log(a/(a − q))` for `0 < q < a`. -/
theorem div_le_log_div_sub {a q : ℝ} (hq : 0 < q) (hqa : q < a) : q / a ≤ Real.log (a / (a - q)) := by
  have ha : 0 < a := hq.trans hqa
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (a - q) / a by apply div_pos <;> linarith)
  have e : Real.log (a / (a - q)) = -Real.log ((a - q) / a) := by
    rw [← Real.log_inv, inv_div]
  have e2 : (a - q) / a - 1 = -(q / a) := by field_simp; ring
  rw [e]; linarith

/-- **Tao's (5.25)**: for a finite set of naturals in one residue class mod `q ≥ 1`, inside `[M₀, M₁]` with `0 < M₀ ≤ M₁`,
`q Σ 1/M ≤ q/M₀ + log(M₁/M₀)`. -/
theorem harmonic_ap_le {q r : ℕ} (hq : 1 ≤ q) {M0 : ℝ} (hM0 : 0 < M0) (S : Finset ℕ) (hS : ∀ M ∈ S, M % q = r) :
    ∀ M1 : ℝ, M0 ≤ M1 → (∀ M ∈ S, M0 ≤ M ∧ (M : ℝ) ≤ M1) →
      (q : ℝ) * ∑ M ∈ S, 1 / (M : ℝ) ≤ q / M0 + Real.log (M1 / M0) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  induction S using Finset.induction_on_max with
  | empty =>
    intro M1 h01 _
    simp only [sum_empty, mul_zero]
    have : 0 ≤ Real.log (M1 / M0) := Real.log_nonneg (by rw [le_div_iff₀ hM0]; linarith)
    positivity
  | insert a T hlt ih =>
    intro M1 h01 hmem
    have haT : a ∉ T := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert haT, mul_add]
    obtain ⟨haM0, haM1⟩ := hmem a (mem_insert_self a T)
    have ha0 : (0 : ℝ) < a := hM0.trans_le haM0
    have hlog01 : Real.log (a / M0) ≤ Real.log (M1 / M0) :=
      Real.log_le_log (div_pos ha0 hM0) (div_le_div_of_nonneg_right haM1 hM0.le)
    have hsep : ∀ t ∈ T, (t : ℝ) ≤ a - q := by
      intro t ht
      have h1 : t < a := hlt t ht
      have h2 : (a - t) % q = 0 :=
        Nat.sub_mod_eq_zero_of_mod_eq ((hS a (mem_insert_self a T)).trans (hS t (mem_insert_of_mem ht)).symm)
      have h3 : q ≤ a - t := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h2)
      have : t + q ≤ a := by omega
      have : ((t + q : ℕ) : ℝ) ≤ a := by exact_mod_cast this
      push_cast at this; linarith
    rcases T.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · simp only [sum_empty, mul_zero, add_zero]
      have : (q : ℝ) * (1 / a) ≤ q / M0 := by
        rw [mul_one_div]; refine div_le_div_of_nonneg_left hq0.le hM0 haM0
      have : 0 ≤ Real.log (M1 / M0) := Real.log_nonneg (by rw [le_div_iff₀ hM0]; linarith)
      linarith
    · have htM0 : M0 ≤ (t : ℝ) := (hmem t (mem_insert_of_mem ht)).1
      have hM0aq : M0 ≤ (a : ℝ) - q := htM0.trans (hsep t ht)
      have hih := ih (fun M hM => hS M (mem_insert_of_mem hM)) ((a : ℝ) - q) hM0aq
        (fun M hM => ⟨(hmem M (mem_insert_of_mem hM)).1, hsep M hM⟩)
      have hqa : (q : ℝ) < a := by linarith
      have hkey := div_le_log_div_sub hq0 hqa
      have hsplit : Real.log (a / M0) = Real.log (a / (a - q)) + Real.log ((a - q) / M0) := by
        have hpos : (0 : ℝ) < a - q := by linarith
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp [show (a : ℝ) - q ≠ 0 by linarith]
      have : (q : ℝ) * (1 / a) = q / a := by ring
      linarith

/-- **A sup bound on Tao's c_n, replacing Lemma 5.3**: for `x > 0` and `Λ ≥ 1`,
`c(X) ≤ 3^k Λ/((4/3)^{m₀}x) + 2 log Λ` for every residue `X`. The first-passage condition in `E'` is not used. -/
theorem cfun_le {x Λ : ℝ} (hx : 0 < x) (hΛ : 1 ≤ Λ) {m0 k : ℕ} {E : Set ℕ} (X : ZMod (3 ^ k)) :
    cfun x m0 Λ E k X ≤ 3 ^ k * Λ / ((4 / 3 : ℝ) ^ m0 * x) + 2 * Real.log Λ := by
  classical
  set u : ℝ := (4 / 3 : ℝ) ^ m0 with hu
  have hu0 : 0 < u := by positivity
  have hΛ0 : 0 < Λ := by linarith
  set L := u * x / Λ with hL
  set U := Λ * (u * x) with hU
  have hL0 : 0 < L := by positivity
  have hLU : L ≤ U := by
    rw [hL, hU, div_le_iff₀ hΛ0]
    have h0 : 0 < u * x := by positivity
    have h2 : 1 ≤ Λ * Λ := by nlinarith
    calc u * x = 1 * (u * x) := by ring
      _ ≤ (Λ * Λ) * (u * x) := mul_le_mul_of_nonneg_right h2 h0.le
      _ = Λ * (u * x) * Λ := by ring
  set S := ((range (⌊Λ * ((4 / 3 : ℝ) ^ m0 * x)⌋₊ + 1)).filter (InE' x m0 Λ E)).filter
    (fun M : ℕ => ((M : ℕ) : ZMod (3 ^ k)) = X) with hS
  have hc : cfun x m0 Λ E k X = (3 : ℝ) ^ k * ∑ M ∈ S, 1 / (M : ℝ) := by
    unfold cfun
    rw [hS, sum_filter (s := (range (⌊Λ * ((4 / 3 : ℝ) ^ m0 * x)⌋₊ + 1)).filter (InE' x m0 Λ E))
      (p := fun M : ℕ => ((M : ℕ) : ZMod (3 ^ k)) = X), mul_sum]
    refine sum_congr rfl fun M _ => ?_
    split_ifs <;> ring
  rw [hc]
  have hmem : ∀ M ∈ S, L ≤ M ∧ (M : ℝ) ≤ U := by
    intro M hM
    rw [hS, mem_filter, mem_filter] at hM
    obtain ⟨⟨-, hin⟩, -⟩ := hM
    obtain ⟨-, -, -, hlo, hhi⟩ := hin
    refine ⟨?_, hhi⟩
    rw [hL, div_le_iff₀ hΛ0]
    have h1 : u * x ≤ Λ * M := hlo
    linarith [mul_comm Λ (M : ℝ)]
  have hres : ∀ M ∈ S, M % 3 ^ k = X.val := by
    intro M hM
    rw [hS, mem_filter] at hM
    rw [← hM.2, ZMod.val_natCast]
  have h := harmonic_ap_le (q := 3 ^ k) (Nat.one_le_pow _ _ (by norm_num)) hL0 S hres U hLU hmem
  push_cast at h
  have e1 : (3 : ℝ) ^ k / L = 3 ^ k * Λ / (u * x) := by rw [hL]; field_simp
  have e2 : Real.log (U / L) = 2 * Real.log Λ := by
    rw [hU, hL, show Λ * (u * x) / (u * x / Λ) = Λ ^ 2 by field_simp, Real.log_pow]; push_cast; ring
  rw [e1, e2] at h
  refine h

/-! ## (1.20): Tao's `Z` (5.21) through Prop 1.14, and (5.20) with explicit errors (`SESSION 579`) -/

open Classical in
/-- Tao's `Z` (5.21) over the finite range of `E'`: `Z = Σ_{M∈E'} 3^{m₀} P(Syrac(ℤ/3^{m₀}) = M mod 3^{m₀})/M`. -/
noncomputable def Zval (x : ℝ) (m0 : ℕ) (Λ : ℝ) (E : Set ℕ) : ℝ :=
  ∑ M ∈ (range (⌊Λ * ((4 / 3 : ℝ) ^ m0 * x)⌋₊ + 1)).filter (InE' x m0 Λ E),
    (3 : ℝ) ^ m0 * glaw m0 (fun _ => True) (M : ZMod (3 ^ m0)) / M

theorem cfun_nonneg (x : ℝ) (m0 : ℕ) (Λ : ℝ) (E : Set ℕ) (k : ℕ) (X : ZMod (3 ^ k)) : 0 ≤ cfun x m0 Λ E k X := by
  classical
  unfold cfun
  refine sum_nonneg fun M _ => ?_
  split_ifs <;> positivity

/-- **The averaged `c`-sum is Tao's `Z`**: for `m₀ ≤ k`, `Σ_X c_k(X)·avg_{m₀}(law of X_k)(X) = Z`, independent of `k`. -/
theorem sum_cfun_avgm {x Λ : ℝ} {m0 k : ℕ} {E : Set ℕ} (h : m0 ≤ k) :
    ∑ X, cfun x m0 Λ E k X * avgm h (glaw k fun _ => True) X = Zval x m0 Λ E := by
  classical
  unfold cfun Zval
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun M _ => ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq]
  simp only [mem_univ, if_true]
  rw [avgm_eq_push, push_glaw, redm_natCast]
  field_simp

/-- **Tao's use of Prop 1.14 in (5.20)**: for `m₀ ≤ k` and `c ≤ B`,
`|Σ_X c_k(X)·P(X_k = X) − Z| ≤ B·Osc_{m₀,k}(law of X_k)`. -/
theorem sum_cfun_glaw_sub_Z {x Λ B : ℝ} {m0 k : ℕ} {E : Set ℕ} (h : m0 ≤ k)
    (hB : ∀ X, cfun x m0 Λ E k X ≤ B) :
    |∑ X, cfun x m0 Λ E k X * glaw k (fun _ => True) X - Zval x m0 Λ E| ≤
      B * osc h (glaw k fun _ => True) := by
  rw [← sum_cfun_avgm h, ← sum_sub_distrib, osc, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun X _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (cfun_nonneg x m0 Λ E k X)]
  refine mul_le_mul_of_nonneg_right (hB X) (abs_nonneg _)

open Classical in
/-- **Dropping `¬Dev`**: with `c ≤ B`, the restricted sum `Σ_{v∉Dev} weight(v)·c(syracValue k v)` is within `B·P(Dev_k)` of
the full average. -/
theorem notDev_sum_close {x Λ lam B : ℝ} {m0 k : ℕ} {E : Set ℕ} (hB : ∀ X, cfun x m0 Λ E k X ≤ B) :
    0 ≤ (∑' v : Fin k → ℕ, weight k v * cfun x m0 Λ E k (syracValue k v)) -
        ∑ v ∈ (Fintype.piFinset fun _ : Fin k => range (⌈2 * (k : ℝ) + lam⌉₊ + 1)).filter (fun v => ¬DevEv lam v),
          weight k v * cfun x m0 Λ E k (syracValue k v) ∧
      (∑' v : Fin k → ℕ, weight k v * cfun x m0 Λ E k (syracValue k v)) -
        ∑ v ∈ (Fintype.piFinset fun _ : Fin k => range (⌈2 * (k : ℝ) + lam⌉₊ + 1)).filter (fun v => ¬DevEv lam v),
          weight k v * cfun x m0 Λ E k (syracValue k v) ≤ B * Pr k (DevEv lam) := by
  set T := (Fintype.piFinset fun _ : Fin k => range (⌈2 * (k : ℝ) + lam⌉₊ + 1)).filter (fun v => ¬DevEv lam v)
  set f : (Fin k → ℕ) → ℝ := fun v => weight k v * cfun x m0 Λ E k (syracValue k v) with hf
  have hf0 : ∀ v, 0 ≤ f v := fun v => mul_nonneg (weight_nonneg k v) (cfun_nonneg _ _ _ _ _ _)
  have hB0 : 0 ≤ B := (cfun_nonneg x m0 Λ E k 0).trans (hB 0)
  have hfB : ∀ v, f v ≤ B * weight k v := fun v => by
    rw [hf, mul_comm B]; refine mul_le_mul_of_nonneg_left (hB _) (weight_nonneg k v)
  have hsf : Summable f := Summable.of_nonneg_of_le hf0 hfB ((hasSum_weight k).summable.mul_left B)
  have hT : ∑ v ∈ T, f v = ∑' v, if v ∈ T then f v else 0 := by
    rw [tsum_eq_sum (s := T) fun v hv => if_neg hv]
    refine sum_congr rfl fun v hv => (if_pos hv).symm
  have hsT : Summable fun v => if v ∈ T then f v else 0 :=
    Summable.of_nonneg_of_le (fun v => by split_ifs <;> simp [hf0 v]) (fun v => by split_ifs <;> simp [hf0 v]) hsf
  have hsC : Summable fun v => if v ∈ T then 0 else f v :=
    Summable.of_nonneg_of_le (fun v => by split_ifs <;> simp [hf0 v]) (fun v => by split_ifs <;> simp [hf0 v]) hsf
  have hdiff : (∑' v, f v) - ∑ v ∈ T, f v = ∑' v, if v ∈ T then 0 else f v := by
    rw [hT, ← Summable.tsum_sub hsf hsT]
    refine tsum_congr fun v => ?_
    split_ifs <;> ring
  rw [hdiff]
  refine ⟨tsum_nonneg fun v => by split_ifs <;> simp [hf0 v], ?_⟩
  rw [Pr_eq_tsum, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun v => ?_) hsC ((summable_weight_ite _).mul_left B)
  split_ifs with h1 h2 h2
  · simp only [mul_one]; refine mul_nonneg hB0 (weight_nonneg k v)
  · simp only [mul_zero]; positivity
  · simp only [mul_one]; refine hfB v
  · exfalso
    refine h1 (mem_filter.mpr ⟨mem_box_of_not_dev h2, h2⟩)

open Classical in
/-- **(5.20) with all errors explicit**: for `m₀ ≤ k` and `c ≤ B`,
`|Σ_{v∉Dev} weight(v)·c(syracValue k v) − Z| ≤ B·(P(Dev_k) + Osc_{m₀,k})`. -/
theorem notDev_sum_sub_Z {x Λ lam B : ℝ} {m0 k : ℕ} {E : Set ℕ} (h : m0 ≤ k) (hB : ∀ X, cfun x m0 Λ E k X ≤ B) :
    |∑ v ∈ (Fintype.piFinset fun _ : Fin k => range (⌈2 * (k : ℝ) + lam⌉₊ + 1)).filter (fun v => ¬DevEv lam v),
        weight k v * cfun x m0 Λ E k (syracValue k v) - Zval x m0 Λ E| ≤
      B * (Pr k (DevEv lam) + osc h (glaw k fun _ => True)) := by
  obtain ⟨h1, h2⟩ := notDev_sum_close (lam := lam) hB
  have h3 := sum_cfun_glaw_sub_Z h hB
  rw [← tsum_weight_syrac] at h3
  rw [abs_le] at h3 ⊢
  constructor <;> nlinarith [h3.1, h3.2]

/-! ## (1.20): assembly of Prop 5.2 and (5.20) over passage steps (`SESSION 580`) -/

/-- Moving the deviation event from `vvec n₀` to the prefix `vvec k` (`k ≤ n₀`) costs at most `P(Dev_{n₀})`. -/
theorem plog_dev_shift {a b lam : ℝ} {k n0 : ℕ} (hk : k ≤ n0) (A : ℕ → Prop) :
    Plog a b (fun N => A N ∧ ¬DevEv lam (vvec n0 N)) ≤ Plog a b (fun N => A N ∧ ¬DevEv lam (vvec k N)) ∧
      Plog a b (fun N => A N ∧ ¬DevEv lam (vvec k N)) - Plog a b (fun N => DevEv lam (vvec n0 N)) ≤
        Plog a b (fun N => A N ∧ ¬DevEv lam (vvec n0 N)) := by
  constructor
  · refine Plog_mono a b fun N h => ⟨h.1, fun hd => h.2 (dev_prefix hk hd)⟩
  · have h1 := Plog_and_ge a b (fun N => A N ∧ ¬DevEv lam (vvec k N)) (fun N => ¬DevEv lam (vvec n0 N))
    have h2 : Plog a b (fun N => ¬¬DevEv lam (vvec n0 N)) ≤ Plog a b (fun N => DevEv lam (vvec n0 N)) :=
      Plog_mono a b fun N h => not_not.mp h
    have h3 : Plog a b (fun N => (A N ∧ ¬DevEv lam (vvec k N)) ∧ ¬DevEv lam (vvec n0 N)) ≤
        Plog a b (fun N => A N ∧ ¬DevEv lam (vvec n0 N)) := Plog_mono a b fun N h => ⟨h.1.1, h.2⟩
    linarith

open Classical in
/-- **Assembly of Prop 5.2 and (5.20)**: with `R ⊆ [2m₀, n₀]` the passage steps that can carry mass and `I ⊆ R` those whose
affine preimages lie in the block, `P(Pass_x ∈ E)` lies between `#I·(W^{−1}(Z − ε) − P(Dev))` and
`#R·(1 + δ)W^{−1}(Z + ε) + P(Dev)`, where `δ = 2·3^{n₀}Λ/((4/3)^{m₀}x)`. -/
theorem pass_assembly {x lam Λ a b B ε : ℝ} {m0 n0 : ℕ} {E : Set ℕ} (I R : Finset ℕ)
    (hx : 0 < x) (hlam : 0 ≤ lam) (hm0 : 1 ≤ m0)
    (hΛ : 4 / 3 * ((2 : ℝ) ^ (lam + 1)) ^ 2 ≤ Λ) (hm : Λ * ((2 : ℝ) ^ (lam + 1)) ^ 2 < (4 / 3 : ℝ) ^ m0)
    (ha4 : (4 : ℝ) ^ n0 ≤ a) (ha : (2 : ℝ) ^ (lam + 1) * ((4 / 3 : ℝ) ^ m0 * x) < a)
    (hb : (2 : ℝ) ^ (lam + 1) * b ≤ (4 / 3 : ℝ) ^ n0 * x) (hab : a ≤ b)
    (hMlo : 2 * 3 ^ n0 ≤ (4 / 3 : ℝ) ^ m0 * x / Λ)
    (hR : R ⊆ Icc (2 * m0) n0) (hIR : I ⊆ R)
    (hvan : ∀ n ∈ Icc m0 n0, n ∉ R → ∀ N ∈ oddSet a b, ¬DevEv lam (vvec n0 N) →
      ¬InE' x m0 Λ E (syr^[n - m0] N))
    (hwin : ∀ n ∈ I, ∀ v : Fin (n - m0) → ℕ, ¬DevEv lam v → ∀ M, InE' x m0 Λ E M →
      (M : ZMod (3 ^ (n - m0))) = syracValue (n - m0) v →
      (3 : ℝ) ^ (n - m0) * a ≤ (2 : ℝ) ^ (vlist v).sum * M - F (vlist v) ∧
        (2 : ℝ) ^ (vlist v).sum * M - F (vlist v) ≤ (3 : ℝ) ^ (n - m0) * b)
    (hB : ∀ k ≤ n0, ∀ X, cfun x m0 Λ E k X ≤ B)
    (hε : ∀ k (h : m0 ≤ k), k ≤ n0 → B * (Pr k (DevEv lam) + osc h (glaw k fun _ => True)) ≤ ε) :
    (I.card : ℝ) * ((∑ N ∈ oddSet a b, 1 / (N : ℝ))⁻¹ * (Zval x m0 Λ E - ε) -
        Plog a b (fun N => DevEv lam (vvec n0 N))) ≤ Plog a b (fun N => Pass x N ∈ E) ∧
      Plog a b (fun N => Pass x N ∈ E) ≤
        (R.card : ℝ) * ((1 + 2 * 3 ^ n0 * Λ / ((4 / 3 : ℝ) ^ m0 * x)) * (∑ N ∈ oddSet a b, 1 / (N : ℝ))⁻¹ *
          (Zval x m0 Λ E + ε)) + Plog a b (fun N => DevEv lam (vvec n0 N)) := by
  set W := ∑ N ∈ oddSet a b, 1 / (N : ℝ) with hW
  set Z := Zval x m0 Λ E with hZ
  set Pd := Plog a b (fun N => DevEv lam (vvec n0 N)) with hPd
  set u : ℝ := (4 / 3 : ℝ) ^ m0 with hu
  have hu0 : 0 < u := by positivity
  have hΛ1 : 1 ≤ Λ := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (lam + 1) := Real.one_le_rpow (by norm_num) (by linarith)
    nlinarith
  have hΛ0 : 0 < Λ := by linarith
  have hb0 : 0 ≤ b := by linarith [lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 ^ n0) ha4]
  have hW0 : 0 ≤ W := sum_nonneg fun N _ => by positivity
  set Mlo := u * x / Λ with hMlodef
  have hE : ∀ M, InE' x m0 Λ E M → Mlo ≤ M := fun M hM => by
    rw [hMlodef, div_le_iff₀ hΛ0]; linarith [hM.2.2.2.1, mul_comm Λ (M : ℝ)]
  set Pn := fun n => Plog a b (fun N => InE' x m0 Λ E (syr^[n - m0] N) ∧ ¬DevEv lam (vvec n0 N)) with hPn
  obtain ⟨hlow, hup⟩ := plog_pass_window (E := E) (Λ := Λ) hx hlam hm0 hΛ hm ha4 ha hb hab
  -- per-step bounds
  have hSk : ∀ n ∈ R, |∑ v ∈ (Fintype.piFinset fun _ : Fin (n - m0) => range (⌈2 * ((n - m0 : ℕ) : ℝ) + lam⌉₊ + 1)).filter
      (fun v => ¬DevEv lam v), weight (n - m0) v * cfun x m0 Λ E (n - m0) (syracValue (n - m0) v) - Z| ≤ ε := by
    intro n hn
    have hn' := mem_Icc.mp (hR hn)
    have hk : m0 ≤ n - m0 := by omega
    refine (notDev_sum_sub_Z hk (hB (n - m0) (by omega))).trans (hε _ hk (by omega))
  have hδ : ∀ n ∈ R, (1 + 2 * 3 ^ (n - m0) / Mlo) ≤ 1 + 2 * 3 ^ n0 * Λ / (u * x) := by
    intro n hn
    have hn' := mem_Icc.mp (hR hn)
    have h3 : (3 : ℝ) ^ (n - m0) ≤ 3 ^ n0 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hM0 : 0 < Mlo := by positivity
    rw [show 2 * 3 ^ n0 * Λ / (u * x) = 2 * 3 ^ n0 / Mlo by rw [hMlodef]; field_simp]
    gcongr
  have hup_n : ∀ n ∈ R, Pn n ≤ (1 + 2 * 3 ^ n0 * Λ / (u * x)) * W⁻¹ * (Z + ε) := by
    intro n hn
    have hn' := mem_Icc.mp (hR hn)
    have hMk : 2 * 3 ^ (n - m0) ≤ Mlo :=
      le_trans (by have : (3 : ℝ) ^ (n - m0) ≤ 3 ^ n0 := pow_le_pow_right₀ (by norm_num) (by omega); linarith) hMlo
    have h1 := (plog_dev_shift (a := a) (b := b) (lam := lam) (show n - m0 ≤ n0 by omega)
      (fun N => InE' x m0 Λ E (syr^[n - m0] N))).1
    have h2 := plog_window_le (lam := lam) (k := n - m0) (E := E) (a := a) hb0 hMk hE
    have h3 := (abs_le.mp (hSk n hn)).2
    have hS0 : 0 ≤ ∑ v ∈ (Fintype.piFinset fun _ : Fin (n - m0) => range (⌈2 * ((n - m0 : ℕ) : ℝ) + lam⌉₊ + 1)).filter
        (fun v => ¬DevEv lam v), weight (n - m0) v * cfun x m0 Λ E (n - m0) (syracValue (n - m0) v) :=
      sum_nonneg fun v _ => mul_nonneg (weight_nonneg _ _) (cfun_nonneg _ _ _ _ _ _)
    have hd := hδ n hn
    have hc0 : 0 ≤ 1 + 2 * 3 ^ (n - m0) / Mlo := by positivity
    calc Pn n ≤ _ := h1
      _ ≤ _ := h2
      _ = (1 + 2 * 3 ^ (n - m0) / Mlo) * W⁻¹ * _ := by rw [div_eq_mul_inv]
      _ ≤ (1 + 2 * 3 ^ n0 * Λ / (u * x)) * W⁻¹ * (Z + ε) := by
        gcongr
        linarith
  have hlow_n : ∀ n ∈ I, W⁻¹ * (Z - ε) - Pd ≤ Pn n := by
    intro n hn
    have hnR := hIR hn
    have hn' := mem_Icc.mp (hR hnR)
    have hMk : 2 * 3 ^ (n - m0) ≤ Mlo :=
      le_trans (by have : (3 : ℝ) ^ (n - m0) ≤ 3 ^ n0 := pow_le_pow_right₀ (by norm_num) (by omega); linarith) hMlo
    have h1 := (plog_dev_shift (a := a) (b := b) (lam := lam) (show n - m0 ≤ n0 by omega)
      (fun N => InE' x m0 Λ E (syr^[n - m0] N))).2
    have h2 := plog_window_ge (lam := lam) (k := n - m0) (E := E) hb0 hMk hE (hwin n hn)
    have h3 := (abs_le.mp (hSk n hnR)).1
    have : W⁻¹ * (Z - ε) ≤ W⁻¹ * ∑ v ∈ (Fintype.piFinset fun _ : Fin (n - m0) =>
        range (⌈2 * ((n - m0 : ℕ) : ℝ) + lam⌉₊ + 1)).filter (fun v => ¬DevEv lam v),
        weight (n - m0) v * cfun x m0 Λ E (n - m0) (syracValue (n - m0) v) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hW0)
    linarith
  -- vanishing off `R`
  have hzero : ∀ n ∈ Icc m0 n0, n ∉ R → Pn n = 0 := fun n hn hnR =>
    Plog_eq_zero fun N hN h => hvan n hn hnR N hN h.2 h.1
  have hsumR : ∑ n ∈ Icc m0 n0, Pn n = ∑ n ∈ R, Pn n := by
    refine (sum_subset (fun n hn => ?_) (fun n hn hnR => hzero n hn hnR)).symm
    have := mem_Icc.mp (hR hn); refine mem_Icc.mpr ⟨by omega, this.2⟩
  constructor
  · have hIsub : ∑ n ∈ I, Pn n ≤ ∑ n ∈ Icc m0 n0, Pn n := by
      rw [hsumR]
      refine sum_le_sum_of_subset_of_nonneg hIR fun n _ _ => Plog_nonneg _ _ _
    calc (I.card : ℝ) * (W⁻¹ * (Z - ε) - Pd) = ∑ _n ∈ I, (W⁻¹ * (Z - ε) - Pd) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ I, Pn n := sum_le_sum hlow_n
      _ ≤ _ := hIsub
      _ ≤ _ := hlow
  · calc Plog a b (fun N => Pass x N ∈ E) ≤ ∑ n ∈ Icc m0 n0, Pn n + Pd := hup
      _ = ∑ n ∈ R, Pn n + Pd := by rw [hsumR]
      _ ≤ ∑ _n ∈ R, (1 + 2 * 3 ^ n0 * Λ / (u * x)) * W⁻¹ * (Z + ε) + Pd := by
          gcongr with n hn; refine hup_n n hn
      _ = _ := by rw [sum_const, nsmul_eq_mul]

/-! ## (1.20): where window events sit, and the preimage window (`SESSION 581`) -/

/-- Off `Dev`, the total valuation `s = |v|` of a length-`k` vector satisfies `2^s ≤ 2^λ 4^k` and `4^k ≤ 2^λ 2^s`. -/
theorem pow_bounds_of_not_dev {k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {v : Fin k → ℕ} (hv : ¬DevEv lam v) :
    (2 : ℝ) ^ (vlist v).sum ≤ 2 ^ lam * 4 ^ k ∧ (4 : ℝ) ^ k ≤ 2 ^ lam * 2 ^ (vlist v).sum := by
  have hA1 : (1 : ℝ) ≤ (2 : ℝ) ^ lam := Real.one_le_rpow (by norm_num) hlam
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have e : vlist v = [] := List.eq_nil_of_length_eq_zero (vlist_length v)
    rw [e]; simp only [List.sum_nil, pow_zero, mul_one]; refine ⟨hA1, hA1⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold DevEv at hv
  push Not at hv
  obtain ⟨hup, hdn⟩ := hv j (mem_range.mpr (by omega))
  have hs : (vlist v).sum = Ssum (ext v) j := by
    rw [vlist_sum, Ssum, ← Fin.sum_univ_eq_sum_range (fun i => Mix.ext v i + 1)]
    refine sum_congr rfl fun i _ => ?_
    simp only [Mix.ext, dif_pos i.2]
  rw [← hs] at hup hdn
  have hrp : ∀ r : ℕ, (2 : ℝ) ^ r = (2 : ℝ) ^ (r : ℝ) := fun r => (Real.rpow_natCast 2 r).symm
  have hF2 : (4 : ℝ) ^ (j + 1) = (2 : ℝ) ^ ((2 * (j + 1) : ℕ) : ℝ) := by rw [← hrp, pow_mul]; norm_num
  constructor
  · rw [hF2, hrp, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast at hup ⊢; linarith
  · rw [hF2, hrp, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast at hdn ⊢; linarith

/-- **Where a window event can sit**: off `Dev_{n₀}`, with `N ≥ 4^{n₀}` and `m₀ ≤ n ≤ n₀`, `Syr^{n−m₀} N ∈ E'` forces
`N ≤ ΓΛ(4/3)^n x` and `(4/3)^n x ≤ ΓΛN`, where `Γ = 2^{λ+1}`. -/
theorem window_location {x lam Λ : ℝ} {N m0 n n0 : ℕ} {E : Set ℕ} (hN : N % 2 = 1) (hlam : 0 ≤ lam)
    (hdev : ¬DevEv lam (vvec n0 N)) (hN4 : (4 : ℝ) ^ n0 ≤ N) (hmn : m0 ≤ n) (hn : n ≤ n0)
    (hin : InE' x m0 Λ E (syr^[n - m0] N)) (hΛ0 : 0 ≤ Λ) :
    (N : ℝ) ≤ (2 : ℝ) ^ (lam + 1) * Λ * ((4 / 3 : ℝ) ^ n * x) ∧
      (4 / 3 : ℝ) ^ n * x ≤ (2 : ℝ) ^ (lam + 1) * Λ * N := by
  obtain ⟨t1, t2⟩ := track_of_not_dev hN hlam hdev hN4 (n - m0) (by omega)
  obtain ⟨-, -, -, hlo, hhi⟩ := hin
  set Γ := (2 : ℝ) ^ (lam + 1)
  set M : ℝ := (syr^[n - m0] N : ℝ)
  have hΓ : 0 < Γ := by positivity
  have hp : (4 / 3 : ℝ) ^ (n - m0) * (3 / 4 : ℝ) ^ (n - m0) = 1 := by rw [← mul_pow]; norm_num
  have hnm : (4 / 3 : ℝ) ^ n = (4 / 3 : ℝ) ^ m0 * (4 / 3 : ℝ) ^ (n - m0) := by
    rw [← pow_add]; congr 1; omega
  have hp0 : (0 : ℝ) < (4 / 3 : ℝ) ^ (n - m0) := by positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  constructor
  · have h1 : (3 / 4 : ℝ) ^ (n - m0) * N ≤ Γ * (Λ * ((4 / 3 : ℝ) ^ m0 * x)) :=
      t1.trans (mul_le_mul_of_nonneg_left hhi hΓ.le)
    calc (N : ℝ) = (4 / 3 : ℝ) ^ (n - m0) * ((3 / 4 : ℝ) ^ (n - m0) * N) := by rw [← mul_assoc, hp, one_mul]
      _ ≤ (4 / 3 : ℝ) ^ (n - m0) * (Γ * (Λ * ((4 / 3 : ℝ) ^ m0 * x))) := by gcongr
      _ = Γ * Λ * ((4 / 3 : ℝ) ^ n * x) := by rw [hnm]; ring
  · have h1 : (4 / 3 : ℝ) ^ m0 * x ≤ Λ * (Γ * ((3 / 4 : ℝ) ^ (n - m0) * N)) :=
      hlo.trans (mul_le_mul_of_nonneg_left t2 hΛ0)
    calc (4 / 3 : ℝ) ^ n * x = (4 / 3 : ℝ) ^ (n - m0) * ((4 / 3 : ℝ) ^ m0 * x) := by rw [hnm]; ring
      _ ≤ (4 / 3 : ℝ) ^ (n - m0) * (Λ * (Γ * ((3 / 4 : ℝ) ^ (n - m0) * N))) := by gcongr
      _ = Γ * Λ * N * ((4 / 3 : ℝ) ^ (n - m0) * (3 / 4 : ℝ) ^ (n - m0)) := by ring
      _ = Γ * Λ * N := by rw [hp, mul_one]

/-- **The preimage window**: if `ΓΛa ≤ (4/3)^n x` and `ΓΛ(4/3)^n x ≤ b` (with `Γ = 2^{λ+1}`), `E'` lies above
`2·3^k` (`k = n − m₀`), then for `v ∉ Dev` and `M ∈ E'`, `3^k a ≤ 2^{|v|}M − F(v) ≤ 3^k b`. -/
theorem preimage_window {x lam Λ a b : ℝ} {m0 n : ℕ} {E : Set ℕ} (hlam : 0 ≤ lam) (hx : 0 < x) (hmn : m0 ≤ n)
    (hI1 : (2 : ℝ) ^ (lam + 1) * Λ * a ≤ (4 / 3 : ℝ) ^ n * x)
    (hI2 : (2 : ℝ) ^ (lam + 1) * Λ * ((4 / 3 : ℝ) ^ n * x) ≤ b)
    {v : Fin (n - m0) → ℕ} (hv : ¬DevEv lam v) {M : ℕ} (hM : InE' x m0 Λ E M) (hM2 : 2 * (3 : ℝ) ^ (n - m0) ≤ M) :
    (3 : ℝ) ^ (n - m0) * a ≤ (2 : ℝ) ^ (vlist v).sum * M - F (vlist v) ∧
      (2 : ℝ) ^ (vlist v).sum * M - F (vlist v) ≤ (3 : ℝ) ^ (n - m0) * b := by
  obtain ⟨hB1, hB2⟩ := pow_bounds_of_not_dev hlam hv
  obtain ⟨-, -, -, hlo, hhi⟩ := hM
  set A := (2 : ℝ) ^ lam with hA
  set S := (2 : ℝ) ^ (vlist v).sum with hS
  set u := (4 / 3 : ℝ) ^ m0 with hu
  have hA1 : (1 : ℝ) ≤ A := Real.one_le_rpow (by norm_num) hlam
  have hΓ : (2 : ℝ) ^ (lam + 1) = 2 * A := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  rw [hΓ] at hI1 hI2
  have hF : (F (vlist v) : ℝ) ≤ 3 ^ (n - m0) * S := by
    have := F_le (vlist v); rw [vlist_length] at this
    rw [hS]; exact_mod_cast this
  have hF0 : (0 : ℝ) ≤ F (vlist v) := Nat.cast_nonneg _
  have hS0 : 0 < S := by positivity
  have h3 : (0 : ℝ) < 3 ^ (n - m0) := by positivity
  have hu0 : 0 < u := by positivity
  have h4 : (4 : ℝ) ^ (n - m0) = 3 ^ (n - m0) * (4 / 3 : ℝ) ^ (n - m0) := by rw [← mul_pow]; norm_num
  have hnm : (4 / 3 : ℝ) ^ n = u * (4 / 3 : ℝ) ^ (n - m0) := by rw [hu, ← pow_add]; congr 1; omega
  have hM0 : (0 : ℝ) < M := by linarith
  have hΛ0 : 0 < Λ := by
    by_contra h; push Not at h
    have : 0 < u * x := by positivity
    nlinarith
  constructor
  · -- `2^s M − F ≥ 2^s M/2 ≥ 4^k ux/(2AΛ) ≥ 3^k a`
    have e1 : S * M / 2 ≤ S * M - F (vlist v) := by nlinarith
    have e2 : (4 : ℝ) ^ (n - m0) * (u * x) ≤ A * Λ * (S * M) := by
      calc (4 : ℝ) ^ (n - m0) * (u * x) ≤ (A * S) * (Λ * M) := by
            refine mul_le_mul hB2 hlo (by positivity) (by positivity)
        _ = A * Λ * (S * M) := by ring
    have e3 : (3 : ℝ) ^ (n - m0) * (2 * A * Λ * a) ≤ (4 : ℝ) ^ (n - m0) * (u * x) := by
      rw [h4]
      calc (3 : ℝ) ^ (n - m0) * (2 * A * Λ * a) ≤ 3 ^ (n - m0) * ((4 / 3 : ℝ) ^ n * x) := by gcongr
        _ = 3 ^ (n - m0) * (4 / 3 : ℝ) ^ (n - m0) * (u * x) := by rw [hnm]; ring
    have hAΛ : 0 < A * Λ := by positivity
    have h5 : (3 : ℝ) ^ (n - m0) * a * 2 * (A * Λ) ≤ S * M * (A * Λ) := by nlinarith
    have h6 := le_of_mul_le_mul_right h5 hAΛ
    have : (3 : ℝ) ^ (n - m0) * a ≤ S * M / 2 := by linarith
    linarith
  · have e1 : S * M ≤ A * (4 : ℝ) ^ (n - m0) * (Λ * (u * x)) := mul_le_mul hB1 hhi (by positivity) (by positivity)
    have e2 : A * (4 : ℝ) ^ (n - m0) * (Λ * (u * x)) ≤ 3 ^ (n - m0) * b := by
      rw [h4]
      have : A * Λ * ((4 / 3 : ℝ) ^ n * x) ≤ b := by
        have : 0 ≤ A * Λ * ((4 / 3 : ℝ) ^ n * x) := by positivity
        linarith
      calc A * (3 ^ (n - m0) * (4 / 3 : ℝ) ^ (n - m0)) * (Λ * (u * x)) = 3 ^ (n - m0) * (A * Λ * ((4 / 3 : ℝ) ^ n * x)) := by
            rw [hnm]; ring
        _ ≤ 3 ^ (n - m0) * b := by gcongr
    linarith

/-! ## (1.20): the block bound with explicit index sets, and counting them (`SESSION 582`) -/

open Classical in
/-- **`pass_assembly` on a block, index sets explicit**: with `t_n = (4/3)^n x`, `Γ = 2^{λ+1}`,
`R = {n ∈ [2m₀, n₀] : a ≤ ΓΛt_n ∧ t_n ≤ ΓΛb}` and `I = {n ∈ [2m₀, n₀] : ΓΛa ≤ t_n ∧ ΓΛt_n ≤ b}`. -/
theorem pass_block {x lam Λ a b B ε : ℝ} {m0 n0 : ℕ} {E : Set ℕ}
    (hx : 0 < x) (hlam : 0 ≤ lam) (hm0 : 1 ≤ m0)
    (hΛ : 4 / 3 * ((2 : ℝ) ^ (lam + 1)) ^ 2 ≤ Λ) (hm : Λ * ((2 : ℝ) ^ (lam + 1)) ^ 2 < (4 / 3 : ℝ) ^ m0)
    (ha4 : (4 : ℝ) ^ n0 ≤ a) (h2m : (2 : ℝ) ^ (lam + 1) * Λ * ((4 / 3 : ℝ) ^ (2 * m0) * x) < a)
    (hb : (2 : ℝ) ^ (lam + 1) * b ≤ (4 / 3 : ℝ) ^ n0 * x) (hab : a ≤ b)
    (hMlo : 2 * 3 ^ n0 ≤ (4 / 3 : ℝ) ^ m0 * x / Λ)
    (hB : ∀ k ≤ n0, ∀ X, cfun x m0 Λ E k X ≤ B)
    (hε : ∀ k (h : m0 ≤ k), k ≤ n0 → B * (Pr k (DevEv lam) + osc h (glaw k fun _ => True)) ≤ ε) :
    (((Icc (2 * m0) n0).filter fun n => (2 : ℝ) ^ (lam + 1) * Λ * a ≤ (4 / 3 : ℝ) ^ n * x ∧
        (2 : ℝ) ^ (lam + 1) * Λ * ((4 / 3 : ℝ) ^ n * x) ≤ b).card : ℝ) *
        ((∑ N ∈ oddSet a b, 1 / (N : ℝ))⁻¹ * (Zval x m0 Λ E - ε) - Plog a b (fun N => DevEv lam (vvec n0 N))) ≤
        Plog a b (fun N => Pass x N ∈ E) ∧
      Plog a b (fun N => Pass x N ∈ E) ≤
        (((Icc (2 * m0) n0).filter fun n => a ≤ (2 : ℝ) ^ (lam + 1) * Λ * ((4 / 3 : ℝ) ^ n * x) ∧
          (4 / 3 : ℝ) ^ n * x ≤ (2 : ℝ) ^ (lam + 1) * Λ * b).card : ℝ) *
          ((1 + 2 * 3 ^ n0 * Λ / ((4 / 3 : ℝ) ^ m0 * x)) * (∑ N ∈ oddSet a b, 1 / (N : ℝ))⁻¹ * (Zval x m0 Λ E + ε)) +
          Plog a b (fun N => DevEv lam (vvec n0 N)) := by
  set Γ := (2 : ℝ) ^ (lam + 1) with hΓ
  have hΓ1 : 1 ≤ Γ := Real.one_le_rpow (by norm_num) (by linarith)
  have hΛ1 : 1 ≤ Λ := by nlinarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΓΛ : 1 ≤ Γ * Λ := by nlinarith
  have ha : Γ * ((4 / 3 : ℝ) ^ m0 * x) < a := by
    have : (4 / 3 : ℝ) ^ m0 ≤ (4 / 3 : ℝ) ^ (2 * m0) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h0 : 0 < Γ * ((4 / 3 : ℝ) ^ m0 * x) := by positivity
    calc Γ * ((4 / 3 : ℝ) ^ m0 * x) ≤ Γ * Λ * ((4 / 3 : ℝ) ^ m0 * x) := by nlinarith
      _ ≤ Γ * Λ * ((4 / 3 : ℝ) ^ (2 * m0) * x) := by gcongr
      _ < a := h2m
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha4
  have hb0 : 0 ≤ b := ha0.le.trans hab
  refine pass_assembly _ _ hx hlam hm0 hΛ hm ha4 ha hb hab hMlo (fun n hn => (mem_filter.mp hn).1)
    (fun n hn => ?_) (fun n hn hnR N hN hd hin => ?_) (fun n hn v hv M hM _ => ?_) hB hε
  · obtain ⟨h1, h2, h3⟩ := mem_filter.mp hn
    rw [mem_filter]
    refine ⟨h1, ?_, ?_⟩
    · have ht : 0 < (4 / 3 : ℝ) ^ n * x := by positivity
      have e1 : a ≤ Γ * Λ * a := by nlinarith
      have e2 : (4 / 3 : ℝ) ^ n * x ≤ Γ * Λ * ((4 / 3 : ℝ) ^ n * x) := by nlinarith
      linarith
    · have ht : 0 < (4 / 3 : ℝ) ^ n * x := by positivity
      have e2 : (4 / 3 : ℝ) ^ n * x ≤ Γ * Λ * ((4 / 3 : ℝ) ^ n * x) := by nlinarith
      have e3 : b ≤ Γ * Λ * b := by nlinarith
      linarith
  · obtain ⟨hodd, haN, hNb⟩ := (mem_oddSet hb0).mp hN
    have hn' := mem_Icc.mp hn
    obtain ⟨w1, w2⟩ := window_location hodd hlam hd (ha4.trans haN) hn'.1 hn'.2 hin hΛ0
    have hR1 : a ≤ Γ * Λ * ((4 / 3 : ℝ) ^ n * x) := haN.trans w1
    have hR2 : (4 / 3 : ℝ) ^ n * x ≤ Γ * Λ * b := w2.trans (by gcongr)
    by_cases h2 : 2 * m0 ≤ n
    · refine hnR (mem_filter.mpr ⟨mem_Icc.mpr ⟨h2, hn'.2⟩, hR1, hR2⟩)
    · have : (4 / 3 : ℝ) ^ n ≤ (4 / 3 : ℝ) ^ (2 * m0) := pow_le_pow_right₀ (by norm_num) (by omega)
      have : Γ * Λ * ((4 / 3 : ℝ) ^ n * x) ≤ Γ * Λ * ((4 / 3 : ℝ) ^ (2 * m0) * x) := by gcongr
      linarith
  · obtain ⟨hn1, hI1, hI2⟩ := mem_filter.mp hn
    have hn' := mem_Icc.mp hn1
    have hM2 : 2 * (3 : ℝ) ^ (n - m0) ≤ M := by
      have h3 : (3 : ℝ) ^ (n - m0) ≤ 3 ^ n0 := pow_le_pow_right₀ (by norm_num) (by omega)
      have hlo := hM.2.2.2.1
      have : (4 / 3 : ℝ) ^ m0 * x / Λ ≤ M := by
        rw [div_le_iff₀ (by linarith)]; linarith [mul_comm Λ (M : ℝ)]
      linarith
    refine preimage_window hlam hx (by omega) hI1 hI2 hv hM hM2

/-- A finite set of naturals inside the real interval `[p, q]` (with `p ≤ q`) has at most `q − p + 1` elements. -/
theorem card_le_of_mem_Icc_real (S : Finset ℕ) {p q : ℝ} (hpq : p ≤ q) (h : ∀ n ∈ S, p ≤ n ∧ (n : ℝ) ≤ q) :
    (S.card : ℝ) ≤ q - p + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero]; linarith
  have hsub : S ⊆ Icc (S.min' hne) (S.max' hne) := fun n hn => mem_Icc.mpr ⟨S.min'_le n hn, S.le_max' n hn⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have h1 := (h _ (S.min'_mem hne)).1
  have h2 := (h _ (S.max'_mem hne)).2
  have hle : S.min' hne ≤ S.max' hne := S.min'_le _ (S.max'_mem hne)
  have : (S.card : ℝ) ≤ ((S.max' hne + 1 - S.min' hne : ℕ) : ℝ) := by exact_mod_cast hc
  rw [Nat.cast_sub (by omega)] at this
  push_cast at this
  linarith

/-- The naturals of `[lo, hi]` lying in a real interval `[p, q] ⊆ [lo, hi]` number at least `q − p − 1`. -/
theorem card_ge_of_Icc_real {lo hi : ℕ} {p q : ℝ} (hp : (lo : ℝ) ≤ p) (hq : q ≤ hi) :
    q - p - 1 ≤ (((Icc lo hi).filter fun n : ℕ => p ≤ n ∧ (n : ℝ) ≤ q).card : ℝ) := by
  classical
  have hp0 : 0 ≤ p := le_trans (Nat.cast_nonneg _) hp
  rcases lt_or_ge q 0 with hq0 | hq0
  · have : (0 : ℝ) ≤ _ := Nat.cast_nonneg (((Icc lo hi).filter fun n : ℕ => p ≤ n ∧ (n : ℝ) ≤ q).card)
    linarith
  have hsub : Icc ⌈p⌉₊ ⌊q⌋₊ ⊆ (Icc lo hi).filter fun n : ℕ => p ≤ n ∧ (n : ℝ) ≤ q := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Icc.mp hn
    have e1 : p ≤ n := (Nat.ceil_le.mp h1)
    have e2 : (n : ℝ) ≤ q := (Nat.le_floor_iff hq0).mp h2
    rw [mem_filter, mem_Icc]
    refine ⟨⟨?_, ?_⟩, e1, e2⟩
    · have : (lo : ℝ) ≤ n := hp.trans e1
      exact_mod_cast this
    · have : (n : ℝ) ≤ hi := e2.trans hq
      exact_mod_cast this
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hcR : ((⌊q⌋₊ + 1 - ⌈p⌉₊ : ℕ) : ℝ) ≤
      (((Icc lo hi).filter fun n : ℕ => p ≤ n ∧ (n : ℝ) ≤ q).card : ℝ) := by exact_mod_cast hc
  have hfl : q - 1 < ⌊q⌋₊ := by have := Nat.lt_floor_add_one q; linarith
  have hce : (⌈p⌉₊ : ℝ) < p + 1 := Nat.ceil_lt_add_one hp0
  rcases le_or_gt ⌈p⌉₊ (⌊q⌋₊ + 1) with hle | hgt
  · rw [Nat.cast_sub hle] at hcR
    push_cast at hcR
    linarith
  · have : (⌊q⌋₊ : ℝ) + 1 < ⌈p⌉₊ := by exact_mod_cast hgt
    have : (0 : ℝ) ≤ _ := Nat.cast_nonneg (((Icc lo hi).filter fun n : ℕ => p ≤ n ∧ (n : ℝ) ≤ q).card)
    linarith

/-- `A ≤ (4/3)^n x` and `log(A/x)/log(4/3) ≤ n` are equivalent for `A, x > 0` (`First.le_pow43_iff`, by monotonicity of the logarithm). -/
theorem le_pow43_iff {A x : ℝ} (hA : 0 < A) (hx : 0 < x) (n : ℕ) :
    A ≤ (4 / 3 : ℝ) ^ n * x ↔ Real.log (A / x) / Real.log (4 / 3) ≤ n := by
  have hl : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hl, ← Real.log_pow, Real.log_le_log_iff (by positivity) (by positivity), div_le_iff₀ hx]

/-- `(4/3)^n x ≤ B` and `n ≤ log(B/x)/log(4/3)` are equivalent for `B, x > 0` (`First.pow43_le_iff`, by monotonicity of the logarithm). -/
theorem pow43_le_iff {B x : ℝ} (hB : 0 < B) (hx : 0 < x) (n : ℕ) :
    (4 / 3 : ℝ) ^ n * x ≤ B ↔ (n : ℝ) ≤ Real.log (B / x) / Real.log (4 / 3) := by
  have hl : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl, ← Real.log_pow, Real.log_le_log_iff (by positivity) (by positivity), le_div_iff₀ hx]

/-! ## (1.20): normaliser, step counts, and the approximation `P ≈ κZ` (`SESSION 583`) -/

/-- **The normaliser of a block**: `|Σ_{odd N ∈ [a,b]} 1/N − log(b/a)/2| ≤ 1/a` for `2 ≤ a`, `a + 2 ≤ b`. -/
theorem oddSet_mass_near {a b : ℝ} (ha : 2 ≤ a) (hab : a + 2 ≤ b) :
    |∑ N ∈ oddSet a b, 1 / (N : ℝ) - Real.log (b / a) / 2| ≤ 1 / a := by
  have h := class_sum_bounds (M := 2) (c := 1) (by norm_num) (by norm_num) (by norm_num)
    (a := a) (b := b) (by norm_num; linarith) (by norm_num; linarith)
  have hb0 : 0 ≤ b := by linarith
  have e : (oddSet a b).filter (fun N => N % 2 = 1) = oddSet a b :=
    filter_true_of_mem fun N hN => ((mem_oddSet hb0).mp hN).1
  rw [e] at h
  norm_num at h ⊢
  refine h

/-- The passage steps whose `(4/3)^n x` lies inside the block up to the factor `G ≥ 1` number at least
`(log(b/a) − 2 log G)/log(4/3) − 1`, when that real range of steps lies in `[lo, hi]`. -/
theorem card_inner_ge {x G a b : ℝ} {lo hi : ℕ} (hx : 0 < x) (hG : 0 < G) (ha : 0 < a) (hb : 0 < b)
    (hlo : (lo : ℝ) ≤ Real.log (G * a / x) / Real.log (4 / 3))
    (hhi : Real.log (b / G / x) / Real.log (4 / 3) ≤ hi) :
    (Real.log (b / a) - 2 * Real.log G) / Real.log (4 / 3) - 1 ≤
      (((Icc lo hi).filter fun n : ℕ => G * a ≤ (4 / 3 : ℝ) ^ n * x ∧ G * ((4 / 3 : ℝ) ^ n * x) ≤ b).card : ℝ) := by
  classical
  have hL : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have e : ((Icc lo hi).filter fun n : ℕ => G * a ≤ (4 / 3 : ℝ) ^ n * x ∧ G * ((4 / 3 : ℝ) ^ n * x) ≤ b) =
      (Icc lo hi).filter fun n : ℕ => Real.log (G * a / x) / Real.log (4 / 3) ≤ n ∧
        (n : ℝ) ≤ Real.log (b / G / x) / Real.log (4 / 3) := by
    refine filter_congr fun n _ => ?_
    rw [le_pow43_iff (by positivity) hx, ← pow43_le_iff (by positivity) hx, le_div_iff₀ hG, mul_comm ((4 / 3 : ℝ) ^ n * x) G]
  rw [e]
  refine le_trans (le_of_eq ?_) (card_ge_of_Icc_real hlo hhi)
  rw [Real.log_div (by positivity) hx.ne', Real.log_div (by positivity) hx.ne', Real.log_div hb.ne' hG.ne',
    Real.log_mul hG.ne' ha.ne', Real.log_div hb.ne' ha.ne']
  field_simp
  ring

/-- The passage steps whose `(4/3)^n x` meets the block up to the factor `G ≥ 1` number at most
`(log(b/a) + 2 log G)/log(4/3) + 1`. -/
theorem card_outer_le {x G a b : ℝ} (S : Finset ℕ) (hx : 0 < x) (hG : 1 ≤ G) (ha : 0 < a) (hab : a ≤ b) :
    ((S.filter fun n : ℕ => a ≤ G * ((4 / 3 : ℝ) ^ n * x) ∧ (4 / 3 : ℝ) ^ n * x ≤ G * b).card : ℝ) ≤
      (Real.log (b / a) + 2 * Real.log G) / Real.log (4 / 3) + 1 := by
  have hL : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hG0 : 0 < G := by linarith
  have hb : 0 < b := by linarith
  set p := Real.log (a / G / x) / Real.log (4 / 3)
  set q := Real.log (G * b / x) / Real.log (4 / 3)
  have hpq : p ≤ q := by
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hL.le
    refine div_le_div_of_nonneg_right ?_ hx.le
    calc a / G ≤ a := div_le_self ha.le hG
      _ ≤ b := hab
      _ ≤ G * b := le_mul_of_one_le_left hb.le hG
  have h := card_le_of_mem_Icc_real (S.filter fun n : ℕ => a ≤ G * ((4 / 3 : ℝ) ^ n * x) ∧
      (4 / 3 : ℝ) ^ n * x ≤ G * b) hpq fun n hn => by
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hn
    refine ⟨(le_pow43_iff (by positivity) hx n).mp ?_, (pow43_le_iff (by positivity) hx n).mp h2⟩
    rw [div_le_iff₀ hG0, mul_comm]; refine h1
  refine h.trans (le_of_eq ?_)
  simp only [p, q]
  rw [Real.log_div (by positivity) hx.ne', Real.log_div (by positivity) hx.ne', Real.log_div ha.ne' hG0.ne',
    Real.log_mul hG0.ne' hb.ne', Real.log_div hb.ne' ha.ne']
  field_simp
  ring

/-- **From the sandwich to an approximation**: if `0 ≤ P`, `#I ≤ #R ≤ Rmax`, `|#I − κW|, |#R − κW| ≤ D`, `0 ≤ Z ≤ B`, and
`#I(W^{−1}(Z − ε) − Pd) ≤ P ≤ #R(1 + δ)W^{−1}(Z + ε) + Pd`, then
`|P − κZ| ≤ κ(ε + δ(B + ε)) + D(1 + δ)(B + ε)/W + (1 + Rmax)Pd`. -/
theorem approx_of_sandwich {P κ W Z B ε δ Pd D cI cR Rmax : ℝ} (hP : 0 ≤ P) (hκ : 0 ≤ κ) (hW : 0 < W)
    (hZ : 0 ≤ Z) (hZB : Z ≤ B) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hPd : 0 ≤ Pd) (hcI : 0 ≤ cI) (hIR : cI ≤ cR)
    (hR : cR ≤ Rmax) (hDI : |cI - κ * W| ≤ D) (hDR : |cR - κ * W| ≤ D)
    (hlow : cI * (W⁻¹ * (Z - ε) - Pd) ≤ P) (hup : P ≤ cR * ((1 + δ) * W⁻¹ * (Z + ε)) + Pd) :
    |P - κ * Z| ≤ κ * (ε + δ * (B + ε)) + D * (1 + δ) * (B + ε) / W + (1 + Rmax) * Pd := by
  have hDI' := abs_le.mp hDI
  have hDR' := abs_le.mp hDR
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hDI
  have hWi : 0 < W⁻¹ := inv_pos.mpr hW
  have hRP : 0 ≤ Rmax * Pd := mul_nonneg (hcI.trans (hIR.trans hR)) hPd
  have hBε : 0 ≤ B + ε := by linarith
  rw [abs_le]
  constructor
  · -- lower side
    have hIPd : cI * Pd ≤ Rmax * Pd := mul_le_mul_of_nonneg_right (hIR.trans hR) hPd
    rcases le_or_gt ε Z with hZε | hZε
    · have h1 : (κ * W - D) * (W⁻¹ * (Z - ε)) ≤ cI * (W⁻¹ * (Z - ε)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hWi.le (by linarith))
      have h2 : (κ * W - D) * (W⁻¹ * (Z - ε)) = κ * (Z - ε) - D * (Z - ε) / W := by
        field_simp
      have h3 : D * (Z - ε) / W ≤ D * (1 + δ) * (B + ε) / W := by
        refine div_le_div_of_nonneg_right ?_ hW.le
        have : Z - ε ≤ (1 + δ) * (B + ε) := by nlinarith
        calc D * (Z - ε) ≤ D * ((1 + δ) * (B + ε)) := mul_le_mul_of_nonneg_left this hD0
          _ = D * (1 + δ) * (B + ε) := by ring
      have h4 : 0 ≤ κ * (δ * (B + ε)) := mul_nonneg hκ (mul_nonneg hδ hBε)
      nlinarith
    · have h4 : 0 ≤ κ * (δ * (B + ε)) := mul_nonneg hκ (mul_nonneg hδ hBε)
      have h5 : 0 ≤ D * (1 + δ) * (B + ε) / W := by positivity
      have h6 : κ * Z ≤ κ * ε := mul_le_mul_of_nonneg_left hZε.le hκ
      nlinarith
  · -- upper side
    have hZε : 0 ≤ (1 + δ) * W⁻¹ * (Z + ε) := by positivity
    have h1 : cR * ((1 + δ) * W⁻¹ * (Z + ε)) ≤ (κ * W + D) * ((1 + δ) * W⁻¹ * (Z + ε)) :=
      mul_le_mul_of_nonneg_right (by linarith) hZε
    have h2 : (κ * W + D) * ((1 + δ) * W⁻¹ * (Z + ε)) = κ * (1 + δ) * (Z + ε) + D * (1 + δ) * (Z + ε) / W := by
      field_simp
    have h3 : D * (1 + δ) * (Z + ε) / W ≤ D * (1 + δ) * (B + ε) / W := by
      refine div_le_div_of_nonneg_right ?_ hW.le
      refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : κ * (1 + δ) * (Z + ε) ≤ κ * Z + κ * (ε + δ * (B + ε)) := by
      have : δ * (Z + ε) ≤ δ * (B + ε) := mul_le_mul_of_nonneg_left (by linarith) hδ
      nlinarith
    have h5 : Pd ≤ (1 + Rmax) * Pd := by nlinarith
    linarith

/-! ## (1.20): one block of Prop 5.2 as `|P − κZ| ≤ err` (`SESSION 584`) -/

theorem Zval_nonneg (x : ℝ) (m0 : ℕ) (Λ : ℝ) (E : Set ℕ) : 0 ≤ Zval x m0 Λ E := by
  unfold Zval
  refine sum_nonneg fun M _ => div_nonneg (mul_nonneg (by positivity) (glaw_nonneg _ _ _)) (Nat.cast_nonneg _)

/-- `Z ≤ B` whenever `c ≤ B` on `ℤ/3^k` for some `k ≥ m₀`: `Z` is an average of `c` (`First.sum_cfun_avgm`). -/
theorem Zval_le {x Λ B : ℝ} {m0 k : ℕ} {E : Set ℕ} (h : m0 ≤ k) (hB0 : 0 ≤ B) (hB : ∀ X, cfun x m0 Λ E k X ≤ B) :
    Zval x m0 Λ E ≤ B := by
  rw [← sum_cfun_avgm h]
  calc ∑ X, cfun x m0 Λ E k X * avgm h (glaw k fun _ => True) X
      ≤ ∑ X, B * |avgm h (glaw k fun _ => True) X| := sum_le_sum fun X _ => by
        calc cfun x m0 Λ E k X * avgm h (glaw k fun _ => True) X
            ≤ cfun x m0 Λ E k X * |avgm h (glaw k fun _ => True) X| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (cfun_nonneg _ _ _ _ _ _)
          _ ≤ B * |avgm h (glaw k fun _ => True) X| := mul_le_mul_of_nonneg_right (hB X) (abs_nonneg _)
    _ = B * ∑ X, |avgm h (glaw k fun _ => True) X| := by rw [mul_sum]
    _ ≤ B * ∑ X, |glaw k (fun _ => True) X| := mul_le_mul_of_nonneg_left (sum_abs_avgm_le h _) hB0
    _ = B * Pr k (fun _ => True) := by
        rw [← sum_glaw]; congr 1; refine sum_congr rfl fun X _ => abs_of_nonneg (glaw_nonneg _ _ _)
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left (Pr_le_one _ _) hB0
    _ = B := mul_one B

open Classical in
/-- **One block of Prop 5.2**: under the size hypotheses of `First.pass_block`, with `G = 2^{λ+1}Λ`, `κ = 2/log(4/3)`,
`δ = 2·3^{n₀}Λ/((4/3)^{m₀}x)`, `D = 2 log G/log(4/3) + 1 + κ/a`, `W₀ = log(b/a)/2 − 1/a > 0` and `2D ≤ κW₀`,
`|P(Pass_x ∈ E) − κZ| ≤ κ(ε + δ(Z₁ + ε)) + D(1 + δ)(Z₁ + ε)/W₀ + (n₀ + 2)P(Dev_{n₀})`, where
`Z₁ = log(4/3) + (log(b/a)/2 + 1/a)P(Dev_{n₀}) + ε` bounds `Z` through the lower half of the sandwich (`P ≤ 1`). -/
theorem pass_block_approx {x lam Λ a b B ε : ℝ} {m0 n0 : ℕ} {E : Set ℕ}
    (hx : 0 < x) (hlam : 0 ≤ lam) (hm0 : 1 ≤ m0)
    (hΛ : 4 / 3 * ((2 : ℝ) ^ (lam + 1)) ^ 2 ≤ Λ) (hm : Λ * ((2 : ℝ) ^ (lam + 1)) ^ 2 < (4 / 3 : ℝ) ^ m0)
    (ha4 : (4 : ℝ) ^ n0 ≤ a) (h2m : (2 : ℝ) ^ (lam + 1) * Λ * ((4 / 3 : ℝ) ^ (2 * m0) * x) < a)
    (hb : (2 : ℝ) ^ (lam + 1) * b ≤ (4 / 3 : ℝ) ^ n0 * x) (ha2 : 2 ≤ a) (hab : a + 2 ≤ b)
    (hMlo : 2 * 3 ^ n0 ≤ (4 / 3 : ℝ) ^ m0 * x / Λ)
    (hlo : ((2 * m0 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (lam + 1) * Λ * a / x) / Real.log (4 / 3))
    (hhi : Real.log (b / ((2 : ℝ) ^ (lam + 1) * Λ) / x) / Real.log (4 / 3) ≤ n0)
    (hW0 : 0 < Real.log (b / a) / 2 - 1 / a)
    (hD2 : 2 * (2 * Real.log ((2 : ℝ) ^ (lam + 1) * Λ) / Real.log (4 / 3) + 1 + 2 / Real.log (4 / 3) / a) ≤
      2 / Real.log (4 / 3) * (Real.log (b / a) / 2 - 1 / a))
    (hB : ∀ k ≤ n0, ∀ X, cfun x m0 Λ E k X ≤ B) (hε0 : 0 ≤ ε)
    (hε : ∀ k (h : m0 ≤ k), k ≤ n0 → B * (Pr k (DevEv lam) + osc h (glaw k fun _ => True)) ≤ ε) :
    |Plog a b (fun N => Pass x N ∈ E) - 2 / Real.log (4 / 3) * Zval x m0 Λ E| ≤
      2 / Real.log (4 / 3) * (ε + 2 * 3 ^ n0 * Λ / ((4 / 3 : ℝ) ^ m0 * x) * (Real.log (4 / 3) + (Real.log (b / a) / 2 + 1 / a) * Plog a b (fun N => DevEv lam (vvec n0 N)) + ε + ε)) +
        (2 * Real.log ((2 : ℝ) ^ (lam + 1) * Λ) / Real.log (4 / 3) + 1 + 2 / Real.log (4 / 3) / a) *
          (1 + 2 * 3 ^ n0 * Λ / ((4 / 3 : ℝ) ^ m0 * x)) * (Real.log (4 / 3) + (Real.log (b / a) / 2 + 1 / a) * Plog a b (fun N => DevEv lam (vvec n0 N)) + ε + ε) / (Real.log (b / a) / 2 - 1 / a) +
        ((n0 : ℝ) + 2) * Plog a b (fun N => DevEv lam (vvec n0 N)) := by
  set G := (2 : ℝ) ^ (lam + 1) * Λ with hG
  set L := Real.log (4 / 3 : ℝ) with hLdef
  set W := ∑ N ∈ oddSet a b, 1 / (N : ℝ) with hWdef
  set W0 := Real.log (b / a) / 2 - 1 / a with hW0def
  set δ := 2 * 3 ^ n0 * Λ / ((4 / 3 : ℝ) ^ m0 * x) with hδdef
  set Pd := Plog a b (fun N => DevEv lam (vvec n0 N)) with hPd
  set D := 2 * Real.log G / L + 1 + 2 / L / a with hD
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hΓ1 : (1 : ℝ) ≤ (2 : ℝ) ^ (lam + 1) := Real.one_le_rpow (by norm_num) (by linarith)
  have hΛ1 : 1 ≤ Λ := by nlinarith
  have hG1 : 1 ≤ G := by nlinarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hWn := abs_le.mp (oddSet_mass_near ha2 hab)
  have hWW0 : W0 ≤ W := by rw [hW0def]; linarith [hWn.1]
  have hW : 0 < W := lt_of_lt_of_le hW0 hWW0
  obtain ⟨hlow, hup⟩ := pass_block (E := E) (B := B) (ε := ε) hx hlam hm0 hΛ hm ha4 h2m hb (by linarith) hMlo hB hε
  set cI : ℕ := ((Icc (2 * m0) n0).filter fun n => (2 : ℝ) ^ (lam + 1) * Λ * a ≤ (4 / 3 : ℝ) ^ n * x ∧
        (2 : ℝ) ^ (lam + 1) * Λ * ((4 / 3 : ℝ) ^ n * x) ≤ b).card with hcI
  set cR : ℕ := ((Icc (2 * m0) n0).filter fun n => a ≤ (2 : ℝ) ^ (lam + 1) * Λ * ((4 / 3 : ℝ) ^ n * x) ∧
          (4 / 3 : ℝ) ^ n * x ≤ (2 : ℝ) ^ (lam + 1) * Λ * b).card with hcR
  have hIge := card_inner_ge (lo := 2 * m0) (hi := n0) hx (by linarith) ha0 hb0 hlo hhi
  have hRle := card_outer_le (Icc (2 * m0) n0) hx hG1 ha0 (by linarith : a ≤ b)
  have hIR : (cI : ℝ) ≤ cR := by
    have : cI ≤ cR := card_le_card fun n hn => by
      obtain ⟨h0, h1, h2⟩ := mem_filter.mp hn
      have ht : 0 < (4 / 3 : ℝ) ^ n * x := by positivity
      refine mem_filter.mpr ⟨h0, ?_, ?_⟩
      · have : a ≤ G * a := le_mul_of_one_le_left ha0.le hG1
        have : (4 / 3 : ℝ) ^ n * x ≤ G * ((4 / 3 : ℝ) ^ n * x) := le_mul_of_one_le_left ht.le hG1
        linarith
      · have : (4 / 3 : ℝ) ^ n * x ≤ G * ((4 / 3 : ℝ) ^ n * x) := le_mul_of_one_le_left ht.le hG1
        have : b ≤ G * b := le_mul_of_one_le_left hb0.le hG1
        linarith
    exact_mod_cast this
  have hRmax : (cR : ℝ) ≤ n0 + 1 := by
    have : cR ≤ n0 + 1 := (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hκW1 : 2 / L * W ≤ Real.log (b / a) / L + 2 / L / a := by
    have := mul_le_mul_of_nonneg_left hWn.2 (by positivity : (0 : ℝ) ≤ 2 / L)
    have e : 2 / L * (Real.log (b / a) / 2 + 1 / a) = Real.log (b / a) / L + 2 / L / a := by field_simp
    linarith
  have hκW2 : Real.log (b / a) / L - 2 / L / a ≤ 2 / L * W := by
    have := mul_le_mul_of_nonneg_left hWn.1 (by positivity : (0 : ℝ) ≤ 2 / L)
    have e : 2 / L * (Real.log (b / a) / 2 - 1 / a) = Real.log (b / a) / L - 2 / L / a := by field_simp
    linarith
  have esplit1 : (Real.log (b / a) - 2 * Real.log G) / L = Real.log (b / a) / L - 2 * Real.log G / L := by ring
  have esplit2 : (Real.log (b / a) + 2 * Real.log G) / L = Real.log (b / a) / L + 2 * Real.log G / L := by ring
  have hDI : |(cI : ℝ) - 2 / L * W| ≤ D := by
    rw [abs_le]; constructor <;> linarith
  have hDR : |(cR : ℝ) - 2 / L * W| ≤ D := by
    rw [abs_le]; constructor <;> linarith
  have hδ0 : 0 ≤ δ := by positivity
  have hPd0 : 0 ≤ Pd := Plog_nonneg _ _ _
  have hZB : Zval x m0 Λ E ≤ L + (Real.log (b / a) / 2 + 1 / a) * Pd + ε := by
    have hκW : 2 * D ≤ 2 / L * W := hD2.trans (mul_le_mul_of_nonneg_left hWW0 (by positivity))
    have hcIpos : 2 / L * W / 2 ≤ (cI : ℝ) := by linarith [(abs_le.mp hDI).1]
    have hWt : W * (W⁻¹ * (Zval x m0 Λ E - ε) - Pd) = (Zval x m0 Λ E - ε) - W * Pd := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hW.ne', one_mul]
    have hWtL : W * (W⁻¹ * (Zval x m0 Λ E - ε) - Pd) ≤ L := by
      rcases le_or_gt (W⁻¹ * (Zval x m0 Λ E - ε) - Pd) 0 with h0 | h0
      · have := mul_nonpos_of_nonneg_of_nonpos hW.le h0
        linarith
      · have h1 : 2 / L * W / 2 * (W⁻¹ * (Zval x m0 Λ E - ε) - Pd) ≤ 1 :=
          (mul_le_mul_of_nonneg_right hcIpos h0.le).trans (hlow.trans (Plog_le_one _ _ _))
        have e : 2 / L * W / 2 * (W⁻¹ * (Zval x m0 Λ E - ε) - Pd) =
            W * (W⁻¹ * (Zval x m0 Λ E - ε) - Pd) / L := by ring
        rw [e, div_le_one hL] at h1
        refine h1
    have hWPd : W * Pd ≤ (Real.log (b / a) / 2 + 1 / a) * Pd :=
      mul_le_mul_of_nonneg_right (by linarith [hWn.2]) hPd0
    linarith
  have h := approx_of_sandwich (P := Plog a b (fun N => Pass x N ∈ E)) (κ := 2 / L) (Pd := Pd)
    (Plog_nonneg _ _ _) (by positivity) hW (Zval_nonneg _ _ _ _) hZB hε0 hδ0 hPd0 (Nat.cast_nonneg _) hIR hRmax
    hDI hDR hlow hup
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hDI
  have hWdiv : D * (1 + δ) * (L + (Real.log (b / a) / 2 + 1 / a) * Pd + ε + ε) / W ≤ D * (1 + δ) * (L + (Real.log (b / a) / 2 + 1 / a) * Pd + ε + ε) / W0 :=
    div_le_div_of_nonneg_left (by
      have hWup : 0 ≤ Real.log (b / a) / 2 + 1 / a := by
        have : 0 < 1 / a := by positivity
        linarith
      have := mul_nonneg hWup hPd0
      refine mul_nonneg (mul_nonneg hD0 (by linarith)) (by linarith)) hW0 hWW0
  have e2 : (1 + ((n0 : ℝ) + 1)) * Pd = ((n0 : ℝ) + 2) * Pd := by ring
  linarith

/-! ## (1.20): Tao's parameters and the size hypotheses (`SESSION 586`) -/

/-- Tao's deviation scale `λ = log^{3/5} x`. -/
noncomputable def lamP (x : ℝ) : ℝ := Real.log x ^ (3 / 5 : ℝ)

/-- The window width `Λ = 2Γ²`, with `Γ = 2^{λ+1}`. -/
noncomputable def LamP (x : ℝ) : ℝ := 2 * ((2 : ℝ) ^ (lamP x + 1)) ^ 2

/-- Tao's (5.1): `n₀ = ⌊log x/(10 log 2)⌋`. -/
noncomputable def n0P (x : ℝ) : ℕ := ⌊Real.log x / (10 * Real.log 2)⌋₊

/-- Tao's (5.2): `m₀ = ⌊(α − 1) log x/100⌋`. -/
noncomputable def m0P (α x : ℝ) : ℕ := ⌊(α - 1) * Real.log x / 100⌋₊

/-- The size regime for the parameters: `(α − 1) log x ≥ 1000` and `λ + 1 ≤ (α − 1) log x/10⁴`. -/
def TaoBig (α x : ℝ) : Prop := 0 < x ∧ 1000 ≤ (α - 1) * Real.log x ∧ lamP x + 1 ≤ (α - 1) * Real.log x / 10000

theorem log_two_bounds : 69 / 100 < Real.log 2 ∧ Real.log 2 < 7 / 10 := by
  constructor
  · have := Real.log_two_gt_d9; linarith
  · have := Real.log_two_lt_d9; linarith

theorem log43_bounds : 1 / 4 ≤ Real.log (4 / 3 : ℝ) ∧ Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
  constructor
  · have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3); norm_num at this ⊢; linarith
  · have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3); norm_num at this ⊢; linarith

theorem log_three_le : Real.log 3 ≤ 8 / 5 * Real.log 2 := by
  have h : Real.log ((3 : ℝ) ^ 5) ≤ Real.log ((2 : ℝ) ^ 8) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- The numeric facts behind every size hypothesis, in the regime `TaoBig`. -/
theorem taoBig_facts {α β x : ℝ} (hα : 1 < α) (hα3 : α ^ 3 ≤ 201 / 200) (hβ : α ≤ β) (hβα : β * α ≤ α ^ 3)
    (h : TaoBig α x) :
    200000 ≤ Real.log x ∧ (α - 1) * Real.log x ≤ Real.log x / 200 ∧ (α - 1) * Real.log x ≤ (β - 1) * Real.log x ∧
      (β * α - 1) * Real.log x ≤ Real.log x / 200 ∧ 0 ≤ lamP x ∧
      (α - 1) * Real.log x / 100 - 1 < m0P α x ∧ (m0P α x : ℝ) ≤ (α - 1) * Real.log x / 100 ∧
      Real.log x / (10 * Real.log 2) - 1 < n0P x ∧ (n0P x : ℝ) ≤ Real.log x / (10 * Real.log 2) ∧
      (α - 1) * Real.log x ≤ β * (α - 1) * Real.log x := by
  obtain ⟨hx, hs, hl⟩ := h
  have hα1 : α - 1 ≤ 1 / 200 := by nlinarith [sq_nonneg (α - 1)]
  have hu0 : 0 < Real.log x := by
    by_contra hc; push Not at hc; nlinarith
  have hs' : (α - 1) * Real.log x ≤ Real.log x / 200 := by nlinarith
  have hl2 := log_two_bounds
  have hlam0 : 0 ≤ lamP x := Real.rpow_nonneg hu0.le _
  refine ⟨by nlinarith, hs', by nlinarith, ?_, hlam0, ?_, ?_, ?_, ?_, by nlinarith⟩
  · have : β * α - 1 ≤ α ^ 3 - 1 := by linarith
    have : β * α - 1 ≤ 1 / 200 := by linarith
    nlinarith
  · unfold m0P; have := Nat.lt_floor_add_one ((α - 1) * Real.log x / 100); linarith
  · unfold m0P; refine Nat.floor_le (by positivity)
  · unfold n0P; have := Nat.lt_floor_add_one (Real.log x / (10 * Real.log 2)); linarith
  · unfold n0P; refine Nat.floor_le (div_nonneg hu0.le (by linarith))

theorem log_Gam (x : ℝ) : Real.log ((2 : ℝ) ^ (lamP x + 1)) = (lamP x + 1) * Real.log 2 :=
  Real.log_rpow (by norm_num) _

theorem log_LamP (x : ℝ) : Real.log (LamP x) = Real.log 2 + 2 * ((lamP x + 1) * Real.log 2) := by
  unfold LamP
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, log_Gam]; push_cast; ring

theorem log_GLam (x : ℝ) :
    Real.log ((2 : ℝ) ^ (lamP x + 1) * LamP x) = Real.log 2 + 3 * ((lamP x + 1) * Real.log 2) := by
  rw [Real.log_mul (by positivity) (by unfold LamP; positivity), log_Gam, log_LamP]; ring

theorem LamP_pos (x : ℝ) : 0 < LamP x := by unfold LamP; positivity

theorem one_le_GLam {x : ℝ} (h : 0 ≤ lamP x) : 1 ≤ (2 : ℝ) ^ (lamP x + 1) * LamP x := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (lamP x + 1) := Real.one_le_rpow (by norm_num) (by linarith)
  have : (1 : ℝ) ≤ LamP x := by unfold LamP; nlinarith
  nlinarith

section sizes
variable {α β x : ℝ} (hα : 1 < α) (hα3 : α ^ 3 ≤ 201 / 200) (hβ : α ≤ β) (hβα : β * α ≤ α ^ 3) (h : TaoBig α x)
include hα hα3 hβ hβα h

theorem sz_m0 : 1 ≤ m0P α x := by
  obtain ⟨-, hs, -⟩ := id h
  have := (taoBig_facts hα hα3 hβ hβα h).2.2.2.2.2.1
  have : (0 : ℝ) < m0P α x := by linarith
  exact_mod_cast this

theorem sz_hm : LamP x * ((2 : ℝ) ^ (lamP x + 1)) ^ 2 < (4 / 3 : ℝ) ^ m0P α x := by
  obtain ⟨hx, hs, hl⟩ := id h
  obtain ⟨-, -, -, -, hlam0, hm0, -⟩ := taoBig_facts hα hα3 hβ hβα h
  obtain ⟨-, hl2⟩ := log_two_bounds
  obtain ⟨hL, -⟩ := log43_bounds
  rw [← Real.log_lt_log_iff (by unfold LamP; positivity) (by positivity), Real.log_mul (LamP_pos x).ne'
    (by positivity), Real.log_pow, Real.log_pow, log_LamP, log_Gam]
  push_cast
  have e1 : (lamP x + 1) * Real.log 2 ≤ (α - 1) * Real.log x / 10000 * (7 / 10) :=
    mul_le_mul hl hl2.le (Real.log_nonneg (by norm_num)) (by positivity)
  have e2 : ((α - 1) * Real.log x / 100 - 1) * (1 / 4) ≤ (m0P α x : ℝ) * Real.log (4 / 3) := by
    have : 0 ≤ (m0P α x : ℝ) := Nat.cast_nonneg _
    nlinarith
  nlinarith

theorem sz_ha4 : (4 : ℝ) ^ n0P x ≤ x ^ β := by
  obtain ⟨hx, -, -⟩ := id h
  obtain ⟨hu, -, -, -, -, -, -, -, hn1, -⟩ := taoBig_facts hα hα3 hβ hβα h
  obtain ⟨hl2a, -⟩ := log_two_bounds
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_rpow hx]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [h4]
  have : (n0P x : ℝ) * (2 * Real.log 2) ≤ Real.log x / 5 := by
    have := mul_le_mul_of_nonneg_right hn1 (by linarith : (0 : ℝ) ≤ 2 * Real.log 2)
    have e : Real.log x / (10 * Real.log 2) * (2 * Real.log 2) = Real.log x / 5 := by field_simp; ring
    linarith
  nlinarith

theorem sz_h2m : (2 : ℝ) ^ (lamP x + 1) * LamP x * ((4 / 3 : ℝ) ^ (2 * m0P α x) * x) < x ^ β := by
  obtain ⟨hx, hs, hl⟩ := id h
  obtain ⟨hu, -, hsβ, -, hlam0, -, hm1, -⟩ := taoBig_facts hα hα3 hβ hβα h
  obtain ⟨-, hl2⟩ := log_two_bounds
  obtain ⟨-, hL⟩ := log43_bounds
  rw [← Real.log_lt_log_iff (by unfold LamP; positivity) (by positivity), Real.log_mul (by unfold LamP; positivity)
    (by positivity), log_GLam, Real.log_mul (by positivity) hx.ne', Real.log_pow, Real.log_rpow hx]
  push_cast
  have e1 : (lamP x + 1) * Real.log 2 ≤ (α - 1) * Real.log x / 10000 * (7 / 10) :=
    mul_le_mul hl hl2.le (Real.log_nonneg (by norm_num)) (by positivity)
  have e2 : 2 * (m0P α x : ℝ) * Real.log (4 / 3) ≤ 2 * ((α - 1) * Real.log x / 100) * (1 / 3) := by
    have : 0 ≤ Real.log (4 / 3 : ℝ) := Real.log_nonneg (by norm_num)
    have : 0 ≤ (m0P α x : ℝ) := Nat.cast_nonneg _
    nlinarith
  nlinarith

theorem sz_hb : (2 : ℝ) ^ (lamP x + 1) * x ^ (β * α) ≤ (4 / 3 : ℝ) ^ n0P x * x := by
  obtain ⟨hx, hs, hl⟩ := id h
  obtain ⟨hu, hsu, -, hβu, hlam0, -, -, hn0, -⟩ := taoBig_facts hα hα3 hβ hβα h
  obtain ⟨hl2a, hl2⟩ := log_two_bounds
  obtain ⟨hL, -⟩ := log43_bounds
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    log_Gam, Real.log_rpow hx, Real.log_mul (by positivity) hx.ne', Real.log_pow]
  have e1 : (lamP x + 1) * Real.log 2 ≤ (α - 1) * Real.log x / 10000 * (7 / 10) :=
    mul_le_mul hl hl2.le (Real.log_nonneg (by norm_num)) (by positivity)
  have hn : Real.log x / 7 - 1 ≤ (n0P x : ℝ) := by
    have : Real.log x / 7 ≤ Real.log x / (10 * Real.log 2) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    linarith
  have e2 : (Real.log x / 7 - 1) * (1 / 4) ≤ (n0P x : ℝ) * Real.log (4 / 3) := by
    have : 0 ≤ Real.log x / 7 - 1 := by linarith
    nlinarith
  nlinarith

theorem sz_ha2 : 2 ≤ x ^ β := by
  obtain ⟨hx, -, -⟩ := id h
  obtain ⟨hu, -⟩ := taoBig_facts hα hα3 hβ hβα h
  obtain ⟨-, hl2⟩ := log_two_bounds
  rw [← Real.log_le_log_iff (by norm_num) (by positivity), Real.log_rpow hx]
  nlinarith

theorem sz_hab : x ^ β + 2 ≤ x ^ (β * α) := by
  obtain ⟨hx, hs, -⟩ := id h
  obtain ⟨hu, -, -, -, -, -, -, -, -, hsb⟩ := taoBig_facts hα hα3 hβ hβα h
  have ha2 := sz_ha2 hα hα3 hβ hβα h
  have hsplit : x ^ (β * α) = x ^ β * x ^ (β * (α - 1)) := by
    rw [← Real.rpow_add hx]; ring_nf
  have h2 : 2 ≤ x ^ (β * (α - 1)) := by
    obtain ⟨-, hl2⟩ := log_two_bounds
    rw [← Real.log_le_log_iff (by norm_num) (by positivity), Real.log_rpow hx]
    nlinarith
  rw [hsplit]; nlinarith

theorem sz_hMlo : 2 * 3 ^ n0P x ≤ (4 / 3 : ℝ) ^ m0P α x * x / LamP x := by
  obtain ⟨hx, hs, hl⟩ := id h
  obtain ⟨hu, -, -, -, hlam0, -, -, -, hn1, -⟩ := taoBig_facts hα hα3 hβ hβα h
  obtain ⟨hl2a, hl2⟩ := log_two_bounds
  rw [le_div_iff₀ (LamP_pos x), ← Real.log_le_log_iff (by unfold LamP; positivity) (by positivity),
    Real.log_mul (by positivity) (LamP_pos x).ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    log_LamP, Real.log_mul (by positivity) hx.ne', Real.log_pow]
  have e1 : (lamP x + 1) * Real.log 2 ≤ (α - 1) * Real.log x / 10000 * (7 / 10) :=
    mul_le_mul hl hl2.le (Real.log_nonneg (by norm_num)) (by positivity)
  have e3 : (n0P x : ℝ) * Real.log 3 ≤ 4 * Real.log x / 25 := by
    have h3 := log_three_le
    have : (n0P x : ℝ) * Real.log 3 ≤ Real.log x / (10 * Real.log 2) * (8 / 5 * Real.log 2) :=
      mul_le_mul hn1 h3 (Real.log_nonneg (by norm_num)) (by positivity)
    have e : Real.log x / (10 * Real.log 2) * (8 / 5 * Real.log 2) = 4 * Real.log x / 25 := by field_simp; ring
    linarith
  have e4 : 0 ≤ (m0P α x : ℝ) * Real.log (4 / 3) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  nlinarith

theorem sz_hlo : ((2 * m0P α x : ℕ) : ℝ) ≤
    Real.log ((2 : ℝ) ^ (lamP x + 1) * LamP x * x ^ β / x) / Real.log (4 / 3) := by
  obtain ⟨hx, hs, hl⟩ := id h
  obtain ⟨hu, -, hsβ, -, hlam0, -, hm1, -⟩ := taoBig_facts hα hα3 hβ hβα h
  obtain ⟨-, hL⟩ := log43_bounds
  have hL0 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hL0, Real.log_div (by unfold LamP; positivity) hx.ne', Real.log_mul (by unfold LamP; positivity)
    (by positivity), log_GLam, Real.log_rpow hx]
  push_cast
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e2 : 2 * (m0P α x : ℝ) * Real.log (4 / 3) ≤ 2 * ((α - 1) * Real.log x / 100) * (1 / 3) := by
    have : 0 ≤ (m0P α x : ℝ) := Nat.cast_nonneg _
    nlinarith
  have : 0 ≤ (lamP x + 1) * Real.log 2 := by positivity
  nlinarith

theorem sz_hhi : Real.log (x ^ (β * α) / ((2 : ℝ) ^ (lamP x + 1) * LamP x) / x) / Real.log (4 / 3) ≤ n0P x := by
  obtain ⟨hx, hs, hl⟩ := id h
  obtain ⟨hu, -, -, hβu, hlam0, -, -, hn0, -⟩ := taoBig_facts hα hα3 hβ hβα h
  obtain ⟨hl2a, hl2⟩ := log_two_bounds
  obtain ⟨hL, -⟩ := log43_bounds
  have hL0 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hL0, Real.log_div (by unfold LamP; positivity) hx.ne', Real.log_div (by positivity)
    (by unfold LamP; positivity), log_GLam, Real.log_rpow hx]
  have hn : Real.log x / 7 - 1 ≤ (n0P x : ℝ) := by
    have : Real.log x / 7 ≤ Real.log x / (10 * Real.log 2) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    linarith
  have e2 : (Real.log x / 7 - 1) * (1 / 4) ≤ (n0P x : ℝ) * Real.log (4 / 3) := by
    have : 0 ≤ Real.log x / 7 - 1 := by linarith
    nlinarith
  have : 0 ≤ (lamP x + 1) * Real.log 2 := by positivity
  nlinarith

theorem sz_hW0 : 0 < Real.log (x ^ (β * α) / x ^ β) / 2 - 1 / x ^ β := by
  obtain ⟨hx, hs, -⟩ := id h
  obtain ⟨hu, -, -, -, -, -, -, -, -, hsb⟩ := taoBig_facts hα hα3 hβ hβα h
  have ha2 := sz_ha2 hα hα3 hβ hβα h
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hx, Real.log_rpow hx]
  have : 1 / x ^ β ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ha2
  nlinarith

theorem sz_hD2 : 2 * (2 * Real.log ((2 : ℝ) ^ (lamP x + 1) * LamP x) / Real.log (4 / 3) + 1 +
      2 / Real.log (4 / 3) / x ^ β) ≤ 2 / Real.log (4 / 3) * (Real.log (x ^ (β * α) / x ^ β) / 2 - 1 / x ^ β) := by
  obtain ⟨hx, hs, hl⟩ := id h
  obtain ⟨hu, -, -, -, hlam0, -, -, -, -, hsb⟩ := taoBig_facts hα hα3 hβ hβα h
  obtain ⟨-, hl2⟩ := log_two_bounds
  obtain ⟨hL, hL3⟩ := log43_bounds
  have hL0 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have ha2 := sz_ha2 hα hα3 hβ hβα h
  have hia : 1 / x ^ β ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ha2
  have hia0 : 0 < 1 / x ^ β := by positivity
  rw [log_GLam, Real.log_div (x := x ^ (β * α)) (y := x ^ β) (by positivity) (by positivity), Real.log_rpow hx,
    Real.log_rpow hx]
  have e1 : (lamP x + 1) * Real.log 2 ≤ (α - 1) * Real.log x / 10000 * (7 / 10) :=
    mul_le_mul hl hl2.le (Real.log_nonneg (by norm_num)) (by positivity)
  -- multiply through by `log(4/3) > 0`
  rw [← mul_le_mul_iff_of_pos_left hL0]
  have l1 : Real.log (4 / 3) * (2 * (2 * (Real.log 2 + 3 * ((lamP x + 1) * Real.log 2)) / Real.log (4 / 3) + 1 +
      2 / Real.log (4 / 3) / x ^ β)) =
      4 * (Real.log 2 + 3 * ((lamP x + 1) * Real.log 2)) + 2 * Real.log (4 / 3) + 4 * (1 / x ^ β) := by
    field_simp; ring
  have l2 : Real.log (4 / 3) * (2 / Real.log (4 / 3) * ((β * α * Real.log x - β * Real.log x) / 2 - 1 / x ^ β)) =
      (β * α * Real.log x - β * Real.log x) - 2 * (1 / x ^ β) := by
    field_simp
  rw [l1, l2]
  have hba : β * α * Real.log x - β * Real.log x = β * (α - 1) * Real.log x := by ring
  rw [hba]
  nlinarith

end sizes

/-! ## (1.20): the error terms for Tao's parameters (`SESSION 587`) -/

section errs
variable {α β x : ℝ} (hα : 1 < α) (hα3 : α ^ 3 ≤ 201 / 200) (hβ : α ≤ β) (hβα : β * α ≤ α ^ 3) (h : TaoBig α x)
include hα hα3 hβ hβα h

/-- The sup bound on `c` for Tao's parameters: `c ≤ 1 + 2 log Λ` on `ℤ/3^k` for every `k ≤ n₀`. -/
theorem tao_hB {E : Set ℕ} : ∀ k ≤ n0P x, ∀ X, cfun x (m0P α x) (LamP x) E k X ≤ 1 + 2 * Real.log (LamP x) := by
  intro k hk X
  obtain ⟨hx, -, -⟩ := id h
  have hlam0 := (taoBig_facts hα hα3 hβ hβα h).2.2.2.2.1
  have hΛ1 : 1 ≤ LamP x := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (lamP x + 1) := Real.one_le_rpow (by norm_num) (by linarith)
    unfold LamP; nlinarith
  refine (cfun_le hx hΛ1 X).trans ?_
  have hM := sz_hMlo hα hα3 hβ hβα h
  have h3 : (3 : ℝ) ^ k ≤ 3 ^ n0P x := pow_le_pow_right₀ (by norm_num) hk
  have hu : (0 : ℝ) < (4 / 3 : ℝ) ^ m0P α x * x := by positivity
  have : (3 : ℝ) ^ k * LamP x / ((4 / 3 : ℝ) ^ m0P α x * x) ≤ 1 := by
    rw [div_le_one hu]
    rw [le_div_iff₀ (LamP_pos x)] at hM
    have := mul_le_mul_of_nonneg_right h3 (LamP_pos x).le
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (n0P x)]
  linarith

/-- `λ ≤ 4m₀` in the regime `TaoBig`. -/
theorem tao_lam_le : lamP x ≤ 4 * (m0P α x : ℝ) := by
  obtain ⟨-, hs, hl⟩ := id h
  have hm := (taoBig_facts hα hα3 hβ hβα h).2.2.2.2.2.1
  linarith

end errs

/-- `k·e^{−c/k}` is increasing: `2k e^{−λ²/(32k)} ≤ 2n e^{−λ²/(32n)}` for `1 ≤ k ≤ n`. -/
theorem dev_tail_mono {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (lam : ℝ) :
    2 * (k : ℝ) * Real.exp (-(lam ^ 2 / (32 * k))) ≤ 2 * n * Real.exp (-(lam ^ 2 / (32 * n))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have he : Real.exp (-(lam ^ 2 / (32 * k))) ≤ Real.exp (-(lam ^ 2 / (32 * n))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have := mul_le_mul hkn' he (Real.exp_pos _).le (by linarith)
  linarith

/-- **The error `ε` for Tao's parameters**: with `K` from Prop 1.14 (`A = 1`) and `B = 1 + 2 log Λ`, every `k ∈ [m₀, n₀]`
has `B(P(Dev_k) + Osc_{m₀,k}) ≤ B(2n₀e^{−λ²/(32n₀)} + K/m₀)`. -/
theorem tao_hε : ∃ K : ℝ, 0 ≤ K ∧ ∀ {α β x : ℝ}, 1 < α → α ^ 3 ≤ 201 / 200 → α ≤ β → β * α ≤ α ^ 3 →
    TaoBig α x → ∀ k (hk : m0P α x ≤ k), k ≤ n0P x →
      (1 + 2 * Real.log (LamP x)) * (Pr k (DevEv (lamP x)) + osc hk (glaw k fun _ => True)) ≤
        (1 + 2 * Real.log (LamP x)) * (2 * n0P x * Real.exp (-(lamP x ^ 2 / (32 * n0P x))) + K / m0P α x) := by
  obtain ⟨K, hK⟩ := prop114 1
  have hK0 : 0 ≤ K := by
    have := hK 1 1 le_rfl le_rfl
    refine le_trans (mul_nonneg (by norm_num) (sum_nonneg fun Y _ => abs_nonneg _)) this
  refine ⟨K, hK0, fun {α β x} hα hα3 hβ hβα h k hk hkn => ?_⟩
  have hlam0 := (taoBig_facts hα hα3 hβ hβα h).2.2.2.2.1
  have hm1 := sz_m0 hα hα3 hβ hβα h
  have hΛ1 : 1 ≤ LamP x := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (lamP x + 1) := Real.one_le_rpow (by norm_num) (by linarith)
    unfold LamP; nlinarith
  have hB0 : 0 ≤ 1 + 2 * Real.log (LamP x) := by have := Real.log_nonneg hΛ1; linarith
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hB0
  · have hk1 : 1 ≤ k := le_trans hm1 hk
    have hmk : (m0P α x : ℝ) ≤ k := by exact_mod_cast hk
    have hl4 : lamP x ≤ 4 * (k : ℝ) := by linarith [tao_lam_le hα hα3 hβ hβα h]
    refine (Pr_dev_uniform hlam0 hl4).trans (dev_tail_mono hk1 hkn _)
  · have hm0 : (0 : ℝ) < m0P α x := by exact_mod_cast hm1
    have := hK k (m0P α x) hk hm1
    rw [pow_one] at this
    rw [le_div_iff₀ hm0, mul_comm]; refine this

/-- **`P(Dev_{n₀})` on a block for Tao's parameters**: with `k' = 4n₀`,
`P(Dev_{n₀}) ≤ 2n₀e^{−λ²/(32n₀)} + 2·16^{n₀}/(aW) + 2(16/27)^{n₀}`. -/
theorem tao_Pd {α β x : ℝ} (hα : 1 < α) (hα3 : α ^ 3 ≤ 201 / 200) (hβ : α ≤ β) (hβα : β * α ≤ α ^ 3)
    (h : TaoBig α x) :
    Plog (x ^ β) (x ^ (β * α)) (fun N => DevEv (lamP x) (vvec (n0P x) N)) ≤
      2 * n0P x * Real.exp (-(lamP x ^ 2 / (32 * n0P x))) +
        2 * ((16 : ℝ) ^ n0P x / (x ^ β * ∑ N ∈ oddSet (x ^ β) (x ^ (β * α)), 1 / (N : ℝ))) +
        2 * (16 / 27 : ℝ) ^ n0P x := by
  obtain ⟨hx, hs, hl⟩ := id h
  obtain ⟨hu, -, -, -, hlam0, -, -, hn0, hn1, -⟩ := taoBig_facts hα hα3 hβ hβα h
  obtain ⟨hl2a, hl2⟩ := log_two_bounds
  have hn1' : 1 ≤ n0P x := by
    have : Real.log x / (10 * Real.log 2) - 1 ≥ 1 := by
      rw [ge_iff_le, le_sub_iff_add_le, le_div_iff₀ (by linarith)]; nlinarith
    have : (1 : ℝ) ≤ n0P x := by linarith
    exact_mod_cast this
  have h16 : (2 : ℝ) ^ (4 * n0P x) = 16 ^ n0P x := by rw [pow_mul]; norm_num
  have hpow : (2 : ℝ) ^ (4 * n0P x) ≤ x ^ β := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_rpow hx]
    have : (n0P x : ℝ) * (4 * Real.log 2) ≤ 2 * Real.log x / 5 := by
      have := mul_le_mul_of_nonneg_right hn1 (by linarith : (0 : ℝ) ≤ 4 * Real.log 2)
      have e : Real.log x / (10 * Real.log 2) * (4 * Real.log 2) = 2 * Real.log x / 5 := by field_simp; ring
      linarith
    push_cast
    have hβ1 : 1 ≤ β := by linarith
    nlinarith
  have hb2 : x ^ β + x ^ β ≤ x ^ (β * α) := by
    have hsplit : x ^ (β * α) = x ^ β * x ^ (β * (α - 1)) := by rw [← Real.rpow_add hx]; ring_nf
    have h2 : 2 ≤ x ^ (β * (α - 1)) := by
      rw [← Real.log_le_log_iff (by norm_num) (by positivity), Real.log_rpow hx]
      have := (taoBig_facts hα hα3 hβ hβα h).2.2.2.2.2.2.2.2.2
      nlinarith
    rw [hsplit]; nlinarith [Real.rpow_pos_of_pos hx β]
  have hl4 : lamP x ≤ 4 * (n0P x : ℝ) := by
    have := tao_lam_le hα hα3 hβ hβα h
    have : (m0P α x : ℝ) ≤ n0P x := by
      have hm := (taoBig_facts hα hα3 hβ hβα h).2.2.2.2.2.2.1
      have hsu := (taoBig_facts hα hα3 hβ hβα h).2.1
      have : (α - 1) * Real.log x / 100 ≤ Real.log x / (10 * Real.log 2) - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]; nlinarith
      linarith
    linarith
  have := plog_dev_le (n := n0P x) (k := 4 * n0P x) (by omega) hpow (by linarith) hlam0 hl4
  rw [h16] at this
  have e : (3 : ℝ) ^ n0P x * (2 / 3 : ℝ) ^ (4 * n0P x) = (16 / 27 : ℝ) ^ n0P x := by
    rw [pow_mul, ← mul_pow]; norm_num
  rw [e] at this
  refine this

/-! ## (1.20): one block for Tao's parameters, with an explicit rate (`SESSION 588`) -/

/-- The arithmetic behind `tao_block`. -/
theorem block_arith {κ ε δ Zb D W0 n Pd ℓ s u K : ℝ} (hκ : κ ≤ 8) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 3 * ((ℓ + 2) * (1 / u ^ 2 + 200 * K / s))) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / u) (hZb0 : 0 ≤ Zb) (hZb : Zb ≤ 2)
    (hD0 : 0 ≤ D) (hD : D ≤ 28 * (ℓ + 1)) (hW0 : s / 4 ≤ W0) (hT3 : (n + 2) * Pd ≤ 1 / u) (hs : 0 < s) (hsu : s ≤ u)
    (hℓ : 0 ≤ ℓ) (hK : 0 ≤ K) (hu : 1 ≤ u) :
    κ * (ε + δ * Zb) + D * (1 + δ) * Zb / W0 + (n + 2) * Pd ≤ (600 + 4800 * K) * (ℓ + 2) / s := by
  have hu0 : 0 < u := by linarith
  have hW0p : 0 < W0 := by linarith
  have hδ1 : δ ≤ 1 := hδ.trans (by rw [div_le_one hu0]; linarith)
  set r := (ℓ + 2) / s with hr
  have hr0 : 0 ≤ r := by positivity
  have hinvu : 1 / u ≤ r := by
    rw [hr, div_le_div_iff₀ hu0 hs]; nlinarith
  have hu2 : 1 / u ^ 2 ≤ 1 / u := one_div_le_one_div_of_le hu0 (by nlinarith)
  have hℓu : (ℓ + 2) * (1 / u) ≤ (ℓ + 2) * r := mul_le_mul_of_nonneg_left hinvu (by linarith)
  have h1 : (ℓ + 2) * (1 / u ^ 2) ≤ r := by
    have : (ℓ + 2) * (1 / u ^ 2) ≤ (ℓ + 2) * (1 / u) := mul_le_mul_of_nonneg_left hu2 (by linarith)
    have e : (ℓ + 2) * (1 / u) = (ℓ + 2) / u := by ring
    have : (ℓ + 2) / u ≤ r := by rw [hr]; refine div_le_div_of_nonneg_left (by linarith) hs hsu
    linarith
  have hK2 : (ℓ + 2) * (200 * K / s) = 200 * K * r := by rw [hr]; ring
  have he1 : (ℓ + 2) * (1 / u ^ 2 + 200 * K / s) ≤ r + 200 * K * r := by rw [mul_add, hK2]; linarith
  have T1 : κ * (ε + δ * Zb) ≤ 8 * (3 * (r + 200 * K * r) + 2 * r) := by
    have hδZ : δ * Zb ≤ 1 / u * 2 := mul_le_mul hδ hZb hZb0 (by positivity)
    calc κ * (ε + δ * Zb) ≤ 8 * (ε + δ * Zb) := mul_le_mul_of_nonneg_right hκ (by positivity)
      _ ≤ 8 * (3 * (r + 200 * K * r) + 2 * r) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num); nlinarith
  have T2 : D * (1 + δ) * Zb / W0 ≤ 448 * r := by
    have hnum : D * (1 + δ) * Zb ≤ 28 * (ℓ + 1) * 2 * 2 :=
      mul_le_mul (mul_le_mul hD (by linarith) (by linarith) (by positivity)) hZb hZb0 (by positivity)
    calc D * (1 + δ) * Zb / W0 ≤ 28 * (ℓ + 1) * 2 * 2 / W0 := div_le_div_of_nonneg_right hnum hW0p.le
      _ ≤ 28 * (ℓ + 1) * 2 * 2 / (s / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hW0
      _ = 448 * ((ℓ + 1) / s) := by field_simp; ring
      _ ≤ 448 * r := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [hr]; refine div_le_div_of_nonneg_right (by linarith) hs.le
  have e : (600 + 4800 * K) * (ℓ + 2) / s = (600 + 4800 * K) * r := by rw [hr]; ring
  rw [e]
  have : 0 ≤ K * r := mul_nonneg hK hr0
  nlinarith

/-- **One block for Tao's parameters**: there is an absolute `K ≥ 0` (from Prop 1.14) such that, in the regime `TaoBig α x`
plus four smallness conditions, each block `[x^β, x^{βα}]` has
`|P(Pass_x ∈ E) − κZ| ≤ (600 + 4800K)(λ + 2)/((α − 1) log x)`, with `Z` independent of the block. -/
theorem tao_block : ∃ K : ℝ, 0 ≤ K ∧ ∀ {α β x : ℝ}, 1 < α → α ^ 3 ≤ 201 / 200 → α ≤ β → β * α ≤ α ^ 3 →
    TaoBig α x →
    2 * (n0P x : ℝ) * Real.exp (-(lamP x ^ 2 / (32 * n0P x))) ≤ 1 / (3 * Real.log x ^ 2) →
    2 * (16 : ℝ) ^ n0P x / x + 2 * (16 / 27 : ℝ) ^ n0P x ≤ 1 / (3 * Real.log x ^ 2) →
    2 * 3 ^ n0P x * LamP x / ((4 / 3 : ℝ) ^ m0P α x * x) ≤ 1 / Real.log x →
    (lamP x + 2) * (1 / Real.log x ^ 2 + 200 * K / ((α - 1) * Real.log x)) ≤ 1 / 9 →
    ∀ E : Set ℕ, |Plog (x ^ β) (x ^ (β * α)) (fun N => Pass x N ∈ E) -
      2 / Real.log (4 / 3) * Zval x (m0P α x) (LamP x) E| ≤
      (600 + 4800 * K) * (lamP x + 2) / ((α - 1) * Real.log x) := by
  obtain ⟨K, hK0, hKε⟩ := tao_hε
  refine ⟨K, hK0, fun {α β x} hα hα3 hβ hβα h hR2 hR3 hR4 hR5 E => ?_⟩
  obtain ⟨hx, hs, hl⟩ := id h
  obtain ⟨hu, hsu, hsβ, hβu, hlam0, hm0, hm1, hn0, hn1, hsb⟩ := taoBig_facts hα hα3 hβ hβα h
  obtain ⟨hl2a, hl2⟩ := log_two_bounds
  obtain ⟨hL4, hL3⟩ := log43_bounds
  set u := Real.log x with hudef
  set s := (α - 1) * u with hsdef
  set ℓ := lamP x with hℓ
  set L := Real.log (4 / 3 : ℝ) with hLdef
  have hL0 : 0 < L := by linarith
  have hu0 : 0 < u := by linarith
  have hs0 : 0 < s := by linarith
  have hsu' : s ≤ u := by linarith
  have hΛ1 : 1 ≤ LamP x := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := Real.one_le_rpow (by norm_num) (by linarith)
    have := one_le_pow₀ (n := 2) h1
    unfold LamP; linarith
  set B := 1 + 2 * Real.log (LamP x) with hBdef
  set e := 2 * (n0P x : ℝ) * Real.exp (-(ℓ ^ 2 / (32 * n0P x))) with hedef
  have he0 : 0 ≤ e := by positivity
  have hm1' : (0 : ℝ) < m0P α x := by exact_mod_cast sz_m0 hα hα3 hβ hβα h
  set ε := B * (e + K / m0P α x) with hεdef
  have hB0 : 1 ≤ B := by have := Real.log_nonneg hΛ1; linarith
  have hBle : B ≤ 3 * (ℓ + 2) := by
    rw [hBdef, log_LamP]
    have : (ℓ + 1) * Real.log 2 ≤ (ℓ + 1) * (7 / 10) := mul_le_mul_of_nonneg_left hl2.le (by linarith)
    linarith
  have hKm : K / m0P α x ≤ 200 * K / s := by
    have : s / 200 ≤ (m0P α x : ℝ) := by linarith
    rw [show 200 * K / s = K / (s / 200) by field_simp]
    refine div_le_div_of_nonneg_left hK0 (by positivity) this
  set e1 := (ℓ + 2) * (1 / u ^ 2 + 200 * K / s) with he1
  have hε0 : 0 ≤ ε := by positivity
  have hεle : ε ≤ 3 * e1 := by
    have h1 : e + K / m0P α x ≤ 1 / u ^ 2 + 200 * K / s := by
      have : 1 / (3 * u ^ 2) ≤ 1 / u ^ 2 := one_div_le_one_div_of_le (by positivity) (by have := sq_nonneg u; linarith)
      linarith
    calc ε ≤ 3 * (ℓ + 2) * (e + K / m0P α x) := mul_le_mul_of_nonneg_right hBle (by positivity)
      _ ≤ 3 * (ℓ + 2) * (1 / u ^ 2 + 200 * K / s) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 3 * e1 := by rw [he1]; ring
  have hε3 : ε ≤ 1 / 3 := by linarith
  -- the block
  have ha2 := sz_ha2 hα hα3 hβ hβα h
  have hlogba : Real.log (x ^ (β * α) / x ^ β) = β * (α - 1) * u := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hx, Real.log_rpow hx]; ring
  have hia : 1 / x ^ β ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ha2
  have hia0 : 0 < 1 / x ^ β := by positivity
  set W0 := Real.log (x ^ (β * α) / x ^ β) / 2 - 1 / x ^ β with hW0def
  have hW0 : s / 4 ≤ W0 := by rw [hW0def, hlogba]; linarith
  -- `P(Dev)`
  have hPd := tao_Pd hα hα3 hβ hβα h
  set Pd := Plog (x ^ β) (x ^ (β * α)) (fun N => DevEv ℓ (vvec (n0P x) N)) with hPddef
  have hPd0 : 0 ≤ Pd := Plog_nonneg _ _ _
  have hWn := abs_le.mp (oddSet_mass_near ha2 (sz_hab hα hα3 hβ hβα h))
  set W := ∑ N ∈ oddSet (x ^ β) (x ^ (β * α)), 1 / (N : ℝ) with hWdef
  have hW1 : 1 ≤ W := by
    have : W0 ≤ W := by rw [hW0def]; linarith [hWn.1]
    linarith
  have hxβ : x ≤ x ^ β := by
    have hx1 : 1 ≤ x := by
      by_contra hc; push Not at hc
      have := Real.log_nonpos hx.le hc.le; linarith
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ β := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h16 : (16 : ℝ) ^ n0P x / (x ^ β * W) ≤ (16 : ℝ) ^ n0P x / x := by
    refine div_le_div_of_nonneg_left (by positivity) hx ?_
    calc x ≤ x ^ β := hxβ
      _ ≤ x ^ β * W := le_mul_of_one_le_right (by positivity) hW1
  have hPdle : Pd ≤ 2 / (3 * u ^ 2) := by
    have : Pd ≤ e + 2 * ((16 : ℝ) ^ n0P x / x) + 2 * (16 / 27 : ℝ) ^ n0P x := by linarith
    have e2 : 2 / (3 * u ^ 2) = 1 / (3 * u ^ 2) + 1 / (3 * u ^ 2) := by ring
    rw [e2]
    have : 2 * ((16 : ℝ) ^ n0P x / x) = 2 * (16 : ℝ) ^ n0P x / x := by ring
    linarith
  have hWup : Real.log (x ^ (β * α) / x ^ β) / 2 + 1 / x ^ β ≤ u := by
    rw [hlogba]
    have e : β * (α - 1) * u = (β * α - 1) * u - (β - 1) * u := by ring
    have : 0 ≤ (β - 1) * u := mul_nonneg (by linarith) hu0.le
    linarith
  have hWupPd : (Real.log (x ^ (β * α) / x ^ β) / 2 + 1 / x ^ β) * Pd ≤ 1 / 3 := by
    calc (Real.log (x ^ (β * α) / x ^ β) / 2 + 1 / x ^ β) * Pd ≤ u * (2 / (3 * u ^ 2)) :=
          mul_le_mul hWup hPdle hPd0 hu0.le
      _ = 2 / (3 * u) := by field_simp
      _ ≤ 1 / 3 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set Zb := L + (Real.log (x ^ (β * α) / x ^ β) / 2 + 1 / x ^ β) * Pd + ε + ε with hZbdef
  have hZb0 : 0 ≤ Zb := by
    have : 0 ≤ (Real.log (x ^ (β * α) / x ^ β) / 2 + 1 / x ^ β) * Pd := mul_nonneg (by rw [hlogba]; linarith) hPd0
    linarith
  have hZb : Zb ≤ 2 := by linarith
  -- `δ`, `D`
  set δ := 2 * 3 ^ n0P x * LamP x / ((4 / 3 : ℝ) ^ m0P α x * x) with hδdef
  have hδ0 : 0 ≤ δ := by have := LamP_pos x; positivity
  have hδ1 : δ ≤ 1 / u := hR4
  have hδ1' : δ ≤ 1 := hδ1.trans (by rw [div_le_one hu0]; linarith)
  set D := 2 * Real.log ((2 : ℝ) ^ (ℓ + 1) * LamP x) / L + 1 + 2 / L / x ^ β with hDdef
  have hlG0 : 0 ≤ Real.log ((2 : ℝ) ^ (ℓ + 1) * LamP x) := Real.log_nonneg (one_le_GLam hlam0)
  have hκ : 2 / L ≤ 8 := by rw [div_le_iff₀ hL0]; linarith
  have hκ0 : 0 ≤ 2 / L := by positivity
  have hD0 : 0 ≤ D := by positivity
  have hD : D ≤ 28 * (ℓ + 1) := by
    have h1 : 2 * Real.log ((2 : ℝ) ^ (ℓ + 1) * LamP x) / L ≤ 8 * Real.log ((2 : ℝ) ^ (ℓ + 1) * LamP x) := by
      rw [div_le_iff₀ hL0]
      have := mul_le_mul_of_nonneg_left hL4 hlG0
      linarith
    have h2 : Real.log ((2 : ℝ) ^ (ℓ + 1) * LamP x) ≤ 7 / 10 + 3 * ((ℓ + 1) * (7 / 10)) := by
      rw [log_GLam]
      have : (ℓ + 1) * Real.log 2 ≤ (ℓ + 1) * (7 / 10) := mul_le_mul_of_nonneg_left hl2.le (by linarith)
      linarith
    have h3 : 2 / L / x ^ β ≤ 4 := by
      rw [div_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul hL4 ha2 (by norm_num) hL0.le
      linarith
    linarith
  -- assemble
  have hmain := pass_block_approx (E := E) (B := B) (ε := ε) hx hlam0 (sz_m0 hα hα3 hβ hβα h)
    (by unfold LamP; have := sq_nonneg ((2 : ℝ) ^ (ℓ + 1)); linarith) (sz_hm hα hα3 hβ hβα h) (sz_ha4 hα hα3 hβ hβα h)
    (sz_h2m hα hα3 hβ hβα h) (sz_hb hα hα3 hβ hβα h) ha2 (sz_hab hα hα3 hβ hβα h) (sz_hMlo hα hα3 hβ hβα h)
    (sz_hlo hα hα3 hβ hβα h) (sz_hhi hα hα3 hβ hβα h) (sz_hW0 hα hα3 hβ hβα h) (sz_hD2 hα hα3 hβ hβα h)
    (tao_hB hα hα3 hβ hβα h) hε0 (fun k hk hkn => hKε hα hα3 hβ hβα h k hk hkn)
  refine hmain.trans ?_
  have T3 : ((n0P x : ℝ) + 2) * Pd ≤ 1 / u := by
    have hn : (n0P x : ℝ) + 2 ≤ u := by
      have : u / (10 * Real.log 2) ≤ u / 6 := div_le_div_of_nonneg_left hu0.le (by norm_num) (by linarith)
      linarith
    calc ((n0P x : ℝ) + 2) * Pd ≤ u * (2 / (3 * u ^ 2)) := mul_le_mul hn hPdle hPd0 hu0.le
      _ = 2 / (3 * u) := by field_simp
      _ ≤ 1 / u := by rw [div_le_div_iff₀ (by positivity) hu0]; linarith
  refine block_arith hκ hε0 hεle hδ0 hδ1 hZb0 hZb hD0 hD hW0 T3 hs0 hsu' hlam0 hK0 (by linarith)

end Riemann.Collatz.Tao.First
