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
* `473`: **`integral_wprod`**: `E_P[Π_{i<K} c_{b_{i+1}}(j+i, l+b_{[1,i]})] = QG K j l`. The grid recursion of `SESSION 467` is Tao's
  expectation (7.10)/(7.28) at finite horizon. It goes through `hasSum_pathW` (`QG` as a sum over paths, reindexed by `Fin.consEquiv`), `P_R_eq`
  (`infinitePi_pi` on cylinders), and `integral_countable` on the discrete marginal.
* `474`: block marginals at any offset (`lintegral_Rb`). **`P_run`**: a run of `m` non-`3` pair sums with total `L` has probability
  `Pascal'^{∗m}(L)`. **`P_holdBlock`**: that run followed by `b = 3` has probability `hold (m+1) (L+3)`.
* `475`: `Aset`, `Hset`, `FP`. **`P_A_inter_H`** (past and future are independent) and **`P_FP_le`** (Tao's Lemma 7.7 union bound).
* `476`: **`tsum_P_B_le`** (renewal density `≤ 1`) and **`tsum_FP_le`** (first-passage overshoot `≤ 21 C (20/21)^{l−s}`).
* `477`: **`P_B_le_chernoff`**: the lower tail of B_m from its generating function (`hasSum_pc_mul_pow`).
* `478`: `FP_disjoint`, `tsum_FP_le_one`, and **`tsum_FP_exp_le`**: an exponential moment of the first-passage time. This is the input of Tao's
  Case 2 of Prop 7.8; it uses no Gaussian localization.
* `479`: `P_FP_le` now carries `hold (j − i) (l − l'')`; the union runs over `l'' + 3 ≤ l`. **`tsum_FP_late_le`**:
  `P(j_FP ≥ J) ≤ ρ^{i₀}/((1−ρ) y^s) + (s+1)(3/4)^{J−i₀}`, with `ρ = y²/(2−y)²`. This is the input of Tao's Case 3.
* `480`: `wpath` (path products along `ω` from any offset), `wpath_split`, `lintegral_wpath` (`E[wpath] = QG` at any offset),
  `indepFun_R_Rb`, and **`QG_le_FP`**, the strong Markov inequality behind Tao's (7.45):
  `QG K j l ≤ Σ_{j'≤K} Σ_{l'} P(FP s j' l') c(j+j'−1, l+l'−3) QG(K−j')(j+j', l+l') + P(no first passage by K)`. The penalty `c` of the
  `b = 3` step into the first-passage point is kept, as in Tao's Case 2.
* `482`: `P_no_three` (no `b = 3` in `n` steps has probability `(3/4)^n`) and **`tsum_FP_eq_one`**: first passage over any level happens
  almost surely.
* `483`: **`P_B_ge_chernoff`** (upper tail of B_m, `1 ≤ y < 2`) and **`tsum_FP_early_le`**: `P(j_FP ≤ J) ≤ (y²/(2−y)²)^J / y^{s+1}`.
* `484`: **`inv_max_sub_le`** (Tao's (7.42), by concavity of `log`), `hasSum_geom_mgf`, `geom_mgf_le`, and **`case1_average`**:
  `Σ_r ¼(3/4)^r max(m−(r+1),1)^{−A} ≤ m^{−A}/(1 − 4A log m/(m−1))`. This is the averaging step of Case 1 of Prop 7.8.
* `485`: `P_FP_zero` (first renewal at `(j'+1, l')` has probability `hold (j'+1) l'`), **`Qt`** (Tao's `Q`: `cw(j−1, l−3) · QG(N−j) j l`), and
  **`Qt_case1`**: if `max(N−j',1)^A Qt(j',·) ≤ M` for `j' > N−m`, then `Qt(N−m, l) ≤ cw(N−m−1, l−3)(M m^{−A}/(1−4t) + (3/4)^m)`.
* `486`: **`Qt_case1_white`**: at a white point, when `4A log m/(m−1) ≤ ε²` and `4(3/4)^m m^A ≤ ε²`, `Qt(N−m, l) ≤ (1 − ε²/2) m^{−A} M`.
  This is Tao's (7.41) in Case 1, with the gain `1 − ε²/2` kept (`490`).
* `487`: `tsum_FP_overshoot_le` (overshoot `> R` has mass `≤ 441 C (20/21)^{R+1}`) and **`tsum_FP_outside_le`**: first passages with `j ≥ J`
  or overshoot `> R` have mass at most the late-passage bound plus that. This is the window estimate of Tao's Case 2.
* `488`: **`window_half`**: there is `R₀` with `P(j_FP ≥ ⌊3s/10⌋ + R + 1 or overshoot > R) ≤ 1/2` for all `R ≥ R₀` and all `s`.
  The cutoff `⌊3s/10⌋` is chosen from `9^{3/10} < 2` for the triangle geometry of Case 2; that geometry is `tao_window_white` (`489`).
* `491`: **`Qt_case2`**: Tao's Case 2 of Prop 7.8 as a conditional bound `Qt(N−m, l) ≤ m^{−A} M`. Its hypotheses are explicit: whiteness and
  largeness on the window, window probability `≥ 1/2`, smallness of `η = A log m/(m−1)` against `ε²/(s+1)`, and first passage by step `m`
  except on mass `≤ ε² m^{−A}/16`. Helpers: `half_le_of_hM`, `Qt_case2_point`.
* `492`: `P_no_FP_by_le`: the mass with no first passage by step `m` is at most the late tail of `tsum_FP_late_le` at `J = m + 1`. This is the
  form `Qt_case2`'s late-passage hypothesis takes.
* `493`: `P_no_FP_by_explicit` (`10s ≤ m` gives the bound `121/40·(83/100)^m + (m+1)(87/100)^m`) and **`P_no_FP_by_small`**: for `A` and
  `c > 0` there is `m₀` with that mass `≤ c m^{−A}` for `m ≥ m₀`, `10s ≤ m`. At `c = ε²/16` this discharges `Qt_case2`'s `hlate`.
* `494`: `tendsto_log_pow_div_pred`, **`case1_params`** (Case 1's thresholds for `m ≥ m₁(A, ε)`), and **`case2_params`** (`10s ≤ m`, `hη`, `hK`
  of `Qt_case2` for `m ≥ m₀(A, ε)`, uniformly in `s ≤ m/log² m` since `499`).
* `495`: **`Qt_case2_large`** (Case 2 with only the window's whiteness and `ls − (l−3) ≤ m/log² m` as hypotheses, for `m ≥ m₀`) and
  **`tao_Qt_case2`** (for `taoθ n ξ`: a black `(N−m−1, l−3)` gets a triangle top `ls` from `tao_window_white`, and Case 2 applies when
  `ls − (l−3) ≤ m/log² m`).
* `497`: `chernoff_3989` (`ρ^{1000} < y^{3989}` at `y = 997/1000`, kernel-checked), `chernoff_ratio_le`, and **`late_08_small`**: for `m ≥ m₀(A, c)`
  and `100s ≤ 317(m+1)` (the depth bound `tao_tri_depth`), first passage over `s` at a step `≥ ⌊4m/5⌋` has mass `≤ c m^{−A}`. This is Tao's
  `P(j[1,k] ≥ 0.8m) ≪ e^{−cm}` in Case 3.
* `498`: `Vit` (first passage iterated over a list of levels, with the penalty kept at each landing point and a terminal function `F`),
  `Vit_mono`, and **`QG_le_Vit`**: `QG ≤ Vit` with terminal `QG`. At levels `s :: List.replicate P 0` this is Tao's (7.53).
* `499`: Case 2's range widened to Tao's `s ≤ m/log² m` (it was `s ≤ log² m`, from misreading the extracted text). `case2_params`,
  `Qt_case2_large`, and `tao_Qt_case2` now take `ls − (l−3) ≤ m/log² m`, using `η(s+1) ≤ A m/((m−1) log m) + A log m/(m−1) → 0`.
* `500`: `P_Aset_le` (a renewal at step `i` and a given height has probability `≤ √2/√(i+1)`, from `green_le`), `hold_le_Chold`,
  `sum_succ_mul_pow_le`, and **`tsum_FP_time_le`**: `Σ_l P(FP s j l) ≤ 185220 √2 C/√(j+1)` for every level `s`. This is the time half
  of Tao's (7.48), and the anti-concentration input of Lemma 7.10.
* `502`: `gaussT` (Tao's profile `G(x,V) = e^{−x²/(64V)} + e^{−|x|/400}`), **`P_Aset_gauss`** (the renewal bound keeps `green_le`'s Gaussian,
  recentred at `x = s + 3 − 4j` at the cost `e^{(e+d)/50}`), `sum_succ_mul_pow_le'`, and **`tsum_FP_time_gauss`**:
  `Σ_l P(FP s j l) ≤ 1905120 √2 C · G(s+3−4j, j+1)/√(j+1)`. This is (7.48) in time with its shape, which Lemma 7.10's separation sum needs.
* `503`: `B_mono`, and **`tsum_FP_late_sharp`**: `P(j_FP ≥ J) ≤ P(B_{i₀} ≤ s) + i₀ (3/4)^{J−i₀}`. This version drops `tsum_FP_late_le`'s factor
  `1/(1−ρ)`, which blows up like `√s` at Chernoff parameters near `1`.
* `504`: `two_mul_le_log_sub_log`, `log_one_add_ge`, `neg_log_one_sub_le`, `chernoff_low`, `chernoff_high`, **`fp_conc_late`**
  (`P(j_FP ≥ J) ≤ e^{−u(4i₀−s) + 2su²} + i₀(3/4)^{J−i₀}`), and **`fp_conc_early`** (`P(j_FP ≤ J) ≤ e^{−u(s+1−4J) + 2(s+1)u²}` for `4J ≤ s+1`).
  At `u = T/√s` both tails are `e^{−cT²}`, which is concentration of the first-passage time at scale `√s`.
* `505`: `card_sep_le` (an `s'`-separated set has `≤ L/s' + 1` points in `[a, a+L]`), `card_near_sep` (`≤ ((J₁+2D−J₀)/s' + 1)(2D+1)` times
  in `(J₀, J₁)` lie within `D` of it), `sum_FP_on_le` (`P(j_FP ∈ T)` splits into early tail, window count times the sup bound, and late tail),
  and **`sum_FP_near_sep`**, the counting step of Tao's Lemma 7.10.
* `507`: `P_Rb_preimage` (blocks are stationary), **`P_FP_inter_Rb`** (`P(FP s j l ∩ {b_{j+1..j+n} ∈ E}) = P(FP s j l)·P(b_{1..n} ∈ E)`: after
  first passage the walk is fresh), `B_add`, `B_eq_Rb`, and `P_FP_inc_ge` (the increment tail after first passage, via `P_B_ge_chernoff`).
* `508`: `N3` (the number of `b = 3` steps among the first `τ`), `N3_succ`, `P_eq_three` (`P(b = 3) = 1/4`), **`lintegral_half_pow_N3`**
  (`E(1/2)^{N₃(τ)} = (7/8)^τ`, by induction with `indepFun_R_Rb`), and **`P_N3_lt`**: `P(N₃(τ) < p) ≤ (7/8)^τ 2^p`. So `p` renewal blocks
  end by time `τ` except with probability `(7/8)^τ 2^p`, which is small for `τ ≥ 8p`.
* `510`: `window_core` and **`window_split`**: for a `SameCorner` family, `P`(the walk from `(j,l) ∈ Δ` visits a member of size `≥ s'`
  within `τ` steps after first passage) is at most early + late + overshoot + increment terms, plus the passage times near the corner time of a
  `BigNear` member. This is Lemma 7.10's reduction to `sum_FP_near_sep`, in window form.
* `511`: **`near_term_le`**: `window_split`'s near term is `≤ ((J₁ + 2D − J₀)/(x+1) + 1)(2D+1) · C'/√(J₀+2)` with `D = a + τ`, for
  `a ≤ h ≤ s'`, `9^x ≤ 2^{h−a}`. The shifted `BigNear` corner times form an `(x+1)`-separated `Finset ℕ` (`corner_times_sep`), and
  `card_near_sep` and `tsum_FP_time_le` finish.
* `512`: **`lemma710_window`**: Tao's Lemma 7.10 in window form with explicit parameters. For a `SameCorner` family, `P`(a visit to a member
  of size `≥ s'` within `τ` steps after first passage over `s`) is bounded by the two concentration tails, the overshoot tail, the increment tail,
  and the near term.
* `513`: `near_asymp_bound`, `params710`, and **`lemma710_large`**: for fixed `T ≥ 1`, `a, b, c, τ, h, x, y` and `δ > 0`, for all large `s`,
  the window probability is `≤ 2e^{−2T²} + δ + 441 C (20/21)^{b+1} + (y²/(2−y)²)^τ/y^c + 6(2T+1)(2D+1)C'/(x+1)`. The parameters come from
  `r = ⌊√s⌋`: `J₀ = (s+1−4T(r+1))/4`, `i₀ = (s+4T(r+1)+3)/4`, `J₁ = i₀ + r`, and `u = T/(r+1)`.
* `514`: `wcount` (white renewal steps along a path), `wprod_le_pow_wcount` (`wprod ≤ (1−2ε²)^{wcount}`), and **`QG_le_few_white`**:
  `QG K j l ≤ P(wcount ≤ K₀) + (1−2ε²)^{K₀+1}`. This is Tao's step from (7.55) to (7.56), with `cw`'s factor `1 − 2ε²`.
* `515`: **`QG_le_mul_sup`** (`QG(K,j,l) ≤ QG(τ,j,l) · sup_{l''} QG(K−τ, j+τ, l'')`, by induction on `τ` through the grid recursion) and
  **`QG_le_few_white_mul`** (`QG(K,j,l) ≤ (P(wcount_τ ≤ K₀) + (1−2ε²)^{K₀+1}) · Bnd`): P1 and P2 of `LEADS 514`.
* `516`: `FP_zero_sub`, `no_FP_zero_sub`, and **`QG_rest_le`** (P3): under the induction hypothesis `hM` on `(N − m, N]`, for `N − m ≤ j''` and
  `K = N − j'' ≥ 2`, `QG(K, j'', l'') ≤ M(2/K)^A + M(3/4)^{K/2} + (3/4)^K` for every `l''`. It uses `QG_le_FP` at level `0` (the next renewal) and
  a split at `K/2`.
* `517`: **`exit_black_le_half`**: for `R ≥ R₀`, any phase `θ`, any member of `BlackTris θ ε R` containing `(j, l)` (`j ≥ 1`), first passage
  over its top lands black with probability `≤ 1/2`. Black landings fall outside Case 2's window (`window_near_tri` and `BlackTris`'s white
  near-outside), and `window_half` bounds that mass.
* `518`: `shiftω`, `FP_congr`, `firstBlackT` (the first black renewal time), `fpT` (the first-passage time), **`chainS`** (Lemma 7.9's trial
  chain: the number of white landings among `R` trials, each a first black renewal point followed by a first passage over its triangle's top),
  and the locality lemmas `firstBlackT_congr`, `fpT_congr`, `chainS_congr` (each depends only on the first `n` steps).
* `519`: `eq_preimage_of_local`, `measurableSet_of_local`, `extP`, `extP_Rb`, `lintegral_indicator_mul_Rb` (cylinder past and block future
  factor), `fpT_eq_some_iff`, `firstBlackT_eq_some_iff`, and **`lintegral_local_markov`**: for data `D` with `{D = some d}` determined by
  the first `τ d` steps and `G d` by the first `m d` steps, `∫ Σ_d 1[D = some d]·F d·G d(shiftω (τ d) ω) = Σ_d F d·P(D = some d)·∫ G d`.
* `520`: `measurableSet_fpT_B` and **`lintegral_exit_moment`**: if first passage over `s` from `y` lands black with mass `≤ 1/2`, then
  weighting white landings by `λ ≤ 1` and black ones by `1` gives `∫ ≤ λ + (1 − λ)·(1/2)`.
* `521`: `firstBlackT_stop`, `fpT_stop`, `trialS`, `trialD`, `trialD_eq_some`, `trialD_local`, `gL`, `gL_chainS_succ`, `blackD`,
  `blackD_eq_some`, `tsum_trialD_weight_le`, and **`lintegral_gL_chainS`** (Lemma 7.9's moment bound): if first passage from each black
  point `y` (`1 ≤ y.1`) over the top of `tri y` lands black with mass `≤ 1/2`, then
  `∫ gL λ (chainS θ ε tri R n x) ≤ (λ + (1−λ)/2)^R` for `1 ≤ x.1`. `lintegral_local_markov` now takes `[DecidableEq α]`.
* `522`: `half_add_half_mul_half`, `hhalf_of_blackTris` (the `1/2` exit hypothesis from `BlackTris` membership, `R ≥ R₀`), and
  **`P_chainS_few_white`** (Lemma 7.9, tail form): `P(∃ k ≤ K₀, chainS θ ε tri R n x = some k) ≤ 2^{K₀}·(3/4)^R`.
* `523`: `B_shift`, `cntW` (white renewal points of `θ` in `n` steps), `cntW_add`, `cntW_last`, `chainS_le_cntW` (a finished chain's count
  is `≤ cntW`), `wcount_eq_cntW` (`wcount` with `φ(a,b) = θ(a+1,b+3)` equals `cntW`), and **`P_wcount_le_chain`**:
  `P(wcount_n ≤ K₀) ≤ P(chainS R n (j,l) = none) + 2^{K₀}(3/4)^R`.
* `524`: `Gaps G W ω` (a renewal in every `G` consecutive steps before `W`), `B_ge_two_mul`, **`fpT_fast`** (on `G2` with gaps `≤ G`,
  first passage over `L` comes by time `L/2 + 1 + G`), `cntW_mono`, `cntW_ge_card`, `card_renewals_ge`, and **`firstBlackT_fast`** (with
  `cntW ((K₀+1)G) ≤ K₀` and gaps `≤ G`, a black renewal time comes by `(K₀+1)G`).
* `525`: `shiftω_shiftω`, `G2_shift`, `Gaps_shift`, `Gaps_mono`, and **`chainS_finishes`** (deterministic (7.68)): with block budgets
  `τ (q+1) = τ q + M + s' q / 2 + 1 + G` (`M = (K₀+1)G`), on `G2` with gaps `≤ G` before `n₀`, `cntW n₀ ≤ K₀`, and every black point at
  time `t ≤ τ q + M` having triangle level `< s' q`, a chain started at offset `u ≤ τ p` finishes `Rr` trials if `τ (p + Rr) < n₀`.
* `526`: **`P_not_Gaps`** (`P(¬ Gaps G W) ≤ W·(3/4)^G` for `1 ≤ G`, by a union bound over `P_no_three`) and `measurableSet_Gaps`.
* `527`: **`P_FP_inter_shift`** (strong Markov at first passage: `P(FP ∩ {shiftω j' ω ∈ A}) = P(FP)·P(A)` for `A` determined by `n`
  steps), `Win` (Lemma 7.10's window event), and **`fp_few_white_cases`**: on `FP s j' l' ∩ G2` with `cntW K ≤ K₀` and `j' + n₀ ≤ K`,
  the shifted path has a gap, or the chain from the landing point finishes with `≤ K₀` whites, or `Win` holds for some block `q < Rr`.
  `chainS_finishes` now assumes its size bound for blocks `q < Q`.
* `528`: `P_no_FP` (first passage is a.s.) and **`P_cntW_few`** (P4 in explicit form):
  `P(cntW K (j,l) ≤ K₀) ≤ Σ_p 1[K < p₁ + n₀]·P(FP s p) + n₀(3/4)^G + 2^{K₀}(3/4)^{Rr} + Σ_{q<Rr} Σ_p P(FP s p ∩ Win_q)`.
* `529`: `Chold_nonneg`, `nine_pow_div_le`, `two_exp_le`, and **`win_block_small`**: for every `η > 0` there is `L` such that for every
  window length `w`, eventually in `s`, `Σ_p P(FP s p ∩ Win w s') ≤ η` whenever `s' ≥ L·(w+1)`. The parameters fed to `lemma710_large`
  are `y = 3/2`, `c = 6w + c₀`, `a = b + c`, and `h − a = 4L'(a+w+1)`.
* `530`: `blockτ`, `blockC`, `blockτ_le` (block budgets are `≤ C·G`), `exists_G_small` (`(CG+2)(3/4)^G ≤ ζ` for some `G ≥ 1`), and
  **`P4_small`**: `∀ K₀, ∀ ζ > 0, ∃ n₀ s₀, ∀ s ≥ s₀`, from any point of a `SameCorner` family member at depth `s` (under `htri`, `hhalf`,
  `1 ≤ j`), `P(cntW K (j,l) ≤ K₀) ≤ Σ_p 1[K < p₁ + n₀]·P(FP s p) + ζ`.
* `531`: `stripθ` (the phase cut to the strip `a ≤ J`, white beyond), `stripθ_black`, `cntW_stripθ`, and **`P4_tao`**: P4 for Tao's
  phase `taoθ n ξ` and family `BlackTris`, for `R ≥ R₀` with Tao's smallness conditions, inside the strip (`j + K ≤ J`, `2(J−1) < n`).
  `htri` comes from `tao_black_triangle`, `hhalf` from `exit_black_le_half` (black landings of the cut phase are black landings of
  `taoθ`), and `cntW` is unchanged by the cut.
* `532`: `P4_tao` now quantifies `R₀` before `K₀, ζ`. `exists_div_log_sq_ge` (`m/log² m → ∞`) and **`case3_first`**: at a point
  `(N−m, l)` of Tao's family with depth `> m/log² m` (`m ≤ N`, `2(N−1) < n ≤ 2N`), the first factor `QG ε φ (m − ⌊m/10⌋) (N−m) l ≤ β` for
  `φ a b = taoθ(a+1, b+3)`, any `β > 0`, and all large `m`.
* `533`: `exists_exp_tail_le` and **`Qt_case3`** (Case 3 of Prop 7.8): at a point `(N−m, l)` of Tao's family with depth `> m/log² m`,
  the induction hypothesis on `(N−m, N]` gives `Qt ε φ N (N−m) l ≤ m^{−A}·M` for all large `m` (`φ a b = taoθ(a+1, b+3)`,
  `2(N−1) < n ≤ 2N`). The proof splits at `τ = m − ⌊m/10⌋`. The first factor is `≤ 22^{−A}/2` (`case3_first`); the rest comes from
  `QG_rest_le`; `M ≥ 1/2` comes from `half_le_of_hM`.
* `534`: `wcount_eq_cntW_self` (`wcount ε θ K j l = cntW θ K (j−1, l−3)`), **`case3_first_tao`** and **`Qt_case3_tao`**: Case 3 with
  `φ = taoθ n ξ` and the θ-point `(N−m−1, l−3)`, matching `tao_Qt_case2`'s convention. The depth bound becomes `100s ≤ 317(m+2)`, which
  is handled by `late_08_small` at `m + 1`.
* `535`: `blackTris_window_white` (Case 2's white window for any `BlackTris` member containing the point) and **`Qt_step_tao`** (the
  step of Prop 7.8): for Tao's phase, `hM` on `(N−m, N]` gives `Qt ε (taoθ n ξ) N (N−m) l ≤ m^{−A}·M` at every `l` with `N − m ≥ 2`, for
  large `m`. White points use Case 1. Black points use Tao's triangle (`tao_black_triangle`), then Case 2 or Case 3 by its depth.
* `536`: `Qt_bounds` and **`prop78_tao`** (Tao's Prop 7.8, (7.41), for his phase): `∃ R₀, ∀ R ≥ R₀, 1 ≤ R, ∀ A`, `0 < ε ≤ 1/2`,
  `18^R ε ≤ 1/100`, `∃ C`, for all `n, ξ` with `3 ∤ ξ.val`, `N` with `2(N−1) < n ≤ 2N`, `2 ≤ j ≤ N`, and `l`:
  `max(N − j, 1)^A·Qt ε (taoθ n ξ) N j l ≤ C`. The proof is induction on `m = N − j`: `Qt ≤ 1` for `m < m₀`, and `Qt_step_tao` for
  `m ≥ m₀`, with `C = (m₀+1)^A`.
* `537`: `Qt_row_one` (`Qt(N,1,l) ≤ 2·c` whenever `Qt(N,2,·) ≤ c`, by one step of (7.35) and `cw ≥ 1/2`) and **`prop78_tao_all`**:
  the bound of `prop78_tao` for `1 ≤ j ≤ N`, with constant `2^{A+1}·C + 1`.
* `538`: `summable_pascal_mul`, `QG_succ_le` and `QG_anti` (`QG` decreases in the horizon), **`chiT_decay`**
  (`(n+1)^A·‖χ_n(ζ)‖ ≤ C` for `3 ∤ ζ.val`) and **`syracFourierDecay : SyracFourierDecay`**, Tao's Proposition 1.17. The chain is
  `syracChar_eq_chiT`, `norm_chiT_le_QG`, `QG_anti` (horizon `n/2` down to `⌈n/2⌉ − 1`), `QG ≤ 2·Qt` (`cw ≥ 1/2`), and
  `prop78_tao_all` at `N = ⌈n/2⌉`, `j = 1`, with `R = R₀ + 1` and `ε = 1/(100·18^R)`.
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

/-! ## `QG` is an expectation over the walk (`SESSION 473`) -/

open Riemann.Collatz.Tao.Black

open Classical in
/-- The step factor: `c(j,l)` on a `b = 3` pair, `1` otherwise. -/
noncomputable def cwb (ε : ℝ) (φ : ℤ → ℤ → ℝ) (j l : ℤ) (b : ℕ) : ℝ := if b = 3 then cw ε φ j l else 1

theorem cwb_bounds {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) (j l : ℤ) (b : ℕ) :
    0 ≤ cwb ε φ j l b ∧ cwb ε φ j l b ≤ 1 := by
  unfold cwb; split_ifs
  · refine cw_bounds hε hε1 φ j l
  · norm_num

/-- `QG`'s step in `Pascal` form: `Q_{K+1}(j,l) = Σ_b P(b) c_b(j,l) Q_K(j+1, l+b)`. -/
theorem QG_succ_pascal {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) (K : ℕ) (j l : ℤ) :
    QG ε φ (K + 1) j l = ∑' b : ℕ, pascal b * cwb ε φ j l b * QG ε φ K (j + 1) (l + b) := by
  rw [QG_succ_split hε hε1]
  set X : ℕ → ℝ := fun b => QG ε φ K (j + 1) (l + b)
  have hX := fun b : ℕ => QG_bounds hε hε1 φ K (j + 1) (l + b)
  have hsX : Summable fun b => pascal' b * X b :=
    Summable.of_nonneg_of_le (fun b => mul_nonneg (pascal'_nonneg b) (hX b).1)
      (fun b => by simpa using mul_le_mul_of_nonneg_left (hX b).2 (pascal'_nonneg b)) hasSum_pascal'.summable
  have e : (fun b : ℕ => pascal b * cwb ε φ j l b * X b) =
      fun b => pascal' b * X b + if b = 3 then 1 / 4 * cw ε φ j l * X 3 else 0 := by
    funext b; unfold cwb pascal'
    by_cases h : b = 3
    · subst h; simp only [if_true, zero_mul, zero_add]; norm_num [pascal]
    · simp [h]
  have hs := hsX.hasSum.add (hasSum_ite_eq 3 (1 / 4 * cw ε φ j l * X 3))
  rw [e, hs.tsum_eq]; simp only [X, Nat.cast_ofNat]; ring

/-- The weight of a path `v` of `K` pair sums from `(j, l)`: `Π_i P(v_i) c_{v_i}(j+i, l+v_0+⋯+v_{i−1})`. -/
noncomputable def pathW (ε : ℝ) (φ : ℤ → ℤ → ℝ) : (K : ℕ) → ℤ → ℤ → (Fin K → ℕ) → ℝ
  | 0, _, _, _ => 1
  | K + 1, j, l, v => pascal (v 0) * cwb ε φ j l (v 0) * pathW ε φ K (j + 1) (l + v 0) (Fin.tail v)

theorem pathW_nonneg {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) :
    ∀ K j l v, 0 ≤ pathW ε φ K j l v
  | 0, _, _, _ => zero_le_one
  | K + 1, j, l, _ => mul_nonneg (mul_nonneg (pascal_nonneg _) (cwb_bounds hε hε1 φ j l _).1)
      (pathW_nonneg hε hε1 φ K _ _ _)

/-- **`QG` is a sum over paths**: `Σ_v pathW K j l v = QG K j l`. -/
theorem hasSum_pathW {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) :
    ∀ K j l, HasSum (pathW ε φ K j l) (QG ε φ K j l)
  | 0, j, l => by
    simp only [pathW, QG]
    have : (fun _ : Fin 0 → ℕ => (1 : ℝ)) = fun v => if v = Fin.elim0 then 1 else 0 := by
      funext v; simp [Subsingleton.elim v Fin.elim0]
    rw [this]; refine hasSum_ite_eq _ _
  | K + 1, j, l => by
    rw [QG_succ_pascal hε hε1]
    -- reindex `Fin (K+1) → ℕ` as `ℕ × (Fin K → ℕ)`
    rw [← (Fin.consEquiv (fun _ : Fin (K + 1) => ℕ)).hasSum_iff]
    have hfib : ∀ b : ℕ, HasSum (fun v' : Fin K → ℕ => pathW ε φ (K + 1) j l (Fin.cons b v'))
        (pascal b * cwb ε φ j l b * QG ε φ K (j + 1) (l + b)) := by
      intro b
      have := (hasSum_pathW hε hε1 φ K (j + 1) (l + b)).mul_left (pascal b * cwb ε φ j l b)
      simpa [pathW, Fin.cons_zero, Fin.tail_cons] using this
    have hnn : ∀ p : ℕ × (Fin K → ℕ), 0 ≤ pathW ε φ (K + 1) j l (Fin.consEquiv (fun _ => ℕ) p) :=
      fun p => pathW_nonneg hε hε1 φ _ _ _ _
    have hsumm : Summable fun b : ℕ => pascal b * cwb ε φ j l b * QG ε φ K (j + 1) (l + b) :=
      Summable.of_nonneg_of_le
        (fun b => mul_nonneg (mul_nonneg (pascal_nonneg b) (cwb_bounds hε hε1 φ j l b).1) (QG_bounds hε hε1 φ K _ _).1)
        (fun b => by
          have h1 := cwb_bounds hε hε1 φ j l b
          have h2 := QG_bounds hε hε1 φ K (j + 1) (l + b)
          calc pascal b * cwb ε φ j l b * QG ε φ K (j + 1) (l + b) ≤ pascal b * 1 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1.2 (pascal_nonneg b)) h2.2 h2.1 (by simpa using pascal_nonneg b)
            _ = pascal b := by ring)
        Hold.hasSum_pascal.summable
    have hs : Summable fun p : ℕ × (Fin K → ℕ) => pathW ε φ (K + 1) j l (Fin.consEquiv (fun _ => ℕ) p) := by
      rw [summable_prod_of_nonneg hnn]
      refine ⟨fun b => (hfib b).summable, ?_⟩
      have : (fun b : ℕ => ∑' v' : Fin K → ℕ, pathW ε φ (K + 1) j l (Fin.consEquiv (fun _ => ℕ) (b, v'))) =
          fun b => pascal b * cwb ε φ j l b * QG ε φ K (j + 1) (l + b) := funext fun b => (hfib b).tsum_eq
      rw [this]; refine hsumm
    have ht := hs.tsum_prod
    have : (fun b : ℕ => ∑' v' : Fin K → ℕ, pathW ε φ (K + 1) j l (Fin.consEquiv (fun _ => ℕ) (b, v'))) =
        fun b => pascal b * cwb ε φ j l b * QG ε φ K (j + 1) (l + b) := funext fun b => (hfib b).tsum_eq
    simp only [this] at ht
    simp only [Function.comp_def]
    rw [← ht]; refine hs.hasSum


/-- The first `K` coordinates. -/
def R (K : ℕ) (ω : ℕ → ℕ) : Fin K → ℕ := fun i => ω i

theorem measurable_R (K : ℕ) : Measurable (R K) := by unfold R; fun_prop

/-- `P(b_1, …, b_K = v) = Π_i P(v_i)`. -/
theorem P_R_eq (K : ℕ) (v : Fin K → ℕ) : P (R K ⁻¹' {v}) = ∏ i : Fin K, ENNReal.ofReal (pascal (v i)) := by
  set t : ℕ → Set ℕ := fun i => {if h : i < K then v ⟨i, h⟩ else 0}
  have e : R K ⁻¹' {v} = Set.pi (range K : Set ℕ) t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_range, Set.mem_Iio, t]
    constructor
    · rintro h i hi; simp only [hi, dite_true]; rw [← h]; rfl
    · intro h; funext i; have := h i i.2; simp only [i.2, dite_true] at this
      simpa [R] using this
  rw [e]; unfold P
  rw [Measure.infinitePi_pi (μ := fun _ : ℕ => pascalPMF.toMeasure) (s := range K) (t := t)
    (fun i _ => measurableSet_singleton _)]
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [t, i.2, dite_true, Fin.eta]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; rfl

/-- The step factors along a path, without the probabilities. -/
noncomputable def wprod (ε : ℝ) (φ : ℤ → ℤ → ℝ) : (K : ℕ) → ℤ → ℤ → (Fin K → ℕ) → ℝ
  | 0, _, _, _ => 1
  | K + 1, j, l, v => cwb ε φ j l (v 0) * wprod ε φ K (j + 1) (l + v 0) (Fin.tail v)

theorem wprod_bounds {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) :
    ∀ K j l v, 0 ≤ wprod ε φ K j l v ∧ wprod ε φ K j l v ≤ 1
  | 0, _, _, _ => by simp [wprod]
  | K + 1, j, l, v => by
    have h1 := cwb_bounds hε hε1 φ j l (v 0)
    have h2 := wprod_bounds hε hε1 φ K (j + 1) (l + v 0) (Fin.tail v)
    simp only [wprod]
    refine ⟨mul_nonneg h1.1 h2.1, ?_⟩
    calc _ ≤ 1 * 1 := mul_le_mul h1.2 h2.2 h2.1 zero_le_one
      _ = 1 := one_mul 1

theorem pathW_eq (ε : ℝ) (φ : ℤ → ℤ → ℝ) :
    ∀ K j l v, pathW ε φ K j l v = (∏ i : Fin K, pascal (v i)) * wprod ε φ K j l v
  | 0, _, _, _ => by simp [pathW, wprod]
  | K + 1, j, l, v => by
    simp only [pathW, wprod, pathW_eq ε φ K, Fin.prod_univ_succ, Fin.tail]
    ring

/-- **`QG` is Tao's expectation** (Tao (7.10)/(7.28) at finite horizon): `E_P[Π_{i<K} c_{b_{i+1}}(j+i, l+b_{[1,i]})] = QG K j l`. -/
theorem integral_wprod {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) (K : ℕ) (j l : ℤ) :
    ∫ ω, wprod ε φ K j l (R K ω) ∂P = QG ε φ K j l := by
  rw [← integral_map (measurable_R K).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  have hint : Integrable (wprod ε φ K j l) (P.map (R K)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (Measurable.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun v => ?_)
    have := wprod_bounds hε hε1 φ K j l v
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; refine this.2
  rw [integral_countable hint]
  rw [← (hasSum_pathW hε hε1 φ K j l).tsum_eq]
  refine tsum_congr fun v => ?_
  rw [pathW_eq, measureReal_def, Measure.map_apply (measurable_R K) (measurableSet_singleton v), P_R_eq,
    ENNReal.toReal_prod, smul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (pascal_nonneg _)

/-! ## Blocks: marginals, runs, `Hold` blocks (`SESSION 474`) -/

/-- The block `b_{i+1}, …, b_{i+m}`. -/
def Rb (i m : ℕ) (ω : ℕ → ℕ) : Fin m → ℕ := fun t => ω (i + t)

theorem measurable_Rb (i m : ℕ) : Measurable (Rb i m) := by unfold Rb; fun_prop

/-- **Block marginals**: `E_P[G(b_{i+1..i+m})] = Σ_v G(v) Π_t P(v_t)` for `G ≥ 0`. -/
theorem lintegral_Rb (i m : ℕ) (G : (Fin m → ℕ) → ENNReal) :
    ∫⁻ ω, G (Rb i m ω) ∂P = ∑' v, G v * ∏ t : Fin m, ENNReal.ofReal (pascal (v t)) := by
  -- blocks have product law: `P(b_{i+1..i+m} = v) = Π_t P(v_t)`
  have P_Rb_eq : ∀ v : Fin m → ℕ, P (Rb i m ⁻¹' {v}) = ∏ t : Fin m, ENNReal.ofReal (pascal (v t)) := by
    intro v
    set u : ℕ → Set ℕ := fun k => {if h : i ≤ k ∧ k - i < m then v ⟨k - i, h.2⟩ else 0}
    have e : Rb i m ⁻¹' {v} = Set.pi (Finset.Ico i (i + m) : Set ℕ) u := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_Ico, Set.mem_Ico, u]
      constructor
      · rintro h k ⟨hk1, hk2⟩
        have hh : i ≤ k ∧ k - i < m := ⟨hk1, by omega⟩
        simp only [hh, and_self, dite_true]
        rw [← h]; simp only [Rb]; congr 1; omega
      · intro h; funext t
        have := h (i + t) ⟨by omega, by omega⟩
        have hh : i ≤ i + t ∧ i + t - i < m := ⟨by omega, by omega⟩
        simp only [hh, and_self, dite_true] at this
        simp only [Rb, this]; congr 1; ext; simp
    rw [e]; unfold P
    rw [Measure.infinitePi_pi (μ := fun _ : ℕ => pascalPMF.toMeasure) (s := Finset.Ico i (i + m)) (t := u)
      (fun k _ => measurableSet_singleton _)]
    rw [Finset.prod_Ico_eq_prod_range (fun k => pascalPMF.toMeasure (u k)) i (i + m), Nat.add_sub_cancel_left,
      ← Fin.prod_univ_eq_prod_range (fun k => pascalPMF.toMeasure (u (i + k))) m]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hh : i ≤ i + (t : ℕ) ∧ i + (t : ℕ) - i < m := ⟨by omega, by omega⟩
    simp only [u, hh, and_self, dite_true]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp only [Nat.add_sub_cancel_left, Fin.eta]; rfl
  rw [← lintegral_map (by fun_prop) (measurable_Rb i m), lintegral_countable']
  refine tsum_congr fun v => ?_
  rw [Measure.map_apply (measurable_Rb i m) (measurableSet_singleton v), P_Rb_eq]


open Classical in
/-- The weight of a run `v` of `m` pair sums, none equal to `3`, with total `L`. -/
noncomputable def runW (m L : ℕ) (v : Fin m → ℕ) : ℝ :=
  if (∑ t, v t = L ∧ ∀ t, v t ≠ 3) then ∏ t, pascal (v t) else 0

theorem runW_nonneg (m L : ℕ) (v : Fin m → ℕ) : 0 ≤ runW m L v := by
  unfold runW; split_ifs
  · refine Finset.prod_nonneg fun t _ => pascal_nonneg _
  · refine le_rfl

theorem runW_cons (m L b : ℕ) (v : Fin m → ℕ) :
    runW (m + 1) L (Fin.cons b v) = if b ≤ L then pascal' b * runW m (L - b) v else 0 := by
  unfold runW pascal'
  simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.forall_fin_succ]
  by_cases hb : b ≤ L
  · by_cases h3 : b = 3
    · simp [h3]
    · simp only [hb, h3, if_true, if_false, ne_eq, not_false_eq_true, true_and]
      by_cases hc : ∑ t, v t = L - b ∧ ∀ t, v t ≠ 3
      · have hc' : b + ∑ t, v t = L ∧ ∀ t, ¬ v t = 3 := ⟨by omega, hc.2⟩
        rw [if_pos hc', if_pos hc]
      · have hc' : ¬ (b + ∑ t, v t = L ∧ ∀ t, ¬ v t = 3) := fun h => hc ⟨by omega, h.2⟩
        rw [if_neg hc', if_neg hc, mul_zero]
  · simp only [hb, if_false]
    rw [if_neg]; omega

/-- **Runs have law `pk`**: `Σ_v runW m L v = Pascal'^{∗m}(L)`. -/
theorem hasSum_runW : ∀ m L, HasSum (runW m L) (pk m L)
  | 0, L => by
    have e : runW 0 L = fun v => if v = Fin.elim0 then (if L = 0 then 1 else 0) else 0 := by
      funext v; rw [Subsingleton.elim v Fin.elim0]; simp [runW, eq_comm]
    rw [e]; simp only [pk]; refine hasSum_ite_eq _ _
  | m + 1, L => by
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)).hasSum_iff]
    have hfib : ∀ b : ℕ, HasSum (fun v : Fin m → ℕ => runW (m + 1) L (Fin.cons b v))
        (if b ≤ L then pascal' b * pk m (L - b) else 0) := by
      intro b
      simp only [runW_cons]
      split_ifs
      · refine (hasSum_runW m (L - b)).mul_left _
      · refine hasSum_zero
    have hnn : ∀ p : ℕ × (Fin m → ℕ), 0 ≤ runW (m + 1) L (Fin.consEquiv (fun _ => ℕ) p) := fun p => runW_nonneg _ _ _
    have hout : HasSum (fun b : ℕ => if b ≤ L then pascal' b * pk m (L - b) else 0) (pk (m + 1) L) := by
      have : pk (m + 1) L = ∑ b ∈ range (L + 1), if b ≤ L then pascal' b * pk m (L - b) else 0 := by
        show (∑ kl ∈ antidiagonal L, pascal' kl.1 * pk m kl.2) = _
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => pascal' a * pk m c)]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.mem_range] at hb; rw [if_pos (by omega)]
      rw [this]
      refine hasSum_sum_of_ne_finset_zero fun b hb => ?_
      rw [Finset.mem_range] at hb; rw [if_neg (by omega)]
    have hs : Summable fun p : ℕ × (Fin m → ℕ) => runW (m + 1) L (Fin.consEquiv (fun _ => ℕ) p) := by
      rw [summable_prod_of_nonneg hnn]
      refine ⟨fun b => (hfib b).summable, ?_⟩
      have : (fun b : ℕ => ∑' v : Fin m → ℕ, runW (m + 1) L (Fin.consEquiv (fun _ => ℕ) (b, v))) =
          fun b => if b ≤ L then pascal' b * pk m (L - b) else 0 := funext fun b => (hfib b).tsum_eq
      rw [this]; refine hout.summable
    have ht := hs.tsum_prod
    have : (fun b : ℕ => ∑' v : Fin m → ℕ, runW (m + 1) L (Fin.consEquiv (fun _ => ℕ) (b, v))) =
        fun b => if b ≤ L then pascal' b * pk m (L - b) else 0 := funext fun b => (hfib b).tsum_eq
    simp only [this, hout.tsum_eq] at ht
    simp only [Function.comp_def]
    rw [← ht]; refine hs.hasSum


/-- The run event: `b_{i+1}, …, b_{i+m}` avoid `3` and sum to `L`. -/
def runSet (m L : ℕ) : Set (Fin m → ℕ) := {v | ∑ t, v t = L ∧ ∀ t, v t ≠ 3}

/-- **Law of a run**, at any offset: `P(b_{i+1..i+m} avoid 3, sum L) = Pascal'^{∗m}(L)`. -/
theorem P_run (i m L : ℕ) : P (Rb i m ⁻¹' runSet m L) = ENNReal.ofReal (pk m L) := by
  have h := lintegral_Rb i m ((runSet m L).indicator 1)
  have hA : MeasurableSet (runSet m L) := (Set.to_countable _).measurableSet
  have e : (fun ω => (runSet m L).indicator (1 : (Fin m → ℕ) → ENNReal) (Rb i m ω)) =
      (Rb i m ⁻¹' runSet m L).indicator 1 := by
    funext ω; simp only [Set.indicator, Set.mem_preimage]; rfl
  rw [e, lintegral_indicator_one (hA.preimage (measurable_Rb i m))] at h
  · rw [h, ← (hasSum_runW m L).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (runW_nonneg m L) (hasSum_runW m L).summable]
    refine tsum_congr fun v => ?_
    unfold runW
    by_cases hv : v ∈ runSet m L
    · have hv' : ∑ t, v t = L ∧ ∀ t, v t ≠ 3 := hv
      rw [Set.indicator_of_mem hv, if_pos hv', Pi.one_apply, one_mul,
        ENNReal.ofReal_prod_of_nonneg fun t _ => pascal_nonneg _]
    · have hv' : ¬ (∑ t, v t = L ∧ ∀ t, v t ≠ 3) := hv
      rw [Set.indicator_of_notMem hv, if_neg hv', zero_mul, ENNReal.ofReal_zero]

/-- **Law of a `Hold` block**, at any offset: a run of `m` non-`3` pair sums with total `L`, then `b = 3`, has probability
`hold (m+1) (L+3)`. -/
theorem P_holdBlock (i m L : ℕ) :
    P (Rb i m ⁻¹' runSet m L ∩ {ω | ω (i + m) = 3}) = ENNReal.ofReal (hold (m + 1) (L + 3)) := by
  have hind := indep.indepFun_finset (Finset.Ico i (i + m)) {i + m} (by simp) (fun k => measurable_pi_apply k)
  set φ : (Finset.Ico i (i + m) → ℕ) → (Fin m → ℕ) := fun x t => x ⟨i + t, by simp⟩
  set ψ : (({i + m} : Finset ℕ) → ℕ) → ℕ := fun x => x ⟨i + m, by simp⟩
  have hφ : Measurable φ := by fun_prop
  have hψ : Measurable ψ := by fun_prop
  have hc := hind.comp hφ hψ
  have e1 : Rb i m = φ ∘ fun ω (k : Finset.Ico i (i + m)) => ω k := rfl
  have e2 : (fun ω : ℕ → ℕ => ω (i + m)) = ψ ∘ fun ω (k : ({i + m} : Finset ℕ)) => ω k := rfl
  have hm := hc.measure_inter_preimage_eq_mul (runSet m L) {3} ((Set.to_countable _).measurableSet) (measurableSet_singleton 3)
  rw [← e1, ← e2] at hm
  have e3 : {ω : ℕ → ℕ | ω (i + m) = 3} = (fun ω : ℕ → ℕ => ω (i + m)) ⁻¹' {3} := rfl
  rw [e3, hm, P_run]
  have e4 : (fun ω : ℕ → ℕ => ω (i + m)) ⁻¹' {3} = {ω | ω (i + m) = 3} := rfl
  rw [e4, law_b, ← ENNReal.ofReal_mul (pk_nonneg m L), hold_succ_eq, if_pos (by omega), Nat.add_sub_cancel]
  congr 1; norm_num [pascal]; ring

/-! ## First passage: Tao's Lemma 7.7 union bound (`SESSION 475`) -/

/-- `(i, B_i)` is the origin (`i = 0`) or a renewal point (`b_i = 3`), with `B_i = l''`. -/
def Aset (i l'' : ℕ) : Set (ℕ → ℕ) := {ω | (i = 0 ∨ ω (i - 1) = 3) ∧ B i ω = l''}

/-- A `Hold` block after time `i`: `m` non-`3` pair sums with total `L`, then `b_{i+m+1} = 3`. -/
def Hset (i m L : ℕ) : Set (ℕ → ℕ) := Rb i m ⁻¹' runSet m L ∩ {ω | ω (i + m) = 3}

/-- The first renewal point strictly above level `s` is `(j, l)`. -/
def FP (s j l : ℕ) : Set (ℕ → ℕ) :=
  {ω | 1 ≤ j ∧ ω (j - 1) = 3 ∧ B j ω = l ∧ s < l ∧ ∀ i, 1 ≤ i → i < j → ω (i - 1) = 3 → B i ω ≤ s}

/-- The past and the future of time `i` are independent: `P(A ∩ H) = P(A) P(H)`. -/
theorem P_A_inter_H (i l'' m L : ℕ) : P (Aset i l'' ∩ Hset i m L) = P (Aset i l'') * P (Hset i m L) := by
  have hind := indep.indepFun_finset (range i) (Finset.Ico i (i + m + 1)) (by
    rw [Finset.disjoint_left]; intro k hk hk'; simp at hk hk'; omega) (fun k => measurable_pi_apply k)
  set fS : (ℕ → ℕ) → (range i → ℕ) := fun ω k => ω k
  set fT : (ℕ → ℕ) → (Finset.Ico i (i + m + 1) → ℕ) := fun ω k => ω k
  -- `A` and `H` as preimages
  set A' : Set (range i → ℕ) := {x | (i = 0 ∨ (∃ h : i - 1 ∈ range i, x ⟨i - 1, h⟩ = 3)) ∧ ∑ k, x k = l''}
  set H' : Set (Finset.Ico i (i + m + 1) → ℕ) :=
    {x | (∑ t : Fin m, x ⟨i + t, by simp only [Finset.mem_Ico]; omega⟩ = L ∧ ∀ t : Fin m, x ⟨i + t, by simp only [Finset.mem_Ico]; omega⟩ ≠ 3) ∧
      x ⟨i + m, by simp⟩ = 3}
  have eA : Aset i l'' = fS ⁻¹' A' := by
    ext ω
    simp only [Aset, Set.mem_ofPred_eq, Set.mem_preimage, A', fS, B]
    have hs : ∑ k : range i, ω k = ∑ k ∈ range i, ω k := Finset.sum_coe_sort (range i) ω
    rw [hs]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · refine ⟨Or.inl h1, h2⟩
      · rcases Nat.eq_zero_or_pos i with h0 | h0
        · refine ⟨Or.inl h0, h2⟩
        · refine ⟨Or.inr ⟨by simp; omega, h1⟩, h2⟩
    · rintro ⟨h1 | ⟨_, h1⟩, h2⟩
      · refine ⟨Or.inl h1, h2⟩
      · refine ⟨Or.inr h1, h2⟩
  have eH : Hset i m L = fT ⁻¹' H' := by
    ext ω
    simp only [Hset, runSet, Rb, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, H', fT]
  rw [eA, eH]
  refine hind.measure_inter_preimage_eq_mul _ _ (Set.to_countable _ |>.measurableSet)
    (Set.to_countable _ |>.measurableSet)

/-- **Tao's Lemma 7.7, union bound**: the first renewal point above level `s` is at `(j,l)` only if the last renewal point (or
the origin) before it is at some `(i, l'')` with `l'' ≤ s`, followed by a `Hold` block. Hence
`P(FP) ≤ Σ_{i<j} Σ_{l''≤s} P(A(i,l'')) · hold(j − i, l − l'')`. -/
theorem P_FP_le (s j l : ℕ) :
    P (FP s j l) ≤ ∑ i ∈ range j, ∑ l'' ∈ range (s + 1),
      P (Aset i l'') * ENNReal.ofReal (hold (j - i) (l - l'')) := by
  classical
  have hsub : FP s j l ⊆ ⋃ i ∈ range j, ⋃ l'' ∈ (range (s + 1)).filter (· + 3 ≤ l),
      (Aset i l'' ∩ Hset i (j - 1 - i) (l - l'' - 3)) := by
    rintro ω ⟨hj, h3, hB, hsl, hfirst⟩
    -- the last renewal index before `j` (or `0`)
    obtain ⟨i, hij, hren, hnone⟩ : ∃ i < j, (i = 0 ∨ ω (i - 1) = 3) ∧
        ∀ k, i < k → k < j → 1 ≤ k → ω (k - 1) ≠ 3 := by
      let S := (Finset.range j).filter fun i => 1 ≤ i ∧ ω (i - 1) = 3
      by_cases h : S.Nonempty
      · have hm := Finset.mem_filter.mp (S.max'_mem h)
        refine ⟨S.max' h, Finset.mem_range.mp hm.1, Or.inr hm.2.2, fun k hk1 hk2 hk3 hk => ?_⟩
        have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk2, hk3, hk⟩
        have := S.le_max' k hkS
        omega
      · refine ⟨0, by omega, Or.inl rfl, fun k _ hk2 hk3 hk => h ⟨k, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hk2, hk3, hk⟩⟩⟩
    have hBi : B i ω ≤ s := by
      rcases hren with h0 | h3'
      · rw [h0]; simp [B]
      · rcases Nat.eq_zero_or_pos i with h0 | hpos
        · rw [h0]; simp [B]
        · refine hfirst i hpos hij h3'
    -- the block decomposition of `B j`
    have hsplit : B j ω = B i ω + (∑ t : Fin (j - 1 - i), ω (i + t)) + ω (i + (j - 1 - i)) := by
      have e1 : j = i + (j - 1 - i) + 1 := by omega
      simp only [B]
      conv_lhs => rw [e1]
      rw [Finset.sum_range_succ, Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range (fun t => ω (i + t))]
    have hlast : ω (i + (j - 1 - i)) = 3 := by rw [show i + (j - 1 - i) = j - 1 by omega]; refine h3
    simp only [Set.mem_iUnion, Finset.mem_range, Finset.mem_filter, exists_prop]
    refine ⟨i, hij, B i ω, ⟨by omega, by omega⟩, ⟨hren, rfl⟩, ?_, hlast⟩
    simp only [Set.mem_preimage, runSet, Set.mem_ofPred_eq, Rb]
    refine ⟨by omega, fun t ht => hnone (i + t + 1) (by omega) (by omega) (by omega) (by simpa using ht)⟩
  calc P (FP s j l) ≤ P (⋃ i ∈ range j, ⋃ l'' ∈ (range (s + 1)).filter (· + 3 ≤ l),
          (Aset i l'' ∩ Hset i (j - 1 - i) (l - l'' - 3))) :=
        measure_mono hsub
    _ ≤ ∑ i ∈ range j, P (⋃ l'' ∈ (range (s + 1)).filter (· + 3 ≤ l),
          (Aset i l'' ∩ Hset i (j - 1 - i) (l - l'' - 3))) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ range j, ∑ l'' ∈ (range (s + 1)).filter (· + 3 ≤ l),
          P (Aset i l'' ∩ Hset i (j - 1 - i) (l - l'' - 3)) :=
        Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _
    _ = ∑ i ∈ range j, ∑ l'' ∈ (range (s + 1)).filter (· + 3 ≤ l),
          P (Aset i l'') * ENNReal.ofReal (hold (j - i) (l - l'')) := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun l'' hl'' => ?_
        rw [Finset.mem_range] at hi
        rw [Finset.mem_filter] at hl''
        rw [P_A_inter_H, Hset, P_holdBlock]
        congr 3 <;> omega
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-! ## Renewal density and the overshoot of first passage (`SESSION 476`) -/

/-- Pair sums are `≥ 2`. -/
def G2 : Set (ℕ → ℕ) := {ω | ∀ j, 2 ≤ ω j}

theorem P_G2_compl : P G2ᶜ = 0 := by
  have e : G2ᶜ = ⋃ j, ({ω : ℕ → ℕ | ω j = 0} ∪ {ω | ω j = 1}) := by
    ext ω; simp only [G2, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨j, hj⟩; refine ⟨j, by omega⟩
    · rintro ⟨j, hj⟩; refine ⟨j, by omega⟩
  rw [e]
  refine measure_iUnion_null fun j => measure_union_null ?_ ?_
  · rw [law_b]; norm_num [pascal]
  · rw [law_b]; norm_num [pascal]

theorem B_add_le {ω : ℕ → ℕ} (hω : ω ∈ G2) (i : ℕ) : ∀ k, B i ω + 2 * k ≤ B (i + k) ω
  | 0 => by simp
  | k + 1 => by
    have h := B_add_le hω i k
    have h2 := hω (i + k)
    have e : B (i + (k + 1)) ω = B (i + k) ω + ω (i + k) := by
      simp only [B, ← add_assoc, Finset.sum_range_succ]
    omega

/-- **Renewal density `≤ 1`**: `Σ_i P(B_i = L) ≤ 1`, since `B` increases strictly on `G2`. -/
theorem tsum_P_B_le (L : ℕ) : ∑' i, P {ω | B i ω = L} ≤ 1 := by
  have hG : MeasurableSet G2 := by
    have e : G2 = ⋂ j, (fun ω : ℕ → ℕ => ω j) ⁻¹' Set.Ici 2 := by ext ω; simp [G2]
    rw [e]; refine MeasurableSet.iInter fun j => (measurable_pi_apply j) measurableSet_Ici
  have hmeas : ∀ i, MeasurableSet ({ω : ℕ → ℕ | B i ω = L} ∩ G2) := fun i =>
    ((measurable_B i) (measurableSet_singleton L)).inter hG
  have hdisj : Pairwise (Function.onFun Disjoint fun i => {ω : ℕ → ℕ | B i ω = L} ∩ G2) := by
    intro i i' hii'
    refine Set.disjoint_left.mpr fun ω h h' => ?_
    obtain ⟨h1, hg⟩ := h
    obtain ⟨h1', -⟩ := h'
    simp only [Set.mem_ofPred_eq] at h1 h1'
    rcases lt_or_gt_of_ne hii' with hlt | hlt
    · have := B_add_le hg i (i' - i); rw [Nat.add_sub_cancel' hlt.le] at this; omega
    · have := B_add_le hg i' (i - i'); rw [Nat.add_sub_cancel' hlt.le] at this; omega
  calc ∑' i, P {ω | B i ω = L} = ∑' i, P ({ω | B i ω = L} ∩ G2) :=
        tsum_congr fun i => (measure_inter_conull P_G2_compl).symm
    _ = P (⋃ i, {ω | B i ω = L} ∩ G2) := (measure_iUnion hdisj hmeas).symm
    _ ≤ 1 := prob_le_one

/-- The `Hold` tail in the step count: `Σ_m hold(m+1, L) ≤ C (20/21)^L`. -/
noncomputable def Chold : ℝ := ∑' p : ℕ × ℕ, hold p.1 p.2 * (21 / 20 : ℝ) ^ (p.1 + p.2)

theorem tsum_hold_le (L : ℕ) :
    ∑' m, ENNReal.ofReal (hold (m + 1) L) ≤ ENNReal.ofReal (Chold * (20 / 21) ^ L) := by
  set g : ℕ × ℕ → ℝ := fun p => hold p.1 p.2 * (21 / 20 : ℝ) ^ (p.1 + p.2)
  have hg0 : ∀ p, 0 ≤ g p := fun p => mul_nonneg (hold_nonneg _ _) (by positivity)
  have hpt : ∀ m, hold (m + 1) L ≤ g (m + 1, L) * (20 / 21) ^ L := by
    intro m
    have e : g (m + 1, L) * (20 / 21 : ℝ) ^ L = hold (m + 1) L * (21 / 20 : ℝ) ^ (m + 1) := by
      simp only [g]
      rw [pow_add (21 / 20 : ℝ) (m + 1) L]
      have : (21 / 20 : ℝ) ^ L * (20 / 21) ^ L = 1 := by rw [← mul_pow]; norm_num
      calc _ = hold (m + 1) L * (21 / 20 : ℝ) ^ (m + 1) * ((21 / 20 : ℝ) ^ L * (20 / 21) ^ L) := by ring
        _ = _ := by rw [this, mul_one]
    rw [e]
    refine le_mul_of_one_le_right (hold_nonneg _ _) (one_le_pow₀ (by norm_num))
  have hinj : Function.Injective fun m : ℕ => ((m + 1, L) : ℕ × ℕ) := fun a b h => by
    simpa using congrArg Prod.fst h
  calc ∑' m, ENNReal.ofReal (hold (m + 1) L) ≤ ∑' m, ENNReal.ofReal (g (m + 1, L)) * ENNReal.ofReal ((20 / 21) ^ L) :=
        ENNReal.tsum_le_tsum fun m => by
          rw [← ENNReal.ofReal_mul (hg0 _)]; refine ENNReal.ofReal_le_ofReal (hpt m)
    _ = (∑' m, ENNReal.ofReal (g (m + 1, L))) * ENNReal.ofReal ((20 / 21) ^ L) := ENNReal.tsum_mul_right
    _ ≤ (∑' p, ENNReal.ofReal (g p)) * ENNReal.ofReal ((20 / 21) ^ L) := by
        gcongr; refine ENNReal.tsum_comp_le_tsum_of_injective hinj _
    _ = ENNReal.ofReal (Chold * (20 / 21) ^ L) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hg0 summable_hold_mul_exp, ← ENNReal.ofReal_mul]
        · rfl
        · refine tsum_nonneg hg0

/-- **Tao's Lemma 7.7, overshoot**: the first renewal point above level `s` lands at level `l` with probability
`≤ 21 C (20/21)^{l−s}`, summed over all times `j`. -/
theorem tsum_FP_le (s l : ℕ) (hsl : s < l) :
    ∑' j, P (FP s j l) ≤ ENNReal.ofReal (21 * Chold * (20 / 21) ^ (l - s)) := by
  set a : ℕ → ℕ → ENNReal := fun i l'' => P (Aset i l'')
  set H : ℕ → ℕ → ℕ → ENNReal := fun j i l'' => ENNReal.ofReal (hold (j - i) (l - l''))
  set T : ℕ → ENNReal := fun l'' => ∑' m, ENNReal.ofReal (hold (m + 1) (l - l''))
  have ha : ∀ l'', ∑' i, a i l'' ≤ 1 := fun l'' =>
    (ENNReal.tsum_le_tsum fun i => measure_mono fun ω h => h.2).trans (tsum_P_B_le l'')
  -- the time shift
  have hshift : ∀ i l'', ∑' j, (if i < j then H j i l'' else 0) = T l'' := by
    intro i l''
    rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := i + 1)]
    have h0 : ∑ j ∈ range (i + 1), (if i < j then H j i l'' else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [Finset.mem_range] at hj; rw [if_neg (by omega)]
    rw [h0, zero_add]
    refine tsum_congr fun m => ?_
    rw [if_pos (by omega)]; simp only [H]; congr 2; omega
  calc ∑' j, P (FP s j l)
      ≤ ∑' j, ∑ i ∈ range j, ∑ l'' ∈ range (s + 1), a i l'' * H j i l'' := ENNReal.tsum_le_tsum fun j => P_FP_le s j l
    _ ≤ ∑' j, ∑' i, (if i < j then ∑ l'' ∈ range (s + 1), a i l'' * H j i l'' else 0) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        calc _ = ∑ i ∈ range j, (if i < j then ∑ l'' ∈ range (s + 1), a i l'' * H j i l'' else 0) :=
              Finset.sum_congr rfl fun i hi => by rw [Finset.mem_range] at hi; rw [if_pos hi]
          _ ≤ _ := ENNReal.sum_le_tsum _
    _ = ∑' i, ∑' j, (if i < j then ∑ l'' ∈ range (s + 1), a i l'' * H j i l'' else 0) := ENNReal.tsum_comm
    _ = ∑' i, ∑ l'' ∈ range (s + 1), a i l'' * T l'' := by
        refine tsum_congr fun i => ?_
        have e : ∀ j, (if i < j then ∑ l'' ∈ range (s + 1), a i l'' * H j i l'' else 0) =
            ∑ l'' ∈ range (s + 1), a i l'' * (if i < j then H j i l'' else 0) := by
          intro j; split_ifs <;> simp
        simp only [e]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun l'' _ => ?_
        rw [ENNReal.tsum_mul_left, hshift]
    _ = ∑ l'' ∈ range (s + 1), (∑' i, a i l'') * T l'' := by
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun l'' _ => ENNReal.tsum_mul_right
    _ ≤ ∑ l'' ∈ range (s + 1), ENNReal.ofReal (Chold * (20 / 21) ^ (l - l'')) := by
        refine Finset.sum_le_sum fun l'' _ => ?_
        calc (∑' i, a i l'') * T l'' ≤ 1 * T l'' := by gcongr; refine ha l''
          _ = T l'' := one_mul _
          _ ≤ _ := tsum_hold_le _
    _ = ENNReal.ofReal (∑ l'' ∈ range (s + 1), Chold * (20 / 21) ^ (l - l'')) := by
        have hC : 0 ≤ Chold := tsum_nonneg fun p => mul_nonneg (hold_nonneg _ _) (by positivity)
        refine (ENNReal.ofReal_sum_of_nonneg fun l'' _ => mul_nonneg hC (by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hC : 0 ≤ Chold := tsum_nonneg fun p => mul_nonneg (hold_nonneg _ _) (by positivity)
        rw [← Finset.mul_sum]
        have e : ∑ l'' ∈ range (s + 1), (20 / 21 : ℝ) ^ (l - l'') =
            (20 / 21 : ℝ) ^ (l - s) * ∑ k ∈ range (s + 1), (20 / 21 : ℝ) ^ k := by
          rw [Finset.mul_sum, ← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [← pow_add]; congr 1; omega
        have hg : ∑ k ∈ range (s + 1), (20 / 21 : ℝ) ^ k ≤ 21 := by
          have := geom_sum_Ico_le_of_lt_one (x := (20 / 21 : ℝ)) (m := 0) (n := s + 1) (by norm_num) (by norm_num)
          rw [← Finset.range_eq_Ico] at this
          refine this.trans (by norm_num)
        rw [e]
        calc Chold * ((20 / 21 : ℝ) ^ (l - s) * ∑ k ∈ range (s + 1), (20 / 21 : ℝ) ^ k)
            ≤ Chold * ((20 / 21 : ℝ) ^ (l - s) * 21) := by gcongr
          _ = _ := by ring

/-! ## Chernoff lower tail of B_m (`SESSION 477`) -/

theorem pc_nonneg : ∀ m L, 0 ≤ pc m L
  | 0, L => by unfold pc; split_ifs <;> norm_num
  | m + 1, L => Finset.sum_nonneg fun kl _ => mul_nonneg (pascal_nonneg _) (pc_nonneg m _)

/-- The generating function of B_m: `Σ_L Pascal^{∗m}(L) y^L = (y²/(2−y)²)^m`. -/
theorem hasSum_pc_mul_pow {y : ℝ} (hy0 : 0 ≤ y) (hy : y < 2) :
    ∀ m, HasSum (fun L => pc m L * y ^ L) ((y ^ 2 / (2 - y) ^ 2) ^ m)
  | 0 => by
    have e : (fun L => pc 0 L * y ^ L) = fun L => if L = 0 then (1 : ℝ) else 0 := by
      funext L; simp only [pc]; split_ifs with h
      · subst h; simp
      · simp
    rw [e, pow_zero]; refine hasSum_ite_eq 0 1
  | m + 1 => by
    have h := hasSum_antidiagonal (fun b => mul_nonneg (pascal_nonneg b) (pow_nonneg hy0 b))
      (fun L => mul_nonneg (pc_nonneg m L) (pow_nonneg hy0 L)) (hasSum_pascal_mul_pow hy0 hy) (hasSum_pc_mul_pow hy0 hy m)
    rw [pow_succ, mul_comm ((y ^ 2 / (2 - y) ^ 2) ^ m)]
    have e : (fun N => ∑ kl ∈ antidiagonal N, pascal kl.1 * y ^ kl.1 * (pc m kl.2 * y ^ kl.2)) =
        fun N => pc (m + 1) N * y ^ N := by
      funext N
      simp only [pc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
      rw [← hkl, pow_add]; ring
    rw [e] at h; refine h

/-- `Σ_{L ≤ x} Pascal^{∗m}(L) ≤ (y²/(2−y)²)^m / y^x` for `0 < y ≤ 1`. -/
theorem sum_range_pc_le {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (m x : ℕ) :
    ∑ L ∈ range (x + 1), pc m L ≤ (y ^ 2 / (2 - y) ^ 2) ^ m / y ^ x := by
  have hs := hasSum_pc_mul_pow hy0.le (by linarith) m
  rw [le_div_iff₀ (pow_pos hy0 x), Finset.sum_mul]
  calc ∑ L ∈ range (x + 1), pc m L * y ^ x ≤ ∑ L ∈ range (x + 1), pc m L * y ^ L := by
        refine Finset.sum_le_sum fun L hL => ?_
        rw [Finset.mem_range] at hL
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy0.le hy1 (by omega)) (pc_nonneg m L)
    _ ≤ _ := hs.summable.sum_le_tsum _ (fun L _ => mul_nonneg (pc_nonneg m L) (pow_nonneg hy0.le L)) |>.trans_eq hs.tsum_eq

/-- **Chernoff, lower tail of B_m**: for `0 < y ≤ 1`, `P(B_m ≤ x) ≤ (y²/(2−y)²)^m / y^x`. -/
theorem P_B_le_chernoff {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (m x : ℕ) :
    P {ω | B m ω ≤ x} ≤ ENNReal.ofReal ((y ^ 2 / (2 - y) ^ 2) ^ m / y ^ x) := by
  have e : {ω | B m ω ≤ x} = ⋃ L ∈ range (x + 1), {ω | B m ω = L} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · intro h; refine ⟨B m ω, by omega, rfl⟩
    · rintro ⟨L, hL, h⟩; omega
  rw [e]
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp only [law_B]
  rw [← ENNReal.ofReal_sum_of_nonneg fun L _ => pc_nonneg m L]
  refine ENNReal.ofReal_le_ofReal (sum_range_pc_le hy0 hy1 m x)

/-- An instance: `P(B_m ≤ 3m) ≤ (27/32)^m` (`y = 2/3`). The mean of B_m is 4m. -/
theorem P_B_le_three_mul (m : ℕ) : P {ω | B m ω ≤ 3 * m} ≤ ENNReal.ofReal ((27 / 32) ^ m) := by
  refine (P_B_le_chernoff (y := 2 / 3) (by norm_num) (by norm_num) m (3 * m)).trans_eq ?_
  congr 1
  rw [pow_mul, ← div_pow]; norm_num

/-! ## Uniqueness and exponential moment of first passage (`SESSION 478`) -/

theorem B_congr {ω ω' : ℕ → ℕ} {i : ℕ} (h : ∀ k < i, ω k = ω' k) : B i ω = B i ω' :=
  Finset.sum_congr rfl fun k hk => h k (Finset.mem_range.mp hk)

/-- `FP s j l` is determined by `b_1, …, b_j`. -/
theorem FP_eq_preimage (s j l : ℕ) : FP s j l = R j ⁻¹' (R j '' FP s j l) := by
  refine (Set.subset_preimage_image _ _).antisymm ?_
  rintro ω ⟨ω', ⟨hj, h3, hB, hsl, hf⟩, hR⟩
  have hk : ∀ k < j, ω k = ω' k := fun k hk => (congrFun hR ⟨k, hk⟩).symm
  refine ⟨hj, ?_, ?_, hsl, fun i hi1 hi2 hi3 => ?_⟩
  · rw [hk (j - 1) (by omega)]; refine h3
  · rw [B_congr hk]; refine hB
  · rw [B_congr fun k hki => hk k (by omega)]
    refine hf i hi1 hi2 (by rw [← hk (i - 1) (by omega)]; refine hi3)

theorem measurableSet_FP (s j l : ℕ) : MeasurableSet (FP s j l) := by
  rw [FP_eq_preimage]; refine (measurable_R j) (Set.to_countable _).measurableSet

/-- First passage locations are unique. -/
theorem FP_disjoint (s : ℕ) : Pairwise (Function.onFun Disjoint fun p : ℕ × ℕ => FP s p.1 p.2) := by
  rintro ⟨j, l⟩ ⟨j', l'⟩ hne
  refine Set.disjoint_left.mpr fun ω h h' => hne ?_
  simp only [FP, Set.mem_ofPred_eq] at h h'
  obtain ⟨hj, h3, hB, hsl, hf⟩ := h
  obtain ⟨hj', h3', hB', hsl', hf'⟩ := h'
  rcases lt_trichotomy j j' with h | h | h
  · have := hf' j hj h h3; omega
  · subst h; refine Prod.ext rfl (hB.symm.trans hB')
  · have := hf j' hj' h h3'; omega

theorem tsum_FP_le_one (s : ℕ) : ∑' p : ℕ × ℕ, P (FP s p.1 p.2) ≤ 1 := by
  rw [← measure_iUnion (FP_disjoint s) fun p => measurableSet_FP s p.1 p.2]
  refine prob_le_one

theorem P_FP_eq_zero {s j l : ℕ} (h : l < 2 * j) : P (FP s j l) = 0 := by
  rw [← measure_inter_conull (s := FP s j l) P_G2_compl]
  have : FP s j l ∩ G2 = ∅ := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨-, -, hB, -⟩ hg
    have := B_add_le hg 0 j
    simp only [B, Finset.range_zero, Finset.sum_empty, zero_add] at this
    simp only [B] at hB; omega
  rw [this, measure_empty]

theorem tsum_FP_eq_zero {s l : ℕ} (h : l ≤ s) : ∑' j, P (FP s j l) = 0 :=
  ENNReal.tsum_eq_zero.mpr fun j => by
    have : FP s j l = ∅ := by ext ω; simp only [FP, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
    rw [this, measure_empty]

theorem exp_le_one_add {x : ℝ} : Real.exp x ≤ 1 + x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x]

/-- **Exponential moment of the first-passage time** (the input of Tao's Case 2 of Prop 7.8): for `η ≥ 0` with
`e^{η/2} · 20/21 ≤ 41/42`, `E[e^{η j_FP}] ≤ 1 + 882 · 21 C · η (s+1) e^{ηs/2}`. It uses B_j ≥ 2j, so j ≤ l/2, together with the
overshoot bound `tsum_FP_le`. -/
theorem tsum_FP_exp_le (s : ℕ) {η : ℝ} (hη : 0 ≤ η) (hρ : Real.exp (η / 2) * (20 / 21) ≤ 41 / 42) :
    ∑' p : ℕ × ℕ, P (FP s p.1 p.2) * ENNReal.ofReal (Real.exp (η * p.1)) ≤
      1 + ENNReal.ofReal (882 * (21 * Chold) * η * (s + 1) * Real.exp (η * s / 2)) := by
  have hC : 0 ≤ Chold := tsum_nonneg fun p => mul_nonneg (hold_nonneg _ _) (by positivity)
  set X : ℕ → ℝ := fun l => η * (l / 2) * Real.exp (η * (l / 2))
  have hX0 : ∀ l, 0 ≤ X l := fun l => by positivity
  -- pointwise
  have hpt : ∀ p : ℕ × ℕ, P (FP s p.1 p.2) * ENNReal.ofReal (Real.exp (η * p.1)) ≤
      P (FP s p.1 p.2) * (1 + ENNReal.ofReal (X p.2)) := by
    rintro ⟨j, l⟩
    by_cases h : l < 2 * j
    · simp only; rw [P_FP_eq_zero h, zero_mul, zero_mul]
    · gcongr
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (hX0 l)]
      refine ENNReal.ofReal_le_ofReal (exp_le_one_add.trans ?_)
      have hjl : (j : ℝ) ≤ l / 2 := by
        have : (2 * j : ℝ) ≤ l := by exact_mod_cast (not_lt.mp h)
        linarith
      have hm : η * j ≤ η * (l / 2) := mul_le_mul_of_nonneg_left hjl hη
      have := mul_le_mul hm (Real.exp_le_exp.mpr hm) (Real.exp_pos _).le (by positivity)
      simp only [X]; linarith
  -- the overshoot sum
  have hY : ∑' l, (∑' j, P (FP s j l)) * ENNReal.ofReal (X l) ≤
      ENNReal.ofReal (882 * (21 * Chold) * η * (s + 1) * Real.exp (η * s / 2)) := by
    rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := s + 1)]
    have h0 : ∑ l ∈ range (s + 1), (∑' j, P (FP s j l)) * ENNReal.ofReal (X l) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [Finset.mem_range] at hl; rw [tsum_FP_eq_zero (by omega), zero_mul]
    rw [h0, zero_add]
    set ρ : ℝ := 41 / 42
    set K : ℝ := 21 * Chold * η * Real.exp (η * s / 2) * (s + 1) / 2
    have hK : 0 ≤ K := by positivity
    have hterm : ∀ d : ℕ, (∑' j, P (FP s j (d + (s + 1)))) * ENNReal.ofReal (X (d + (s + 1))) ≤
        ENNReal.ofReal (K * ((d + 1 : ℕ) * ρ ^ (d + 1))) := by
      intro d
      refine (mul_le_mul_of_nonneg_right (tsum_FP_le s _ (by omega)) (zero_le)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : d + (s + 1) - s = d + 1 := by omega
      rw [e1]
      simp only [X, K, ρ]
      push_cast
      have hq : Real.exp (η * ((d + (s + 1) : ℝ) / 2)) = Real.exp (η * s / 2) * Real.exp (η / 2) ^ (d + 1) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      rw [hq]
      have hr : (20 / 21 : ℝ) ^ (d + 1) * Real.exp (η / 2) ^ (d + 1) ≤ (41 / 42) ^ (d + 1) := by
        rw [← mul_pow, mul_comm]; refine pow_le_pow_left₀ (by positivity) hρ _
      have hsd : ((d : ℝ) + (s + 1)) / 2 ≤ (s + 1) * (d + 1) / 2 := by
        have : (0 : ℝ) ≤ s := by positivity
        have : (0 : ℝ) ≤ d := by positivity
        nlinarith
      have hE : 0 ≤ Real.exp (η * s / 2) := (Real.exp_pos _).le
      calc 21 * Chold * (20 / 21) ^ (d + 1) * (η * ((d + (s + 1)) / 2) *
            (Real.exp (η * s / 2) * Real.exp (η / 2) ^ (d + 1)))
          = 21 * Chold * η * Real.exp (η * s / 2) * (((d : ℝ) + (s + 1)) / 2) *
            ((20 / 21 : ℝ) ^ (d + 1) * Real.exp (η / 2) ^ (d + 1)) := by ring
        _ ≤ 21 * Chold * η * Real.exp (η * s / 2) * ((s + 1) * (d + 1) / 2) * ((41 / 42) ^ (d + 1)) := by
            gcongr
        _ = _ := by ring
    have hgeo : HasSum (fun n : ℕ => (n : ℝ) * ρ ^ n) (ρ / (1 - ρ) ^ 2) :=
      hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num [ρ])
    have hgeo' : HasSum (fun d : ℕ => ((d + 1 : ℕ) : ℝ) * ρ ^ (d + 1)) (ρ / (1 - ρ) ^ 2) := by
      have := (hasSum_nat_add_iff' 1).mpr hgeo
      simpa using this
    calc ∑' d, (∑' j, P (FP s j (d + (s + 1)))) * ENNReal.ofReal (X (d + (s + 1)))
        ≤ ∑' d : ℕ, ENNReal.ofReal (K * ((d + 1 : ℕ) * ρ ^ (d + 1))) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (K * (ρ / (1 - ρ) ^ 2)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => by positivity) (hgeo'.mul_left K).summable,
            (hgeo'.mul_left K).tsum_eq]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : ρ / (1 - ρ) ^ 2 ≤ 1764 := by norm_num [ρ]
          calc K * (ρ / (1 - ρ) ^ 2) ≤ K * 1764 := mul_le_mul_of_nonneg_left this hK
            _ = _ := by simp only [K]; ring
  calc ∑' p : ℕ × ℕ, P (FP s p.1 p.2) * ENNReal.ofReal (Real.exp (η * p.1))
      ≤ ∑' p : ℕ × ℕ, P (FP s p.1 p.2) * (1 + ENNReal.ofReal (X p.2)) := ENNReal.tsum_le_tsum hpt
    _ = ∑' p : ℕ × ℕ, P (FP s p.1 p.2) + ∑' p : ℕ × ℕ, P (FP s p.1 p.2) * ENNReal.ofReal (X p.2) := by
        simp only [mul_add, mul_one]; refine ENNReal.tsum_add
    _ ≤ 1 + ∑' l, (∑' j, P (FP s j l)) * ENNReal.ofReal (X l) := by
        gcongr
        · refine tsum_FP_le_one s
        · rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
          refine le_of_eq (tsum_congr fun l => ?_)
          simp only; refine ENNReal.tsum_mul_right
    _ ≤ _ := by gcongr

/-! ## Late first passage (`SESSION 479`) -/

/-- The `Hold` mass in the step count: `Σ_L hold(m, L)`. -/
theorem tsum_ofReal_hold_shift (m l'' : ℕ) :
    ∑' l, ENNReal.ofReal (hold m (l - l'')) = ∑' L, ENNReal.ofReal (hold m L) := by
  have h0 : ∀ L, L < 3 → hold m L = 0 := by
    intro L hL
    rcases m with _ | m
    · rfl
    · rw [hold_succ_eq, if_neg (by omega)]
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := l'')]
  have hz : ∑ l ∈ range l'', ENNReal.ofReal (hold m (l - l'')) = 0 :=
    Finset.sum_eq_zero fun l hl => by
      rw [Finset.mem_range] at hl; rw [show l - l'' = 0 by omega, h0 0 (by omega), ENNReal.ofReal_zero]
  rw [hz, zero_add]; refine tsum_congr fun L => by rw [Nat.add_sub_cancel]

theorem tsum_ofReal_hold_succ (m : ℕ) : ∑' L, ENNReal.ofReal (hold (m + 1) L) = ENNReal.ofReal (1 / 4 * (3 / 4) ^ m) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (hold_nonneg _) (hasSum_hold m).summable, (hasSum_hold m).tsum_eq]

/-- **Late first passage** (the input of Tao's Case 3 of Prop 7.8): for `i₀ ≤ J` and `0 < y ≤ 1` with `ρ = y²/(2−y)² < 1`,
`P(j_FP ≥ J) ≤ ρ^{i₀}/((1−ρ) y^s) + (s+1)(3/4)^{J−i₀}`. Split at the last renewal point `i`. If `i ≥ i₀`, then `B_i ≤ s`, which is a
Chernoff event. If `i < i₀`, then the last `Hold` block lasts `≥ J − i₀` steps. -/
theorem tsum_FP_late_le (s J i0 : ℕ) (hi0 : i0 ≤ J) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hρ : y ^ 2 / (2 - y) ^ 2 < 1) :
    ∑' j, ∑' l, (if J ≤ j then P (FP s j l) else 0) ≤
      ENNReal.ofReal ((y ^ 2 / (2 - y) ^ 2) ^ i0 / (1 - y ^ 2 / (2 - y) ^ 2) / y ^ s + (s + 1) * (3 / 4) ^ (J - i0)) := by
  set ρ : ℝ := y ^ 2 / (2 - y) ^ 2 with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  set a : ℕ → ℕ → ENNReal := fun i l'' => P (Aset i l'')
  set W : ℕ → ENNReal := fun m => ∑' L, ENNReal.ofReal (hold m L)
  set c : ENNReal := ENNReal.ofReal ((3 / 4) ^ (J - i0))
  -- the inner sum over `j ≥ J`, `j > i`
  set D : ℕ → ENNReal := fun i => ∑' j, (if i < j ∧ J ≤ j then W (j - i) else 0)
  have hD1 : ∀ i, D i ≤ 1 := by
    intro i
    simp only [D]
    rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := i + 1)]
    have hz : ∑ j ∈ range (i + 1), (if i < j ∧ J ≤ j then W (j - i) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [Finset.mem_range] at hj; rw [if_neg (by omega)]
    rw [hz, zero_add]
    calc ∑' m, (if i < m + (i + 1) ∧ J ≤ m + (i + 1) then W (m + (i + 1) - i) else 0)
        ≤ ∑' m, ENNReal.ofReal (1 / 4 * (3 / 4) ^ m) := ENNReal.tsum_le_tsum fun m => by
          split_ifs
          · simp only [W]; rw [show m + (i + 1) - i = m + 1 by omega, tsum_ofReal_hold_succ]
          · exact zero_le
      _ = 1 := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _),
            tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
  have hDc : ∀ i, i < i0 → D i ≤ c := by
    intro i hi
    simp only [D]
    rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := J - i0 + (i + 1))]
    have hz : ∑ j ∈ range (J - i0 + (i + 1)), (if i < j ∧ J ≤ j then W (j - i) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [Finset.mem_range] at hj; rw [if_neg (by omega)]
    rw [hz, zero_add]
    calc ∑' d, (if i < d + (J - i0 + (i + 1)) ∧ J ≤ d + (J - i0 + (i + 1)) then
            W (d + (J - i0 + (i + 1)) - i) else 0)
        ≤ ∑' d, ENNReal.ofReal (1 / 4 * (3 / 4) ^ (d + (J - i0))) := ENNReal.tsum_le_tsum fun d => by
          split_ifs
          · simp only [W]
            rw [show d + (J - i0 + (i + 1)) - i = (d + (J - i0)) + 1 by omega, tsum_ofReal_hold_succ]
          · exact zero_le
      _ = c := by
          have hs : HasSum (fun d : ℕ => 1 / 4 * (3 / 4 : ℝ) ^ (d + (J - i0))) ((3 / 4) ^ (J - i0)) := by
            have h := ((hasSum_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
              (1 / 4 * (3 / 4) ^ (J - i0)))
            have e1 : (fun d : ℕ => 1 / 4 * (3 / 4 : ℝ) ^ (d + (J - i0))) =
                fun d => 1 / 4 * (3 / 4) ^ (J - i0) * (3 / 4) ^ d := by funext d; rw [pow_add]; ring
            have e2 : (1 / 4 * (3 / 4 : ℝ) ^ (J - i0) * (1 - 3 / 4)⁻¹) = (3 / 4) ^ (J - i0) := by
              rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num]; ring
            rw [e2] at h; rw [e1]; refine h
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => by positivity) hs.summable, hs.tsum_eq]
  -- the main chain
  have hFP : ∀ j l, (if J ≤ j then P (FP s j l) else 0) ≤
      ∑' i, ∑ l'' ∈ range (s + 1), a i l'' * (if i < j ∧ J ≤ j then ENNReal.ofReal (hold (j - i) (l - l'')) else 0) := by
    intro j l
    split_ifs with hJ
    · refine (P_FP_le s j l).trans ?_
      calc ∑ i ∈ range j, ∑ l'' ∈ range (s + 1), a i l'' * ENNReal.ofReal (hold (j - i) (l - l''))
          = ∑ i ∈ range j, ∑ l'' ∈ range (s + 1), a i l'' *
              (if i < j ∧ J ≤ j then ENNReal.ofReal (hold (j - i) (l - l'')) else 0) :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun l'' _ => by
              rw [Finset.mem_range] at hi; rw [if_pos ⟨hi, hJ⟩]
        _ ≤ _ := ENNReal.sum_le_tsum _
    · exact zero_le
  have ha : ∀ l'', ∑' i, a i l'' ≤ 1 := fun l'' =>
    (ENNReal.tsum_le_tsum fun i => measure_mono fun ω h => h.2).trans (tsum_P_B_le l'')
  have hinner : ∀ i j, ∑' l, ∑ l'' ∈ range (s + 1), a i l'' *
      (if i < j ∧ J ≤ j then ENNReal.ofReal (hold (j - i) (l - l'')) else 0) =
      ∑ l'' ∈ range (s + 1), a i l'' * (if i < j ∧ J ≤ j then W (j - i) else 0) := by
    intro i j
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine Finset.sum_congr rfl fun l'' _ => ?_
    rw [ENNReal.tsum_mul_left]
    split_ifs
    · rw [tsum_ofReal_hold_shift]
    · simp
  set V : ℕ → ENNReal := fun i => if i0 ≤ i then ENNReal.ofReal (ρ ^ i / y ^ s) else 0
  have hpt : ∀ i, ∑ l'' ∈ range (s + 1), a i l'' * D i ≤ V i + ∑ l'' ∈ range (s + 1), a i l'' * c := by
    intro i
    by_cases hi : i0 ≤ i
    · refine le_trans ?_ le_self_add
      simp only [V, if_pos hi]
      calc ∑ l'' ∈ range (s + 1), a i l'' * D i ≤ ∑ l'' ∈ range (s + 1), P {ω | B i ω = l''} :=
            Finset.sum_le_sum fun l'' _ => by
              calc a i l'' * D i ≤ a i l'' * 1 := by gcongr; refine hD1 i
                _ = a i l'' := mul_one _
                _ ≤ _ := measure_mono fun ω h => h.2
        _ = ENNReal.ofReal (∑ l'' ∈ range (s + 1), pc i l'') := by
            simp only [law_B]; rw [ENNReal.ofReal_sum_of_nonneg fun L _ => pc_nonneg i L]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (sum_range_pc_le hy0 hy1 i s)
    · refine le_trans ?_ le_add_self
      refine Finset.sum_le_sum fun l'' _ => ?_
      gcongr; refine hDc i (by omega)
  have hV : ∑' i, V i = ENNReal.ofReal (ρ ^ i0 / (1 - ρ) / y ^ s) := by
    simp only [V]
    rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := i0)]
    have hz : ∑ i ∈ range i0, (if i0 ≤ i then ENNReal.ofReal (ρ ^ i / y ^ s) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [Finset.mem_range] at hi; rw [if_neg (by omega)]
    rw [hz, zero_add]
    have hs : HasSum (fun d : ℕ => ρ ^ (d + i0) / y ^ s) (ρ ^ i0 / (1 - ρ) / y ^ s) := by
      have h := (hasSum_geometric_of_lt_one hρ0 hρ).mul_left (ρ ^ i0 / y ^ s)
      have e1 : (fun d : ℕ => ρ ^ (d + i0) / y ^ s) = fun d => ρ ^ i0 / y ^ s * ρ ^ d := by
        funext d; rw [pow_add]; ring
      have e2 : ρ ^ i0 / y ^ s * (1 - ρ)⁻¹ = ρ ^ i0 / (1 - ρ) / y ^ s := by ring
      rw [e2] at h; rw [e1]; refine h
    rw [show (∑' d, if i0 ≤ d + i0 then ENNReal.ofReal (ρ ^ (d + i0) / y ^ s) else 0) =
        ∑' d, ENNReal.ofReal (ρ ^ (d + i0) / y ^ s) from tsum_congr fun d => by rw [if_pos (by omega)]]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => by positivity) hs.summable, hs.tsum_eq]
  calc ∑' j, ∑' l, (if J ≤ j then P (FP s j l) else 0)
      ≤ ∑' j, ∑' l, ∑' i, ∑ l'' ∈ range (s + 1), a i l'' *
          (if i < j ∧ J ≤ j then ENNReal.ofReal (hold (j - i) (l - l'')) else 0) :=
        ENNReal.tsum_le_tsum fun j => ENNReal.tsum_le_tsum fun l => hFP j l
    _ = ∑' j, ∑' i, ∑' l, ∑ l'' ∈ range (s + 1), a i l'' *
          (if i < j ∧ J ≤ j then ENNReal.ofReal (hold (j - i) (l - l'')) else 0) :=
        tsum_congr fun j => ENNReal.tsum_comm
    _ = ∑' i, ∑' j, ∑' l, ∑ l'' ∈ range (s + 1), a i l'' *
          (if i < j ∧ J ≤ j then ENNReal.ofReal (hold (j - i) (l - l'')) else 0) := ENNReal.tsum_comm
    _ = ∑' i, ∑ l'' ∈ range (s + 1), a i l'' * D i := by
        refine tsum_congr fun i => ?_
        simp only [hinner]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun l'' _ => ?_
        rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' i, (V i + ∑ l'' ∈ range (s + 1), a i l'' * c) := ENNReal.tsum_le_tsum hpt
    _ = ∑' i, V i + ∑ l'' ∈ range (s + 1), (∑' i, a i l'') * c := by
        rw [ENNReal.tsum_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        congr 1
        refine Finset.sum_congr rfl fun l'' _ => ENNReal.tsum_mul_right
    _ ≤ ENNReal.ofReal (ρ ^ i0 / (1 - ρ) / y ^ s) + ∑ l'' ∈ range (s + 1), 1 * c := by
        rw [hV]; gcongr with l'' _; refine ha l''
    _ = _ := by
        simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, c]
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [← ENNReal.ofReal_natCast]; push_cast; rfl

/-! ## Strong Markov at first passage (`SESSION 480`) -/

open Riemann.Collatz.Tao.Black

/-- The step-factor product along the walk `ω` from offset `o`, starting at grid point `(j, l)`, for `K` steps. -/
noncomputable def wpath (ε : ℝ) (φ : ℤ → ℤ → ℝ) : ℕ → ℤ → ℤ → ℕ → (ℕ → ℕ) → ℝ
  | 0, _, _, _, _ => 1
  | K + 1, j, l, o, ω => cwb ε φ j l (ω o) * wpath ε φ K (j + 1) (l + ω o) (o + 1) ω

theorem wpath_eq_wprod (ε : ℝ) (φ : ℤ → ℤ → ℝ) :
    ∀ K j l o ω, wpath ε φ K j l o ω = wprod ε φ K j l (Rb o K ω)
  | 0, _, _, _, _ => rfl
  | K + 1, j, l, o, ω => by
    simp only [wpath, wprod]
    have h0 : Rb o (K + 1) ω 0 = ω o := by simp [Rb]
    have ht : Fin.tail (Rb o (K + 1) ω) = Rb (o + 1) K ω := by
      funext t; simp only [Fin.tail, Rb, Fin.val_succ]; congr 1; omega
    rw [h0, ht, wpath_eq_wprod ε φ K]

theorem wpath_bounds {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) (K : ℕ) (j l : ℤ) (o : ℕ)
    (ω : ℕ → ℕ) : 0 ≤ wpath ε φ K j l o ω ∧ wpath ε φ K j l o ω ≤ 1 := by
  rw [wpath_eq_wprod]; refine wprod_bounds hε hε1 φ K j l _

/-- Splitting a path product at step `a`. -/
theorem wpath_split (ε : ℝ) (φ : ℤ → ℤ → ℝ) (b : ℕ) :
    ∀ a j l o ω, wpath ε φ (a + b) j l o ω =
      wpath ε φ a j l o ω * wpath ε φ b (j + a) (l + ((∑ t ∈ range a, ω (o + t) : ℕ) : ℤ)) (o + a) ω
  | 0, j, l, o, ω => by simp [wpath]
  | a + 1, j, l, o, ω => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [wpath]
    rw [wpath_split ε φ b a (j + 1) (l + ω o) (o + 1) ω, mul_assoc]
    congr 3
    · push_cast; ring
    · rw [Finset.sum_range_succ']; push_cast
      have : ∀ t, o + 1 + t = o + (t + 1) := fun t => by omega
      simp only [this, add_zero]; ring
    · omega

theorem measurable_wpath (ε : ℝ) (φ : ℤ → ℤ → ℝ) (K : ℕ) (j l : ℤ) (o : ℕ) : Measurable (wpath ε φ K j l o) := by
  have e : wpath ε φ K j l o = (wprod ε φ K j l) ∘ Rb o K := funext fun ω => wpath_eq_wprod ε φ K j l o ω
  rw [e]; refine (measurable_of_countable _).comp (measurable_Rb o K)

/-- **`QG` at any offset**: `E_P[wpath K j l o] = QG K j l`. -/
theorem lintegral_wpath {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) (K : ℕ) (j l : ℤ) (o : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (wpath ε φ K j l o ω) ∂P = ENNReal.ofReal (QG ε φ K j l) := by
  simp only [wpath_eq_wprod]
  rw [lintegral_Rb o K (fun v => ENNReal.ofReal (wprod ε φ K j l v)),
    ← (hasSum_pathW hε hε1 φ K j l).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (pathW_nonneg hε hε1 φ K j l) (hasSum_pathW hε hε1 φ K j l).summable]
  refine tsum_congr fun v => ?_
  rw [pathW_eq, ENNReal.ofReal_mul (Finset.prod_nonneg fun t _ => pascal_nonneg _),
    ENNReal.ofReal_prod_of_nonneg fun t _ => pascal_nonneg _, mul_comm]


/-- The past `b_1..b_{j'}` and the block `b_{j'+1..j'+n}` are independent. -/
theorem indepFun_R_Rb (j' n : ℕ) : IndepFun (R j') (Rb j' n) P := by
  have hind := indep.indepFun_finset (range j') (Finset.Ico j' (j' + n)) (by
    rw [Finset.disjoint_left]; intro k hk hk'; simp at hk hk'; omega) (fun k => measurable_pi_apply k)
  set φ1 : (range j' → ℕ) → (Fin j' → ℕ) := fun x t => x ⟨t, by simp⟩
  set φ2 : (Finset.Ico j' (j' + n) → ℕ) → (Fin n → ℕ) := fun x t => x ⟨j' + t, by simp⟩
  have h1 : Measurable φ1 := by fun_prop
  have h2 : Measurable φ2 := by fun_prop
  refine hind.comp h1 h2

/-- **Strong Markov at first passage** (the inequality behind Tao's (7.45)): with `U` the event that first passage over `s`
happens by step `K`,
`QG K j l ≤ Σ_{j' ≤ K} Σ_{l'} P(FP s j' l') · c(j+j'−1, l+l'−3) · QG (K − j') (j + j') (l + l') + P(Uᶜ)`. The step factors before
first passage are dropped (they are `≤ 1`), except the last, the `b = 3` step into the first-passage point. The walk after it is a fresh
walk. -/
theorem QG_le_FP {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) (K : ℕ) (j l : ℤ) (s : ℕ) :
    ENNReal.ofReal (QG ε φ K j l) ≤
      ∑ j' ∈ range (K + 1), ∑' l' : ℕ, P (FP s j' l') *
          ENNReal.ofReal (cw ε φ (j + j' - 1) (l + l' - 3) * QG ε φ (K - j') (j + j') (l + l')) +
        P (⋃ j' ∈ range (K + 1), ⋃ l' : ℕ, FP s j' l')ᶜ := by
  set U := ⋃ j' ∈ range (K + 1), ⋃ l' : ℕ, FP s j' l'
  have hU : MeasurableSet U :=
    MeasurableSet.biUnion (Set.to_countable _) fun j' _ => MeasurableSet.iUnion fun l' => measurableSet_FP s j' l'
  set g : ℕ → ℕ → (ℕ → ℕ) → ENNReal := fun j' l' ω =>
    (FP s j' l').indicator 1 ω *
      (ENNReal.ofReal (cw ε φ (j + j' - 1) (l + l' - 3)) * ENNReal.ofReal (wpath ε φ (K - j') (j + j') (l + l') j' ω))
  have hgm : ∀ j' l', Measurable (g j' l') := fun j' l' =>
    (measurable_one.indicator (measurableSet_FP s j' l')).mul
      (measurable_const.mul (measurable_wpath ε φ _ _ _ _).ennreal_ofReal)
  -- pointwise domination
  have hpt : ∀ ω, ENNReal.ofReal (wpath ε φ K j l 0 ω) ≤
      ∑ j' ∈ range (K + 1), ∑' l' : ℕ, g j' l' ω + Uᶜ.indicator 1 ω := by
    intro ω
    by_cases hω : ω ∈ U
    · refine le_trans ?_ le_self_add
      simp only [U, Set.mem_iUnion, Finset.mem_range, exists_prop] at hω
      obtain ⟨j', hj', l', hFP⟩ := hω
      have hsplit := wpath_split ε φ (K - j') j' j l 0 ω
      rw [show j' + (K - j') = K by omega] at hsplit
      have hB : (∑ t ∈ range j', ω (0 + t)) = l' := by
        simp only [zero_add]; refine hFP.2.2.1
      rw [hB] at hsplit
      simp only [zero_add] at hsplit
      calc ENNReal.ofReal (wpath ε φ K j l 0 ω) ≤ g j' l' ω := by
            simp only [g, Set.indicator_of_mem hFP, Pi.one_apply, one_mul]
            rw [← ENNReal.ofReal_mul (cw_bounds hε hε1 φ _ _).1]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hsplit]
            -- keep the last factor of the first `j'` steps: the `b = 3` step into the first-passage point
            obtain ⟨hj1, h3, hBj, -, -⟩ := hFP
            have hs2 := wpath_split ε φ 1 (j' - 1) j l 0 ω
            rw [show j' - 1 + 1 = j' by omega] at hs2
            have hB' : ((∑ t ∈ range (j' - 1), ω (0 + t) : ℕ) : ℤ) = (l' : ℤ) - 3 := by
              have e1 : B j' ω = B (j' - 1) ω + ω (j' - 1) := by
                rw [show j' = (j' - 1) + 1 by omega]; simp only [B, Finset.sum_range_succ, Nat.add_sub_cancel]
              simp only [zero_add]
              have : B (j' - 1) ω + 3 = l' := by rw [← h3, ← e1]; refine hBj
              simp only [B] at this; omega
            rw [hB'] at hs2
            have hw1 : wpath ε φ 1 (j + ((j' - 1 : ℕ) : ℤ)) (l + ((l' : ℤ) - 3)) (0 + (j' - 1)) ω =
                cw ε φ (j + j' - 1) (l + l' - 3) := by
              simp only [wpath, mul_one, zero_add, h3, cwb, if_true]
              congr 1
              · push_cast [Nat.cast_sub hj1]; ring
              · ring
            rw [hs2, hw1]
            have h1 := wpath_bounds hε hε1 φ (j' - 1) j l 0 ω
            have h2 := wpath_bounds hε hε1 φ (K - j') (j + j') (l + l') j' ω
            have hc := cw_bounds hε hε1 φ (j + j' - 1) (l + l' - 3)
            calc _ ≤ 1 * cw ε φ (j + j' - 1) (l + l' - 3) * wpath ε φ (K - j') (j + j') (l + l') j' ω :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1.2 hc.1) h2.1
              _ = _ := by ring
        _ ≤ ∑' l'' : ℕ, g j' l'' ω := ENNReal.le_tsum l'
        _ ≤ _ := Finset.single_le_sum (f := fun j'' => ∑' l'' : ℕ, g j'' l'' ω) (fun _ _ => zero_le)
            (Finset.mem_range.mpr (by omega))
    · refine le_trans ?_ le_add_self
      rw [Set.indicator_of_mem (Set.mem_compl hω), Pi.one_apply, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (wpath_bounds hε hε1 φ K j l 0 ω).2
  -- each term factorizes
  have hterm : ∀ j' l', j' ≤ K → ∫⁻ ω, g j' l' ω ∂P =
      P (FP s j' l') * ENNReal.ofReal (cw ε φ (j + j' - 1) (l + l' - 3) * QG ε φ (K - j') (j + j') (l + l')) := by
    intro j' l' hj'
    have eF := FP_eq_preimage s j' l'
    have hf : (fun ω => (FP s j' l').indicator (1 : (ℕ → ℕ) → ENNReal) ω) =
        ((R j' '' FP s j' l').indicator 1) ∘ R j' := by
      funext ω; simp only [Function.comp_apply]
      by_cases h : ω ∈ FP s j' l'
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (by rw [eF] at h; refine h)]; rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by rw [eF] at h; refine h)]
    have hg : (fun ω => ENNReal.ofReal (wpath ε φ (K - j') (j + j') (l + l') j' ω)) =
        (fun v => ENNReal.ofReal (wprod ε φ (K - j') (j + j') (l + l') v)) ∘ Rb j' (K - j') := by
      funext ω; simp only [Function.comp_apply, wpath_eq_wprod]
    have hind : IndepFun (fun ω => (FP s j' l').indicator (1 : (ℕ → ℕ) → ENNReal) ω)
        (fun ω => ENNReal.ofReal (wpath ε φ (K - j') (j + j') (l + l') j' ω)) P := by
      rw [hf, hg]; refine (indepFun_R_Rb j' (K - j')).comp (measurable_of_countable _) (measurable_of_countable _)
    simp only [g, mul_left_comm ((FP s j' l').indicator (1 : (ℕ → ℕ) → ENNReal) _)]
    have hm : Measurable fun ω => (FP s j' l').indicator (1 : (ℕ → ℕ) → ENNReal) ω *
        ENNReal.ofReal (wpath ε φ (K - j') (j + j') (l + l') j' ω) :=
      (measurable_one.indicator (measurableSet_FP s j' l')).mul (measurable_wpath ε φ _ _ _ _).ennreal_ofReal
    rw [lintegral_const_mul _ hm,
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      (measurable_one.indicator (measurableSet_FP s j' l')).aemeasurable
      (measurable_wpath ε φ _ _ _ _).ennreal_ofReal.aemeasurable hind,
      lintegral_indicator_one (measurableSet_FP s j' l'), lintegral_wpath hε hε1,
      ENNReal.ofReal_mul (cw_bounds hε hε1 φ _ _).1]
    ring
  calc ENNReal.ofReal (QG ε φ K j l) = ∫⁻ ω, ENNReal.ofReal (wpath ε φ K j l 0 ω) ∂P := (lintegral_wpath hε hε1 φ K j l 0).symm
    _ ≤ ∫⁻ ω, (∑ j' ∈ range (K + 1), ∑' l' : ℕ, g j' l' ω + Uᶜ.indicator 1 ω) ∂P := lintegral_mono hpt
    _ = ∫⁻ ω, ∑ j' ∈ range (K + 1), ∑' l' : ℕ, g j' l' ω ∂P + ∫⁻ ω, Uᶜ.indicator 1 ω ∂P :=
        lintegral_add_right _ (measurable_one.indicator hU.compl)
    _ = _ := by
        rw [lintegral_indicator_one hU.compl, lintegral_finsetSum' _ fun j' _ =>
          (Measurable.tsum fun l' => hgm j' l').aemeasurable]
        congr 1
        refine Finset.sum_congr rfl fun j' hj' => ?_
        rw [Finset.mem_range] at hj'
        rw [lintegral_tsum fun l' => (hgm j' l').aemeasurable]
        refine tsum_congr fun l' => hterm j' l' (by omega)

/-! ## First passage happens almost surely (`SESSION 482`) -/

/-- No `b = 3` among `b_{k+1}, …, b_{k+n}` has probability `(3/4)^n`. -/
theorem P_no_three (k n : ℕ) : P {ω | ∀ t < n, ω (k + t) ≠ 3} = ENNReal.ofReal ((3 / 4) ^ n) := by
  have e : {ω : ℕ → ℕ | ∀ t < n, ω (k + t) ≠ 3} = ⋃ L, Rb k n ⁻¹' runSet n L := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, runSet, Rb]
    constructor
    · intro h; refine ⟨_, rfl, fun t => h t t.2⟩
    · rintro ⟨L, -, h⟩ t ht; refine h ⟨t, ht⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun L => Rb k n ⁻¹' runSet n L) := by
    intro L L' hLL'
    refine Set.disjoint_left.mpr fun ω h h' => hLL' ?_
    simp only [Set.mem_preimage, runSet, Set.mem_ofPred_eq] at h h'
    rw [← h.1, ← h'.1]
  rw [e, measure_iUnion hdisj fun L => (measurable_Rb k n) (Set.to_countable _).measurableSet]
  simp only [P_run]
  rw [← ENNReal.ofReal_tsum_of_nonneg (pk_nonneg n) (hasSum_pk n).summable, (hasSum_pk n).tsum_eq]

/-- **First passage happens almost surely**: `Σ_{(j,l)} P(FP s j l) = 1`. Past level `s`, `B_j ≥ 2j` forces every renewal at
`j > s/2` to lie above `s`, and some `b = 3` occurs after any time with probability `1`. -/
theorem tsum_FP_eq_one (s : ℕ) : ∑' p : ℕ × ℕ, P (FP s p.1 p.2) = 1 := by
  set U := ⋃ p : ℕ × ℕ, FP s p.1 p.2
  have hU : MeasurableSet U := MeasurableSet.iUnion fun p => measurableSet_FP s p.1 p.2
  rw [← measure_iUnion (FP_disjoint s) fun p => measurableSet_FP s p.1 p.2]
  -- the complement is null
  have hc : P Uᶜ = 0 := by
    set k0 := s + 1
    have hsub : Uᶜ ∩ G2 ⊆ {ω | ∀ t, ω (k0 + t) ≠ 3} := by
      rintro ω ⟨hω, hg⟩ t h3
      refine hω ?_
      -- the first renewal above `s`
      have hex : ∃ i, 1 ≤ i ∧ ω (i - 1) = 3 ∧ s < B i ω := by
        refine ⟨k0 + t + 1, by omega, by simpa using h3, ?_⟩
        have := B_add_le hg 0 (k0 + t + 1)
        simp only [B, Finset.range_zero, Finset.sum_empty, zero_add] at this
        simp only [B]; omega
      classical
      let i := Nat.find hex
      have hi := Nat.find_spec hex
      have hmin : ∀ i' < i, ¬ (1 ≤ i' ∧ ω (i' - 1) = 3 ∧ s < B i' ω) := fun i' h => Nat.find_min hex h
      simp only [U, Set.mem_iUnion]
      refine ⟨(i, B i ω), hi.1, hi.2.1, rfl, hi.2.2, fun i' h1 h2 h3' => ?_⟩
      by_contra hcon
      refine hmin i' h2 ⟨h1, h3', by omega⟩
    have hle : ∀ n, P Uᶜ ≤ ENNReal.ofReal ((3 / 4) ^ n) := by
      intro n
      calc P Uᶜ = P (Uᶜ ∩ G2) := (measure_inter_conull P_G2_compl).symm
        _ ≤ P {ω | ∀ t < n, ω (k0 + t) ≠ 3} := measure_mono fun ω h t _ => hsub h t
        _ = _ := P_no_three k0 n
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp this
    rw [ENNReal.ofReal_zero] at h2
    refine le_antisymm (ge_of_tendsto' (f := fun n : ℕ => ENNReal.ofReal ((3 / 4 : ℝ) ^ n)) h2 hle) zero_le
  refine (prob_compl_eq_zero_iff hU).mp hc

/-! ## Upper tail and early first passage (`SESSION 483`) -/

/-- **Chernoff, upper tail of B_m**: for `1 ≤ y < 2`, `P(B_m ≥ x) ≤ (y²/(2−y)²)^m / y^x`. -/
theorem P_B_ge_chernoff {y : ℝ} (hy1 : 1 ≤ y) (hy2 : y < 2) (m x : ℕ) :
    P {ω | x ≤ B m ω} ≤ ENNReal.ofReal ((y ^ 2 / (2 - y) ^ 2) ^ m / y ^ x) := by
  have hy0 : 0 < y := by linarith
  have hs := hasSum_pc_mul_pow hy0.le hy2 m
  have e : {ω | x ≤ B m ω} = ⋃ L, {ω | B m ω = L} ∩ {_ω | x ≤ L} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h; refine ⟨B m ω, rfl, h⟩
    · rintro ⟨L, h1, h2⟩; omega
  rw [e]
  refine (measure_iUnion_le _).trans ?_
  have hterm : ∀ L, P ({ω | B m ω = L} ∩ {_ω | x ≤ L}) ≤ ENNReal.ofReal (pc m L * y ^ L / y ^ x) := by
    intro L
    by_cases hL : x ≤ L
    · have : {ω : ℕ → ℕ | B m ω = L} ∩ {_ω | x ≤ L} = {ω | B m ω = L} := by
        ext ω; simp [hL]
      rw [this, law_B]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ (pow_pos hy0 x)]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 hL) (pc_nonneg m L)
    · have : {ω : ℕ → ℕ | B m ω = L} ∩ {_ω | x ≤ L} = ∅ := by
        ext ω; simp [hL]
      rw [this, measure_empty]; exact zero_le
  have hs' : HasSum (fun L => pc m L * y ^ L / y ^ x) ((y ^ 2 / (2 - y) ^ 2) ^ m / y ^ x) := hs.div_const _
  calc ∑' L, P ({ω | B m ω = L} ∩ {_ω | x ≤ L}) ≤ ∑' L, ENNReal.ofReal (pc m L * y ^ L / y ^ x) :=
        ENNReal.tsum_le_tsum hterm
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun L => by have := pc_nonneg m L; positivity) hs'.summable,
          hs'.tsum_eq]

/-- **Early first passage**: for `1 ≤ y < 2`, `P(j_FP ≤ J) ≤ (y²/(2−y)²)^J / y^{s+1}`, since `B` increases and
first passage at time `j ≤ J` puts B_J above s. -/
theorem tsum_FP_early_le (s J : ℕ) {y : ℝ} (hy1 : 1 ≤ y) (hy2 : y < 2) :
    ∑ j ∈ range (J + 1), ∑' l, P (FP s j l) ≤ ENNReal.ofReal ((y ^ 2 / (2 - y) ^ 2) ^ J / y ^ (s + 1)) := by
  set E := ⋃ p : ℕ × ℕ, (if p.1 ≤ J then FP s p.1 p.2 else ∅)
  have hdisj : Pairwise (Function.onFun Disjoint fun p : ℕ × ℕ => if p.1 ≤ J then FP s p.1 p.2 else ∅) := by
    intro p q hpq
    have := FP_disjoint s hpq
    simp only [Function.onFun] at this ⊢
    split_ifs
    · refine this
    · refine Set.disjoint_empty _
    · refine Set.empty_disjoint _
    · refine Set.disjoint_empty _
  have hmeas : ∀ p : ℕ × ℕ, MeasurableSet (if p.1 ≤ J then FP s p.1 p.2 else ∅) := by
    intro p; split_ifs
    · refine measurableSet_FP s p.1 p.2
    · refine MeasurableSet.empty
  have hsum : ∑ j ∈ range (J + 1), ∑' l, P (FP s j l) = P E := by
    rw [measure_iUnion hdisj hmeas, ENNReal.tsum_prod']
    rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := J + 1)]
    have hz : ∑' j, ∑' l, P (if j + (J + 1) ≤ J then FP s (j + (J + 1)) l else ∅) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun j => ENNReal.tsum_eq_zero.mpr fun l => by rw [if_neg (by omega), measure_empty]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    refine tsum_congr fun l => by rw [if_pos (by omega)]
  rw [hsum]
  calc P E = P (E ∩ G2) := (measure_inter_conull P_G2_compl).symm
    _ ≤ P {ω | s + 1 ≤ B J ω} := by
        refine measure_mono ?_
        rintro ω ⟨hE, hg⟩
        simp only [E, Set.mem_iUnion] at hE
        obtain ⟨⟨j, l⟩, hp⟩ := hE
        simp only at hp
        split_ifs at hp with hjJ
        · obtain ⟨-, -, hB, hsl, -⟩ := hp
          have := B_add_le hg j (J - j)
          rw [Nat.add_sub_cancel' hjJ] at this
          simp only [Set.mem_ofPred_eq]; omega
        · exact absurd hp (Set.notMem_empty ω)
    _ ≤ _ := P_B_ge_chernoff hy1 hy2 J (s + 1)

/-! ## Tao's (7.42) and the Case 1 average (`SESSION 484`) -/

section Case1
open Real

/-- **Tao's (7.42)**: for `m ≥ 2`, `1/max(m − r, 1) ≤ (1/m) exp(r log m/(m−1))`, by concavity of `log` on `[1/m, 1]`. -/
theorem inv_max_sub_le {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    1 / max ((m : ℝ) - r) 1 ≤ 1 / m * exp (r * log m / (m - 1)) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hm1' : (0 : ℝ) < m - 1 := by linarith
  have hlog : 0 < log m := log_pos hm1
  by_cases hr : (m : ℝ) - 1 ≤ r
  · -- `max = 1`
    have hmax : max ((m : ℝ) - r) 1 = 1 := max_eq_right (by linarith)
    have h1 : log m ≤ r * log m / (m - 1) := by
      rw [le_div_iff₀ hm1']; nlinarith
    rw [hmax, div_one]
    calc (1 : ℝ) = 1 / m * exp (log m) := by rw [exp_log hm0, one_div_mul_cancel hm0.ne']
      _ ≤ _ := by gcongr
  · push Not at hr
    have hmr : (0 : ℝ) < m - r := by linarith
    have hmax : max ((m : ℝ) - r) 1 = m - r := max_eq_left (by linarith)
    rw [hmax]
    -- concavity: with `t = r/(m−1)`, `1 − r/m = (1−t)·1 + t·(1/m)`
    set t : ℝ := r / (m - 1)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by rw [div_le_one hm1']; linarith
    have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < 1 / m))
      (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    simp only [smul_eq_mul, log_one, mul_zero, zero_add, one_div, log_inv] at hconc
    have hpt : (1 - t) * 1 + t * (m : ℝ)⁻¹ = (m - r) / m := by
      simp only [t]; field_simp; ring
    rw [hpt, log_div hmr.ne' hm0.ne'] at hconc
    -- `log(m − r) ≥ log m − r log m/(m−1)`
    have key : log m - r * log m / (m - 1) ≤ log (m - r) := by
      have : t * -log m = -(r * log m / (m - 1)) := by simp only [t]; ring
      linarith
    rw [div_le_iff₀ hmr]
    calc (1 : ℝ) = (1 / m * exp (r * log m / (m - 1))) * (m * exp (-(r * log m / (m - 1)))) := by
          rw [mul_mul_mul_comm, one_div_mul_cancel hm0.ne', ← exp_add]; simp
      _ ≤ (1 / m * exp (r * log m / (m - 1))) * (m - r) := by
          gcongr
          calc (m : ℝ) * exp (-(r * log m / (m - 1))) = exp (log m - r * log m / (m - 1)) := by
                rw [exp_sub, exp_log hm0, exp_neg, div_eq_mul_inv]; rfl
            _ ≤ exp (log (m - r)) := exp_le_exp.mpr key
            _ = m - r := exp_log hmr

theorem three_quarter_exp_lt {t : ℝ} (ht : t < 1 / 4) : 3 / 4 * exp t < 1 := by
  have : exp t ≤ 1 / (1 - t) := by
    rw [le_div_iff₀ (by linarith)]
    have := add_one_le_exp (-t)
    have h2 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos t]
  have : exp t < 4 / 3 := lt_of_le_of_lt this (by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith)
  linarith

theorem hasSum_geom_mgf {t : ℝ} (ht : t < 1 / 4) :
    HasSum (fun r : ℕ => 1 / 4 * (3 / 4 : ℝ) ^ r * exp (t * (r + 1))) (exp t / 4 * (1 - 3 / 4 * exp t)⁻¹) := by
  have e : (fun r : ℕ => 1 / 4 * (3 / 4 : ℝ) ^ r * exp (t * (r + 1))) = fun r => exp t / 4 * (3 / 4 * exp t) ^ r := by
    funext r; rw [mul_pow, ← exp_nat_mul, show t * (r + 1) = r * t + t by ring, exp_add]; ring
  rw [e]
  refine (hasSum_geometric_of_lt_one (by positivity) (three_quarter_exp_lt ht)).mul_left _

/-- The `Geom(4)` moment of Tao's Case 1: for `0 ≤ t < 1/4`, `Σ_r ¼(3/4)^r e^{t(r+1)} ≤ 1/(1 − 4t)`. -/
theorem geom_mgf_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / 4) :
    ∑' r : ℕ, 1 / 4 * (3 / 4 : ℝ) ^ r * exp (t * (r + 1)) ≤ 1 / (1 - 4 * t) := by
  rw [(hasSum_geom_mgf ht).tsum_eq]
  have hq := three_quarter_exp_lt ht
  have hexp : 1 - t ≤ exp (-t) := by have := add_one_le_exp (-t); linarith
  have h2 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have hpos : 0 < 1 - 3 / 4 * exp t := by linarith
  rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith [exp_pos t, exp_pos (-t)]

/-- **Tao's Case 1 average**: averaging `max(m − R, 1)^{−A}` over the `Hold` time `R` (law `¼(3/4)^{R−1}`) costs at most a factor
`1/(1 − 4t)`, `t = A log m/(m−1)`: `Σ_r ¼(3/4)^r (1/max(m−(r+1), 1))^A ≤ (1/m)^A/(1 − 4t)`. -/
theorem case1_average {m : ℕ} (hm : 2 ≤ m) (A : ℕ) (ht : A * log m / (m - 1) < 1 / 4) :
    ∑' r : ℕ, 1 / 4 * (3 / 4 : ℝ) ^ r * (1 / max ((m : ℝ) - (r + 1 : ℕ)) 1) ^ A ≤
      (1 / m) ^ A / (1 - 4 * (A * log m / (m - 1))) := by
  set t : ℝ := A * log m / (m - 1)
  have hm1' : (0 : ℝ) < m - 1 := by
    have : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    linarith
  have ht0 : 0 ≤ t := by
    have : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    positivity
  have hterm : ∀ r : ℕ, 1 / 4 * (3 / 4 : ℝ) ^ r * (1 / max ((m : ℝ) - (r + 1 : ℕ)) 1) ^ A ≤
      (1 / m) ^ A * (1 / 4 * (3 / 4 : ℝ) ^ r * exp (t * (r + 1))) := by
    intro r
    have h := inv_max_sub_le hm (r + 1)
    have h0 : 0 ≤ 1 / max ((m : ℝ) - (r + 1 : ℕ)) 1 := by
      have : (0 : ℝ) < max ((m : ℝ) - (r + 1 : ℕ)) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      positivity
    have hA := pow_le_pow_left₀ h0 h A
    rw [mul_pow, ← exp_nat_mul] at hA
    have e : (A : ℝ) * ((r + 1 : ℕ) * log m / (m - 1)) = t * (r + 1) := by simp only [t]; push_cast; ring
    rw [e] at hA
    calc 1 / 4 * (3 / 4 : ℝ) ^ r * (1 / max ((m : ℝ) - (r + 1 : ℕ)) 1) ^ A
        ≤ 1 / 4 * (3 / 4 : ℝ) ^ r * ((1 / m) ^ A * exp (t * (r + 1))) := by gcongr
      _ = _ := by ring
  have hsR := (hasSum_geom_mgf ht).mul_left ((1 / (m : ℝ)) ^ A)
  have hsL : Summable fun r : ℕ => 1 / 4 * (3 / 4 : ℝ) ^ r * (1 / max ((m : ℝ) - (r + 1 : ℕ)) 1) ^ A :=
    Summable.of_nonneg_of_le (fun r => by
        have : (0 : ℝ) < max ((m : ℝ) - (r + 1 : ℕ)) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
        positivity) hterm hsR.summable
  calc _ ≤ ∑' r : ℕ, (1 / m) ^ A * (1 / 4 * (3 / 4 : ℝ) ^ r * exp (t * (r + 1))) := hsL.tsum_le_tsum hterm hsR.summable
    _ = (1 / m) ^ A * ∑' r : ℕ, 1 / 4 * (3 / 4 : ℝ) ^ r * exp (t * (r + 1)) := tsum_mul_left
    _ ≤ (1 / m) ^ A * (1 / (1 - 4 * t)) := by gcongr; refine geom_mgf_le ht0 ht
    _ = _ := by ring

end Case1

/-! ## Tao's `Q` in our convention, and Case 1 of Prop 7.8 (`SESSION 485`) -/

/-- The first renewal (first passage over level `0`) is at `(j'+1, l')` with probability `hold (j'+1) l'`. -/
theorem P_FP_zero (j' l' : ℕ) : P (FP 0 (j' + 1) l') = ENNReal.ofReal (hold (j' + 1) l') := by
  by_cases hl : 3 ≤ l'
  · have e : FP 0 (j' + 1) l' = Rb 0 j' ⁻¹' runSet j' (l' - 3) ∩ {ω | ω (0 + j') = 3} := by
      ext ω
      simp only [FP, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, runSet, Rb, zero_add,
        Nat.add_sub_cancel]
      constructor
      · rintro ⟨-, h3, hB, -, hf⟩
        have hno : ∀ t : Fin j', ω t ≠ 3 := fun t ht => by
          have := hf (t + 1) (by omega) (by omega) (by simpa using ht)
          have h2 : 3 ≤ B (t + 1) ω := by
            simp only [B, Finset.sum_range_succ]; omega
          omega
        refine ⟨⟨?_, hno⟩, h3⟩
        simp only [B, Finset.sum_range_succ, h3] at hB
        rw [← Fin.sum_univ_eq_sum_range (fun t => ω t)] at hB; omega
      · rintro ⟨⟨hsum, hno⟩, h3⟩
        refine ⟨by omega, h3, ?_, by omega, fun i hi1 hi2 hi3 => ?_⟩
        · simp only [B, Finset.sum_range_succ, h3]
          rw [← Fin.sum_univ_eq_sum_range (fun t => ω t)]; omega
        · exact absurd hi3 (hno ⟨i - 1, by omega⟩)
    rw [e, P_holdBlock, Nat.sub_add_cancel hl]
  · have e : FP 0 (j' + 1) l' = ∅ := by
      ext ω; simp only [FP, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, h3, hB, -, -⟩
      simp only [Nat.add_sub_cancel] at h3
      simp only [B, Finset.sum_range_succ, h3] at hB; omega
    rw [e, measure_empty, hold_succ_eq, if_neg hl, ENNReal.ofReal_zero]

/-- Tao's `Q`, in our convention: our step factors sit at the departure of each `b = 3` step, so Tao's renewal-point penalty
at `(j, l)` is `cw (j−1) (l−3)`. -/
noncomputable def Qt (ε : ℝ) (φ : ℤ → ℤ → ℝ) (N j : ℕ) (l : ℤ) : ℝ := cw ε φ ((j : ℤ) - 1) (l - 3) * QG ε φ (N - j) j l

/-- **Tao's Prop 7.8, Case 1 step**, in our convention. Suppose `max(N − j', 1)^A Qt(j', l') ≤ M` for `N − m < j' ≤ N`
(Tao's `Q_{m−1} ≤ M`). Then at `j = N − m`,
`Qt(j, l) ≤ cw(j−1, l−3) · (M m^{−A}/(1 − 4A log m/(m−1)) + (3/4)^m)`.
At a white point `cw = 1 − 2ε²`, which is Tao's gain `e^{−ε³}`. -/
theorem Qt_case1 {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) {N m : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N)
    (A : ℕ) (ht : A * Real.log m / (m - 1) < 1 / 4) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (j' : ℕ) (l' : ℤ), N - m < j' → j' ≤ N → (max ((N : ℝ) - j') 1) ^ A * Qt ε φ N j' l' ≤ M) (l : ℤ) :
    Qt ε φ N (N - m) l ≤ cw ε φ (((N - m : ℕ) : ℤ) - 1) (l - 3) *
      (M * (1 / m) ^ A / (1 - 4 * (A * Real.log m / (m - 1))) + (3 / 4) ^ m) := by
  set j := N - m
  have hK : N - j = m := by omega
  have hc := cw_bounds hε hε1 φ (((N - m : ℕ) : ℤ) - 1) (l - 3)
  unfold Qt
  refine mul_le_mul_of_nonneg_left ?_ hc.1
  rw [hK]
  have hQ := QG_le_FP hε hε1 φ m (j : ℤ) l 0
  -- the bound on each restarted term
  have hterm : ∀ j' ∈ range (m + 1), ∑' l' : ℕ, P (FP 0 j' l') *
      ENNReal.ofReal (cw ε φ ((j : ℤ) + j' - 1) (l + l' - 3) * QG ε φ (m - j') ((j : ℤ) + j') (l + l')) ≤
      (if 1 ≤ j' then ENNReal.ofReal (1 / 4 * (3 / 4) ^ (j' - 1) * (M * (1 / max ((m : ℝ) - j') 1) ^ A)) else 0) := by
    intro j' hj'
    rw [Finset.mem_range] at hj'
    split_ifs with h1
    · obtain ⟨r, rfl⟩ : ∃ r, j' = r + 1 := ⟨j' - 1, by omega⟩
      have e3 : ∀ l' : ℕ, cw ε φ ((j : ℤ) + (r + 1 : ℕ) - 1) (l + l' - 3) * QG ε φ (m - (r + 1)) ((j : ℤ) + (r + 1 : ℕ)) (l + l') =
          Qt ε φ N (j + (r + 1)) (l + l') := by
        intro l'
        unfold Qt
        rw [show N - (j + (r + 1)) = m - (r + 1) by omega]
        push_cast; ring_nf
      have hb : ∀ l' : ℕ, Qt ε φ N (j + (r + 1)) (l + l') ≤ M * (1 / max ((m : ℝ) - (r + 1 : ℕ)) 1) ^ A := by
        intro l'
        have h := hM (j + (r + 1)) (l + l') (by omega) (by omega)
        have e1 : ((N : ℝ) - (j + (r + 1) : ℕ)) = (m : ℝ) - (r + 1 : ℕ) := by
          simp only [j]; push_cast [Nat.cast_sub hmN]; ring
        rw [e1] at h
        have hmax : (0 : ℝ) < max ((m : ℝ) - (r + 1 : ℕ)) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hmax A), mul_comm]
        refine h
      calc ∑' l' : ℕ, P (FP 0 (r + 1) l') *
            ENNReal.ofReal (cw ε φ ((j : ℤ) + (r + 1 : ℕ) - 1) (l + l' - 3) * QG ε φ (m - (r + 1)) ((j : ℤ) + (r + 1 : ℕ)) (l + l'))
          ≤ ∑' l' : ℕ, P (FP 0 (r + 1) l') * ENNReal.ofReal (M * (1 / max ((m : ℝ) - (r + 1 : ℕ)) 1) ^ A) :=
            ENNReal.tsum_le_tsum fun l' => by
              rw [e3 l']; refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hb l')) zero_le
        _ = (∑' l' : ℕ, P (FP 0 (r + 1) l')) * ENNReal.ofReal (M * (1 / max ((m : ℝ) - (r + 1 : ℕ)) 1) ^ A) :=
            ENNReal.tsum_mul_right
        _ = _ := by
            simp only [P_FP_zero]
            rw [tsum_ofReal_hold_succ, ← ENNReal.ofReal_mul (by positivity), Nat.add_sub_cancel]
    · have h0 : j' = 0 := by omega
      subst h0
      refine le_of_eq (ENNReal.tsum_eq_zero.mpr fun l' => ?_)
      have : FP 0 0 l' = ∅ := by ext ω; simp only [FP, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
      rw [this, measure_empty, zero_mul]
  -- the no-renewal event
  have hU : P (⋃ j' ∈ range (m + 1), ⋃ l' : ℕ, FP 0 j' l')ᶜ ≤ ENNReal.ofReal ((3 / 4) ^ m) := by
    rw [← P_no_three 0 m]
    refine measure_mono fun ω hω t ht h3 => hω ?_
    classical
    have hex : ∃ t, t < m ∧ ω t = 3 := ⟨t, ht, by simpa using h3⟩
    obtain ⟨t0, hs, hmin⟩ : ∃ t0, (t0 < m ∧ ω t0 = 3) ∧ ∀ t' < t0, ¬ (t' < m ∧ ω t' = 3) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun t' h => Nat.find_min hex h⟩
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
    refine ⟨t0 + 1, by omega, B (t0 + 1) ω, by omega, by simpa using hs.2, rfl, ?_, fun i hi1 hi2 hi3 => ?_⟩
    · simp only [B, Finset.sum_range_succ]; have := hs.2; omega
    · exact absurd ⟨by omega, hi3⟩ (hmin (i - 1) (by omega))
  have hsum : ∑ j' ∈ range (m + 1), (if 1 ≤ j' then ENNReal.ofReal (1 / 4 * (3 / 4) ^ (j' - 1) *
      (M * (1 / max ((m : ℝ) - j') 1) ^ A)) else 0) ≤
      ENNReal.ofReal (M * ((1 / m) ^ A / (1 - 4 * (A * Real.log m / (m - 1))))) := by
    have hs := case1_average hm A ht
    have hsumm : Summable fun r : ℕ => 1 / 4 * (3 / 4 : ℝ) ^ r * (1 / max ((m : ℝ) - (r + 1 : ℕ)) 1) ^ A :=
      Summable.of_nonneg_of_le (fun r => by
          have : (0 : ℝ) < max ((m : ℝ) - (r + 1 : ℕ)) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
          positivity)
        (fun r => by
          have h0 : (0 : ℝ) < max ((m : ℝ) - (r + 1 : ℕ)) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
          have h1 : (1 / max ((m : ℝ) - (r + 1 : ℕ)) 1) ^ A ≤ 1 :=
            pow_le_one₀ (by positivity) (by rw [div_le_one h0]; refine le_max_right _ _)
          calc _ ≤ 1 / 4 * (3 / 4 : ℝ) ^ r * 1 := by gcongr
            _ = 1 / 4 * (3 / 4 : ℝ) ^ r := mul_one _)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    rw [Finset.sum_range_succ', if_neg (by omega), add_zero]
    simp only [show ∀ i : ℕ, 1 ≤ i + 1 from fun i => by omega, if_true, Nat.add_sub_cancel]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by
      have : (0 : ℝ) < max ((m : ℝ) - (i + 1 : ℕ)) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ i ∈ range m, 1 / 4 * (3 / 4 : ℝ) ^ i * (M * (1 / max ((m : ℝ) - (i + 1 : ℕ)) 1) ^ A)
        = M * ∑ i ∈ range m, 1 / 4 * (3 / 4 : ℝ) ^ i * (1 / max ((m : ℝ) - (i + 1 : ℕ)) 1) ^ A := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ M * ∑' r : ℕ, 1 / 4 * (3 / 4 : ℝ) ^ r * (1 / max ((m : ℝ) - (r + 1 : ℕ)) 1) ^ A := by
          gcongr
          refine hsumm.sum_le_tsum _ fun r _ => ?_
          have : (0 : ℝ) < max ((m : ℝ) - (r + 1 : ℕ)) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
          positivity
      _ ≤ _ := by gcongr
  have hden : 0 < 1 - 4 * (A * Real.log m / (m - 1)) := by linarith
  have hfin : ENNReal.ofReal (QG ε φ m j l) ≤
      ENNReal.ofReal (M * (1 / m) ^ A / (1 - 4 * (A * Real.log m / (m - 1))) + (3 / 4) ^ m) := by
    refine hQ.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    · refine (Finset.sum_le_sum hterm).trans (hsum.trans_eq ?_)
      congr 1; ring
  have hQG0 := (QG_bounds hε hε1 φ m (j : ℤ) l).1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin

/-! ## Case 1 in (7.41) form (`SESSION 486`) -/

/-- **Tao's Prop 7.8, Case 1** ((7.41) at a white point): if `(N−m, l)` is white (`ε < |φ(N−m−1, l−3)|`), the inductive bound `M`
holds for `j' > N−m`, and `m` is large in the explicit sense `4A log m/(m−1) ≤ ε²` and `4 (3/4)^m m^A ≤ ε²`, then
`Qt(N−m, l) ≤ (1 − ε²/2) m^{−A} M`. That is (7.41) with a gain `1 − ε²/2`, which Case 2 uses at the first-passage point. -/
theorem Qt_case1_white {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) {N m : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N)
    (A : ℕ) (ht : 4 * (A * Real.log m / (m - 1)) ≤ ε ^ 2) (hm2 : 4 * (3 / 4 : ℝ) ^ m * (m : ℝ) ^ A ≤ ε ^ 2) {M : ℝ}
    (hM : ∀ (j' : ℕ) (l' : ℤ), N - m < j' → j' ≤ N → (max ((N : ℝ) - j') 1) ^ A * Qt ε φ N j' l' ≤ M) (l : ℤ)
    (hw : ε < |φ (((N - m : ℕ) : ℤ) - 1) (l - 3)|) :
    Qt ε φ N (N - m) l ≤ (1 - ε ^ 2 / 2) * (1 / m) ^ A * M := by
  have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have ht' : A * Real.log m / (m - 1) < 1 / 4 := by linarith
  -- `M ≥ 1/2`, from `j' = N`
  have hM2 : 1 / 2 ≤ M := by
    have h := hM N 0 (by omega) le_rfl
    simp only [sub_self, zero_lt_one, max_eq_right_of_lt, one_pow, one_mul, Qt, Nat.sub_self] at h
    have hQ : QG ε φ 0 (N : ℤ) 0 = 1 := rfl
    rw [hQ, mul_one] at h
    have hc : 1 - 2 * ε ^ 2 ≤ cw ε φ ((N : ℤ) - 1) (0 - 3) := by
      unfold cw; split_ifs <;> nlinarith
    linarith
  have hM0 : 0 ≤ M := by linarith
  have h := Qt_case1 hε hε1 φ hm hmN A ht' hM0 hM l
  have hcw : cw ε φ (((N - m : ℕ) : ℤ) - 1) (l - 3) = 1 - 2 * ε ^ 2 := by unfold cw; rw [if_pos hw]
  rw [hcw] at h
  set t := A * Real.log m / (m - 1)
  set x : ℝ := (1 / m) ^ A
  have hx0 : 0 < x := by positivity
  have hden : 0 < 1 - 4 * t := by linarith
  -- `(1 − 2ε²)/(1 − 4t) ≤ 1 − ε²`
  have h1 : (1 - 2 * ε ^ 2) / (1 - 4 * t) ≤ 1 - ε ^ 2 := by
    rw [div_le_iff₀ hden]; nlinarith [sq_nonneg ε]
  -- `(3/4)^m ≤ (ε²/4) x`
  have h2 : (3 / 4 : ℝ) ^ m ≤ ε ^ 2 / 4 * x := by
    have hmA : 0 < (m : ℝ) ^ A := by positivity
    have : x * (m : ℝ) ^ A = 1 := by simp only [x]; rw [← mul_pow, one_div_mul_cancel (by positivity), one_pow]
    nlinarith
  calc Qt ε φ N (N - m) l ≤ (1 - 2 * ε ^ 2) * (M * x / (1 - 4 * t) + (3 / 4) ^ m) := h
    _ = (1 - 2 * ε ^ 2) / (1 - 4 * t) * (M * x) + (1 - 2 * ε ^ 2) * (3 / 4) ^ m := by ring
    _ ≤ (1 - ε ^ 2) * (M * x) + 1 * (ε ^ 2 / 4 * x) := by
        have hMx : 0 ≤ M * x := by positivity
        have hp : 0 ≤ (3 / 4 : ℝ) ^ m := by positivity
        have hA : (1 - 2 * ε ^ 2) / (1 - 4 * t) * (M * x) ≤ (1 - ε ^ 2) * (M * x) := mul_le_mul_of_nonneg_right h1 hMx
        have hB : (1 - 2 * ε ^ 2) * (3 / 4 : ℝ) ^ m ≤ 1 * (ε ^ 2 / 4 * x) := by
          have : 1 - 2 * ε ^ 2 ≤ 1 := by nlinarith
          calc (1 - 2 * ε ^ 2) * (3 / 4 : ℝ) ^ m ≤ 1 * (3 / 4 : ℝ) ^ m := mul_le_mul_of_nonneg_right this hp
            _ ≤ _ := by rw [one_mul, one_mul]; refine h2
        linarith
    _ ≤ (1 - ε ^ 2 / 2) * x * M := by
        have := mul_nonneg (mul_nonneg (sq_nonneg ε) hx0.le) (by linarith : (0 : ℝ) ≤ M - 1 / 2)
        nlinarith

/-! ## The first-passage window (`SESSION 487`) -/

/-- **Large overshoot is rare**: `Σ_{l > s+R} Σ_j P(FP s j l) ≤ 441 C (20/21)^{R+1}`. -/
theorem tsum_FP_overshoot_le (s R : ℕ) :
    ∑' l, (if s + R < l then ∑' j, P (FP s j l) else 0) ≤ ENNReal.ofReal (441 * Chold * (20 / 21) ^ (R + 1)) := by
  have hC : 0 ≤ Chold := tsum_nonneg fun p => mul_nonneg (hold_nonneg _ _) (by positivity)
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := s + R + 1)]
  have hz : ∑ l ∈ range (s + R + 1), (if s + R < l then ∑' j, P (FP s j l) else 0) = 0 :=
    Finset.sum_eq_zero fun l hl => by rw [Finset.mem_range] at hl; rw [if_neg (by omega)]
  rw [hz, zero_add]
  have hs : HasSum (fun d : ℕ => 21 * Chold * (20 / 21 : ℝ) ^ (d + (R + 1))) (441 * Chold * (20 / 21) ^ (R + 1)) := by
    have h := (hasSum_geometric_of_lt_one (r := (20 / 21 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (21 * Chold * (20 / 21) ^ (R + 1))
    have e1 : (fun d : ℕ => 21 * Chold * (20 / 21 : ℝ) ^ (d + (R + 1))) =
        fun d => 21 * Chold * (20 / 21) ^ (R + 1) * (20 / 21) ^ d := by funext d; rw [pow_add]; ring
    have e2 : 21 * Chold * (20 / 21 : ℝ) ^ (R + 1) * (1 - 20 / 21)⁻¹ = 441 * Chold * (20 / 21) ^ (R + 1) := by
      rw [show (1 : ℝ) - 20 / 21 = 1 / 21 by norm_num]; ring
    rw [e2] at h; rw [e1]; refine h
  calc ∑' d, (if s + R < d + (s + R + 1) then ∑' j, P (FP s j (d + (s + R + 1))) else 0)
      ≤ ∑' d : ℕ, ENNReal.ofReal (21 * Chold * (20 / 21) ^ (d + (R + 1))) := ENNReal.tsum_le_tsum fun d => by
        rw [if_pos (by omega)]
        refine (tsum_FP_le s _ (by omega)).trans (le_of_eq ?_)
        congr 3; omega
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => by positivity) hs.summable, hs.tsum_eq]

/-- **The first-passage window**: the mass of first passages with `j ≥ J` or overshoot `> R` is at most the late-passage bound
plus the overshoot bound. With `tsum_FP_eq_one`, the window `j < J`, `l ≤ s + R` gets the rest. -/
theorem tsum_FP_outside_le (s J i0 R : ℕ) (hi0 : i0 ≤ J) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hρ : y ^ 2 / (2 - y) ^ 2 < 1) :
    ∑' p : ℕ × ℕ, (if J ≤ p.1 ∨ s + R < p.2 then P (FP s p.1 p.2) else 0) ≤
      ENNReal.ofReal ((y ^ 2 / (2 - y) ^ 2) ^ i0 / (1 - y ^ 2 / (2 - y) ^ 2) / y ^ s + (s + 1) * (3 / 4) ^ (J - i0)) +
        ENNReal.ofReal (441 * Chold * (20 / 21) ^ (R + 1)) := by
  calc ∑' p : ℕ × ℕ, (if J ≤ p.1 ∨ s + R < p.2 then P (FP s p.1 p.2) else 0)
      ≤ ∑' p : ℕ × ℕ, ((if J ≤ p.1 then P (FP s p.1 p.2) else 0) + (if s + R < p.2 then P (FP s p.1 p.2) else 0)) :=
        ENNReal.tsum_le_tsum fun p => by split_ifs <;> simp_all
    _ = ∑' j, ∑' l, (if J ≤ j then P (FP s j l) else 0) + ∑' l, (if s + R < l then ∑' j, P (FP s j l) else 0) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_prod', ENNReal.tsum_prod', ENNReal.tsum_comm (f := fun j l =>
          if s + R < l then P (FP s j l) else 0)]
        congr 1
        refine tsum_congr fun l => ?_
        split_ifs <;> simp
    _ ≤ _ := add_le_add (tsum_FP_late_le s J i0 hi0 hy0 hy1 hρ) (tsum_FP_overshoot_le s R)

/-! ## The window, uniformly in the level (`SESSION 488`) -/

section Window
open Filter Topology

/-- `(s+1)(3/4)^{⌊s/70⌋} ≤ 210`. -/
theorem succ_mul_pow_div_le (s : ℕ) : ((s : ℝ) + 1) * (3 / 4 : ℝ) ^ (s / 70) ≤ 210 := by
  set q := s / 70
  have hs : (s : ℝ) + 1 ≤ 70 * (q + 1) := by
    have : s + 1 ≤ 70 * (q + 1) := by omega
    exact_mod_cast this
  have hb : 1 + (q : ℝ) * (1 / 3) ≤ (4 / 3 : ℝ) ^ q := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 3 by norm_num) q
    rw [show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num] at this
    refine this
  have hq : (3 / 4 : ℝ) ^ q * (4 / 3) ^ q = 1 := by rw [← mul_pow]; norm_num
  have hp : (3 / 4 : ℝ) ^ q ≤ 3 / (q + 3) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3 / 4) q]
  have hq0 : (0 : ℝ) ≤ q := by positivity
  calc ((s : ℝ) + 1) * (3 / 4 : ℝ) ^ q ≤ 70 * (q + 1) * (3 / (q + 3)) := by gcongr
    _ ≤ 210 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

/-- **The window holds with probability `≥ 1/2`, uniformly in the level**: there is `R₀` such that for `R ≥ R₀` and every `s`,
first passage over `s` has `j < ⌊3s/10⌋ + R + 1` and overshoot `≤ R` except on mass `≤ 1/2`. The constants come from `y = 9/10`
(`ρ = 81/121`, `ρ² ≤ y⁷`) and `i₀ = ⌊(2s+6)/7⌋ + ⌊R/2⌋`. -/
theorem window_half : ∃ R0 : ℕ, ∀ R, R0 ≤ R → ∀ s : ℕ,
    ∑' p : ℕ × ℕ, (if 3 * s / 10 + R + 1 ≤ p.1 ∨ s + R < p.2 then P (FP s p.1 p.2) else 0) ≤ 1 / 2 := by
  have hC : 0 ≤ Chold := tsum_nonneg fun p => mul_nonneg (hold_nonneg _ _) (by positivity)
  set ρ : ℝ := (9 / 10) ^ 2 / (2 - 9 / 10) ^ 2
  have hρ : ρ = 81 / 121 := by norm_num [ρ]
  set g : ℕ → ℝ := fun k => 121 / 40 * ρ ^ k + 280 * (3 / 4) ^ k + 441 * Chold * (20 / 21) ^ k
  -- `g → 0`
  have hg : Tendsto g atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := ρ) (by rw [hρ]; norm_num) (by rw [hρ]; norm_num)
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
    have h3 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (20 / 21 : ℝ)) (by norm_num) (by norm_num)
    have := ((h1.const_mul (121 / 40)).add (h2.const_mul 280)).add (h3.const_mul (441 * Chold))
    simpa [g] using this
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp (hg.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨2 * K0 + 2, fun R hR s => ?_⟩
  set J := 3 * s / 10 + R + 1
  set i0 := (2 * s + 6) / 7 + R / 2
  have hi0 : i0 ≤ J := by omega
  have h := tsum_FP_outside_le s J i0 R hi0 (y := 9 / 10) (by norm_num) (by norm_num) (by norm_num)
  refine h.trans ?_
  have hρ0 : 0 ≤ ρ := by rw [hρ]; norm_num
  have hρ1 : ρ ≤ 1 := by rw [hρ]; norm_num
  -- (a) the Chernoff term
  have ha : ρ ^ i0 / (1 - ρ) / (9 / 10 : ℝ) ^ s ≤ 121 / 40 * ρ ^ (R / 2) := by
    have hk : ρ ^ ((2 * s + 6) / 7) ≤ (9 / 10 : ℝ) ^ s := by
      have h7 : (ρ ^ ((2 * s + 6) / 7)) ^ 7 ≤ ((9 / 10 : ℝ) ^ s) ^ 7 := by
        rw [← pow_mul, ← pow_mul]
        calc ρ ^ ((2 * s + 6) / 7 * 7) ≤ ρ ^ (2 * s) := pow_le_pow_of_le_one hρ0 hρ1 (by omega)
          _ = (ρ ^ 2) ^ s := by rw [pow_mul]
          _ ≤ ((9 / 10 : ℝ) ^ 7) ^ s := by gcongr; rw [hρ]; norm_num
          _ = _ := by rw [← pow_mul]; ring
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (7 : ℕ) ≠ 0)).mp h7
    have hy : (0 : ℝ) < (9 / 10) ^ s := by positivity
    rw [show i0 = (2 * s + 6) / 7 + R / 2 from rfl, pow_add, div_div, div_le_iff₀ (by rw [hρ]; positivity)]
    have h1ρ : 1 - ρ = 40 / 121 := by rw [hρ]; norm_num
    rw [h1ρ]
    calc ρ ^ ((2 * s + 6) / 7) * ρ ^ (R / 2) ≤ (9 / 10 : ℝ) ^ s * ρ ^ (R / 2) := by gcongr
      _ = _ := by ring
  -- (b) the long-block term
  have hb : ((s : ℝ) + 1) * (3 / 4) ^ (J - i0) ≤ 280 * (3 / 4) ^ (R / 2) := by
    have hJ : s / 70 + R / 2 ≤ J - i0 + 1 := by omega
    have hp : (3 / 4 : ℝ) ^ (J - i0) = 4 / 3 * (3 / 4) ^ (J - i0 + 1) := by rw [pow_succ]; ring
    have hp2 : (3 / 4 : ℝ) ^ (J - i0 + 1) ≤ (3 / 4) ^ (s / 70) * (3 / 4) ^ (R / 2) := by
      rw [← pow_add]; refine pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ
    have := succ_mul_pow_div_le s
    calc ((s : ℝ) + 1) * (3 / 4) ^ (J - i0) = 4 / 3 * (((s : ℝ) + 1) * (3 / 4) ^ (J - i0 + 1)) := by rw [hp]; ring
      _ ≤ 4 / 3 * (((s : ℝ) + 1) * ((3 / 4) ^ (s / 70) * (3 / 4) ^ (R / 2))) := by gcongr
      _ = 4 / 3 * (((s : ℝ) + 1) * (3 / 4) ^ (s / 70)) * (3 / 4) ^ (R / 2) := by ring
      _ ≤ 4 / 3 * 210 * (3 / 4) ^ (R / 2) := by gcongr
      _ = _ := by ring
  -- (c) the overshoot term
  have hc : 441 * Chold * (20 / 21 : ℝ) ^ (R + 1) ≤ 441 * Chold * (20 / 21) ^ (R / 2) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
  have hK : g (R / 2) ≤ 1 / 2 := hK0 (R / 2) (by omega)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [this]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [g] at hK
  linarith

end Window

/-! ## Prop 7.8, Case 2 (`SESSION 491`) -/

section Case2

/-- `M ≥ 1/2` from the inductive hypothesis at `j' = N`. -/
theorem half_le_of_hM {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) {φ : ℤ → ℤ → ℝ} {N m A : ℕ} (hm : 1 ≤ m) {M : ℝ}
    (hM : ∀ (j' : ℕ) (l' : ℤ), N - m < j' → j' ≤ N → (max ((N : ℝ) - j') 1) ^ A * Qt ε φ N j' l' ≤ M) (hmN : m ≤ N) :
    1 / 2 ≤ M := by
  have h := hM N 0 (by omega) le_rfl
  simp only [sub_self, zero_lt_one, max_eq_right_of_lt, one_pow, one_mul, Qt, Nat.sub_self] at h
  have hQ : QG ε φ 0 (N : ℤ) 0 = 1 := rfl
  rw [hQ, mul_one] at h
  have hc : 1 - 2 * ε ^ 2 ≤ cw ε φ ((N : ℤ) - 1) (0 - 3) := by
    unfold cw; split_ifs <;> nlinarith [sq_nonneg ε]
  have : ε ^ 2 ≤ 1 / 4 := by nlinarith
  linarith


/-- The per-point bound of Case 2: at a first-passage point `(N−m+j', l+l')` with `1 ≤ j' ≤ m`,
`Qt ≤ M m^{−A} (e^{ηj'} − 1 + w)`, where `w = 1 − ε²/2` in the window (white, by hypothesis) and `w = 1` outside it. -/
theorem Qt_case2_point {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) {N m : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N)
    (A : ℕ) {M : ℝ}
    (hM : ∀ (j' : ℕ) (l' : ℤ), N - m < j' → j' ≤ N → (max ((N : ℝ) - j') 1) ^ A * Qt ε φ N j' l' ≤ M)
    (l : ℤ) {j' l' : ℕ} (hj1 : 1 ≤ j') (hjm : j' ≤ m) (inW : Prop) [Decidable inW]
    (hW : inW → 2 ≤ m - j' ∧ 4 * (A * Real.log (m - j' : ℕ) / ((m - j' : ℕ) - 1)) ≤ ε ^ 2 ∧
      4 * (3 / 4 : ℝ) ^ (m - j') * ((m - j' : ℕ) : ℝ) ^ A ≤ ε ^ 2 ∧
      ε < |φ (((N - m + j' : ℕ) : ℤ) - 1) (l + l' - 3)|) :
    Qt ε φ N (N - m + j') (l + l') ≤
      M * (1 / m) ^ A * (Real.exp (A * Real.log m / (m - 1) * j') - 1 + (if inW then 1 - ε ^ 2 / 2 else 1)) := by
  have hM2 := half_le_of_hM hε hε1 (by omega) hM hmN
  set η := A * Real.log m / (m - 1)
  set x : ℝ := (1 / m) ^ A
  have hx0 : 0 < x := by positivity
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < m - 1 := by linarith
  have hη0 : 0 ≤ η := by positivity
  have hE : 1 ≤ Real.exp (η * j') := Real.one_le_exp (by positivity)
  -- (7.42) to the power `A`
  have h742 : (1 / max ((m : ℝ) - j') 1) ^ A ≤ x * Real.exp (η * j') := by
    have h := inv_max_sub_le hm j'
    have h0 : 0 ≤ 1 / max ((m : ℝ) - j') 1 := by
      have : (0 : ℝ) < max ((m : ℝ) - j') 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      positivity
    have hA := pow_le_pow_left₀ h0 h A
    rw [mul_pow, ← Real.exp_nat_mul] at hA
    have e : (A : ℝ) * (j' * Real.log m / (m - 1)) = η * j' := by simp only [η]; ring
    rw [e] at hA; refine hA
  have he1 : ((N : ℝ) - (N - m + j' : ℕ)) = (m : ℝ) - j' := by push_cast [Nat.cast_sub hmN]; ring
  split_ifs with hw
  · obtain ⟨hm2, ht, hm4, hwh⟩ := hW hw
    have hM' : ∀ (j'' : ℕ) (l'' : ℤ), N - (m - j') < j'' → j'' ≤ N →
        (max ((N : ℝ) - j'') 1) ^ A * Qt ε φ N j'' l'' ≤ M := fun j'' l'' h1 h2 => hM j'' l'' (by omega) h2
    have hNm : N - (m - j') = N - m + j' := by omega
    have hwh' : ε < |φ (((N - (m - j') : ℕ) : ℤ) - 1) (l + l' - 3)| := by rw [hNm]; refine hwh
    have h := Qt_case1_white hε hε1 φ hm2 (by omega) A ht hm4 hM' (l + l') hwh'
    rw [hNm] at h
    have hmj : (1 / ((m - j' : ℕ) : ℝ)) ^ A ≤ x * Real.exp (η * j') := by
      have hcast : ((m - j' : ℕ) : ℝ) = (m : ℝ) - j' := by push_cast [Nat.cast_sub hjm]; ring
      have hge : (2 : ℝ) ≤ (m : ℝ) - j' := by rw [← hcast]; exact_mod_cast hm2
      have : max ((m : ℝ) - j') 1 = ((m - j' : ℕ) : ℝ) := by rw [hcast]; refine max_eq_left (by linarith)
      rw [← this]; refine h742
    have hc0 : 0 ≤ 1 - ε ^ 2 / 2 := by nlinarith
    calc Qt ε φ N (N - m + j') (l + l') ≤ (1 - ε ^ 2 / 2) * (1 / ((m - j' : ℕ) : ℝ)) ^ A * M := h
      _ ≤ (1 - ε ^ 2 / 2) * (x * Real.exp (η * j')) * M := by gcongr
      _ ≤ M * x * (Real.exp (η * j') - 1 + (1 - ε ^ 2 / 2)) := by
          have : 0 ≤ M * x * (ε ^ 2 / 2) * (Real.exp (η * j') - 1) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hx0.le) (by positivity)) (by linarith)
          nlinarith
  · have h := hM (N - m + j') (l + l') (by omega) (by omega)
    rw [he1] at h
    have hmax : (0 : ℝ) < max ((m : ℝ) - j') 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hQ : Qt ε φ N (N - m + j') (l + l') ≤ (1 / max ((m : ℝ) - j') 1) ^ A * M := by
      rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hmax A), mul_comm]; refine h
    calc Qt ε φ N (N - m + j') (l + l') ≤ (1 / max ((m : ℝ) - j') 1) ^ A * M := hQ
      _ ≤ x * Real.exp (η * j') * M := by gcongr
      _ = M * x * (Real.exp (η * j') - 1 + 1) := by ring


/-- **Tao's Prop 7.8, Case 2** ((7.41) inside a black triangle near its top), in our convention, with every input explicit:
* `hwin`: first-passage points over level `s` in the window `j' ≤ ⌊3s/10⌋ + R`, overshoot `≤ R` are white, and `m − j'` is large
  there (`tao_window_white` supplies the whiteness);
* `hhalf`: the window has probability `≥ 1/2` (`window_half`);
* `hη`, `hK`: `η = A log m/(m−1)` is small against `ε²/(s+1)` (`tsum_FP_exp_le`);
* `hlate`: first passage happens by step `m` except on mass `≤ ε² m^{−A}/16` (`tsum_FP_late_le`).
Then `Qt(N−m, l) ≤ m^{−A} M`. -/
theorem Qt_case2 {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) {N m : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N)
    (A : ℕ) {M : ℝ}
    (hM : ∀ (j' : ℕ) (l' : ℤ), N - m < j' → j' ≤ N → (max ((N : ℝ) - j') 1) ^ A * Qt ε φ N j' l' ≤ M)
    (l : ℤ) (s R : ℕ)
    (hwin : ∀ j' l' : ℕ, 1 ≤ j' → j' < 3 * s / 10 + R + 1 → s < l' → l' ≤ s + R →
      2 ≤ m - j' ∧ 4 * (A * Real.log (m - j' : ℕ) / ((m - j' : ℕ) - 1)) ≤ ε ^ 2 ∧
        4 * (3 / 4 : ℝ) ^ (m - j') * ((m - j' : ℕ) : ℝ) ^ A ≤ ε ^ 2 ∧
        ε < |φ (((N - m + j' : ℕ) : ℤ) - 1) (l + l' - 3)|)
    (hhalf : ∑' p : ℕ × ℕ, (if 3 * s / 10 + R + 1 ≤ p.1 ∨ s + R < p.2 then P (FP s p.1 p.2) else 0) ≤ 1 / 2)
    (hη : Real.exp (A * Real.log m / (m - 1) / 2) * (20 / 21) ≤ 41 / 42)
    (hK : 882 * (21 * Chold) * (A * Real.log m / (m - 1)) * (s + 1) * Real.exp (A * Real.log m / (m - 1) * s / 2) ≤
      ε ^ 2 / 8)
    (hlate : P (⋃ j' ∈ range (m + 1), ⋃ l' : ℕ, FP s j' l')ᶜ ≤ ENNReal.ofReal (ε ^ 2 / 16 * (1 / m) ^ A)) :
    Qt ε φ N (N - m) l ≤ (1 / m) ^ A * M := by
  classical
  have hM2 := half_le_of_hM hε hε1 (by omega) hM hmN
  set j := N - m
  set η := A * Real.log m / (m - 1)
  set x : ℝ := (1 / m) ^ A
  have hx0 : 0 < x := by positivity
  have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hη0 : 0 ≤ η := by
    have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
    have : (0 : ℝ) < m - 1 := by linarith
    positivity
  have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  set inW : ℕ × ℕ → Prop := fun p => p.1 < 3 * s / 10 + R + 1 ∧ p.2 ≤ s + R
  set w : ℕ × ℕ → ℝ := fun p => if inW p then 1 - ε ^ 2 / 2 else 1
  have hw0 : ∀ p, 0 ≤ w p := fun p => by simp only [w]; split_ifs <;> nlinarith
  set F : ℕ × ℕ → ℝ := fun p => M * x * (Real.exp (η * p.1) - 1 + w p)
  have hF0 : ∀ p, 0 ≤ F p := fun p => by
    have : 1 ≤ Real.exp (η * p.1) := Real.one_le_exp (by positivity)
    have := hw0 p
    simp only [F]; refine mul_nonneg (mul_nonneg (by linarith) hx0.le) (by linarith)
  -- `Qt ≤ QG`
  have hK0 : N - j = m := by omega
  have hQt : Qt ε φ N j l ≤ QG ε φ m j l := by
    unfold Qt; rw [hK0]
    have h1 := cw_bounds hε hε1 φ ((j : ℤ) - 1) (l - 3)
    have h2 := (QG_bounds hε hε1 φ m (j : ℤ) l).1
    nlinarith
  have hQ := QG_le_FP hε hε1 φ m (j : ℤ) l s
  -- the restarted terms, pointwise
  have hpt : ∀ j' ∈ range (m + 1), ∀ l' : ℕ, P (FP s j' l') *
      ENNReal.ofReal (cw ε φ ((j : ℤ) + j' - 1) (l + l' - 3) * QG ε φ (m - j') ((j : ℤ) + j') (l + l')) ≤
      P (FP s j' l') * ENNReal.ofReal (F (j', l')) := by
    intro j' hj' l'
    rw [Finset.mem_range] at hj'
    by_cases hP : P (FP s j' l') = 0
    · rw [hP, zero_mul, zero_mul]
    obtain ⟨ω, hω⟩ := MeasureTheory.nonempty_of_measure_ne_zero hP
    obtain ⟨hj1, -, -, hsl, -⟩ := hω
    have e3 : cw ε φ ((j : ℤ) + j' - 1) (l + l' - 3) * QG ε φ (m - j') ((j : ℤ) + j') (l + l') =
        Qt ε φ N (N - m + j') (l + l') := by
      unfold Qt
      rw [show N - (N - m + j') = m - j' by omega, show ((N - m + j' : ℕ) : ℤ) = (j : ℤ) + j' by push_cast; rfl]
    rw [e3]
    refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
    have h := Qt_case2_point hε hε1 φ hm hmN A hM l hj1 (by omega) (inW (j', l'))
      (fun hW => hwin j' l' hj1 hW.1 hsl hW.2)
    simp only [F, w]
    refine h
  -- Step 3: the exponential moment
  have hexp := tsum_FP_exp_le s hη0 hη
  have hone := tsum_FP_eq_one s
  have hX : ∑' p : ℕ × ℕ, P (FP s p.1 p.2) * ENNReal.ofReal (Real.exp (η * p.1) - 1) ≤
      ENNReal.ofReal (882 * (21 * Chold) * η * (s + 1) * Real.exp (η * s / 2)) := by
    have e : ∑' p : ℕ × ℕ, P (FP s p.1 p.2) * ENNReal.ofReal (Real.exp (η * p.1)) =
        ∑' p : ℕ × ℕ, P (FP s p.1 p.2) * ENNReal.ofReal (Real.exp (η * p.1) - 1) + 1 := by
      rw [← hone, ← ENNReal.tsum_add]
      refine tsum_congr fun p => ?_
      have : 1 ≤ Real.exp (η * p.1) := Real.one_le_exp (by positivity)
      rw [show ENNReal.ofReal (Real.exp (η * p.1)) = ENNReal.ofReal (Real.exp (η * p.1) - 1) + 1 by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one, sub_add_cancel], mul_add, mul_one]
    rw [e, add_comm] at hexp
    refine (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hexp
  -- Step 4: the window
  have hW4 : ∑' p : ℕ × ℕ, P (FP s p.1 p.2) * ENNReal.ofReal (w p) ≤ ENNReal.ofReal (1 - ε ^ 2 / 4) := by
    set a := ∑' p : ℕ × ℕ, (if inW p then P (FP s p.1 p.2) else 0)
    set b := ∑' p : ℕ × ℕ, (if 3 * s / 10 + R + 1 ≤ p.1 ∨ s + R < p.2 then P (FP s p.1 p.2) else 0)
    have hab : a + b = 1 := by
      rw [← hone, ← ENNReal.tsum_add]
      refine tsum_congr fun p => ?_
      simp only [inW]
      rcases Nat.lt_or_ge p.1 (3 * s / 10 + R + 1) with h1 | h1 <;> rcases le_or_gt p.2 (s + R) with h2 | h2
      · rw [if_pos ⟨h1, h2⟩, if_neg (by omega), add_zero]
      · rw [if_neg (by omega), if_pos (Or.inr h2), zero_add]
      · rw [if_neg (by omega), if_pos (Or.inl h1), zero_add]
      · rw [if_neg (by omega), if_pos (Or.inl h1), zero_add]
    have hsplit : ∑' p : ℕ × ℕ, P (FP s p.1 p.2) * ENNReal.ofReal (w p) = ENNReal.ofReal (1 - ε ^ 2 / 2) * a + b := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      refine tsum_congr fun p => ?_
      simp only [w, inW]
      rcases Nat.lt_or_ge p.1 (3 * s / 10 + R + 1) with h1 | h1 <;> rcases le_or_gt p.2 (s + R) with h2 | h2
      · rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, h2⟩, if_neg (by omega), add_zero, mul_comm]
      · rw [if_neg (by omega), if_neg (by omega), if_pos (Or.inr h2), mul_zero, zero_add, ENNReal.ofReal_one, mul_one]
      · rw [if_neg (by omega), if_neg (by omega), if_pos (Or.inl h1), mul_zero, zero_add, ENNReal.ofReal_one, mul_one]
      · rw [if_neg (by omega), if_neg (by omega), if_pos (Or.inl h1), mul_zero, zero_add, ENNReal.ofReal_one, mul_one]
    rw [hsplit]
    have hb_ne : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hab]; refine le_add_self)
    have ha_ne : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hab]; refine le_self_add)
    have hreal : a.toReal + b.toReal = 1 := by
      rw [← ENNReal.toReal_add ha_ne hb_ne, hab, ENNReal.toReal_one]
    have hbr : b.toReal ≤ 1 / 2 := by
      have := ENNReal.toReal_mono (by norm_num : (1 / 2 : ENNReal) ≠ ⊤) hhalf
      simpa using this
    rw [← ENNReal.ofReal_toReal ha_ne, ← ENNReal.ofReal_toReal hb_ne,
      ← ENNReal.ofReal_mul (by nlinarith), ← ENNReal.ofReal_add (by have := ENNReal.toReal_nonneg (a := a); nlinarith)
        ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb0 := ENNReal.toReal_nonneg (a := b)
    nlinarith [sq_nonneg ε]
  -- Step 5: combine
  have hsum : ∑ j' ∈ range (m + 1), ∑' l' : ℕ, P (FP s j' l') *
      ENNReal.ofReal (cw ε φ ((j : ℤ) + j' - 1) (l + l' - 3) * QG ε φ (m - j') ((j : ℤ) + j') (l + l')) ≤
      ENNReal.ofReal (M * x) * (ENNReal.ofReal (882 * (21 * Chold) * η * (s + 1) * Real.exp (η * s / 2)) +
        ENNReal.ofReal (1 - ε ^ 2 / 4)) := by
    calc _ ≤ ∑ j' ∈ range (m + 1), ∑' l' : ℕ, P (FP s j' l') * ENNReal.ofReal (F (j', l')) :=
          Finset.sum_le_sum fun j' hj' => ENNReal.tsum_le_tsum fun l' => hpt j' hj' l'
      _ ≤ ∑' j' : ℕ, ∑' l' : ℕ, P (FP s j' l') * ENNReal.ofReal (F (j', l')) := ENNReal.sum_le_tsum _
      _ = ∑' p : ℕ × ℕ, P (FP s p.1 p.2) * ENNReal.ofReal (F p) := by rw [ENNReal.tsum_prod']
      _ = ENNReal.ofReal (M * x) * (∑' p : ℕ × ℕ, P (FP s p.1 p.2) * ENNReal.ofReal (Real.exp (η * p.1) - 1) +
            ∑' p : ℕ × ℕ, P (FP s p.1 p.2) * ENNReal.ofReal (w p)) := by
          rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun p => ?_
          have : 1 ≤ Real.exp (η * p.1) := Real.one_le_exp (by positivity)
          simp only [F]
          rw [ENNReal.ofReal_mul (by nlinarith), ENNReal.ofReal_add (by linarith) (hw0 p)]
          ring
      _ ≤ _ := by gcongr
  have hfin : ENNReal.ofReal (QG ε φ m j l) ≤ ENNReal.ofReal (x * M) := by
    refine hQ.trans ((add_le_add hsum hlate).trans ?_)
    have hC : 0 ≤ Chold := tsum_nonneg fun p => mul_nonneg (hold_nonneg _ _) (by positivity)
    have hK0' : 0 ≤ 882 * (21 * Chold) * η * (s + 1) * Real.exp (η * s / 2) := by positivity
    have hMx0 : 0 ≤ M * x := mul_nonneg (by linarith) hx0.le
    have h14 : 0 ≤ 1 - ε ^ 2 / 4 := by nlinarith
    rw [← ENNReal.ofReal_add hK0' h14, ← ENNReal.ofReal_mul hMx0,
      ← ENNReal.ofReal_add (mul_nonneg hMx0 (by linarith)) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hK' : 882 * (21 * Chold) * η * (s + 1) * Real.exp (η * s / 2) ≤ ε ^ 2 / 8 := hK
    have hMx : 0 ≤ M * x := by positivity
    have := mul_le_mul_of_nonneg_left hK' hMx
    have := mul_nonneg (mul_nonneg (sq_nonneg ε) hx0.le) (by linarith : (0 : ℝ) ≤ M - 1 / 2)
    nlinarith
  have hQG0 := (QG_bounds hε hε1 φ m (j : ℤ) l).1
  refine hQt.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin)

end Case2

/-! ## No first passage by step `m` (`SESSION 492`) -/

/-- **No first passage by step `m`** has probability at most the late tail with `J = m + 1`:
`P(no FP over s at any j' ≤ m) ≤ ρ^{i₀}/(1−ρ)/y^s + (s+1)(3/4)^{m+1−i₀}`, with `ρ = y²/(2−y)²`. -/
theorem P_no_FP_by_le (s m i0 : ℕ) (hi0 : i0 ≤ m + 1) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hρ : y ^ 2 / (2 - y) ^ 2 < 1) :
    P (⋃ j' ∈ range (m + 1), ⋃ l' : ℕ, FP s j' l')ᶜ ≤
      ENNReal.ofReal ((y ^ 2 / (2 - y) ^ 2) ^ i0 / (1 - y ^ 2 / (2 - y) ^ 2) / y ^ s + (s + 1) * (3 / 4) ^ (m + 1 - i0)) := by
  refine le_trans ?_ (tsum_FP_late_le s (m + 1) i0 hi0 hy0 hy1 hρ)
  set U := ⋃ p : ℕ × ℕ, FP s p.1 p.2
  have hU : MeasurableSet U := MeasurableSet.iUnion fun p => measurableSet_FP s p.1 p.2
  have hU1 : P U = 1 := by
    rw [measure_iUnion (FP_disjoint s) fun p => measurableSet_FP s p.1 p.2]; refine tsum_FP_eq_one s
  have hUc : P Uᶜ = 0 := by rw [measure_compl hU (measure_ne_top _ _), hU1, measure_univ, tsub_self]
  set L := ⋃ p : ℕ × ℕ, (if m + 1 ≤ p.1 then FP s p.1 p.2 else ∅)
  have hsub : (⋃ j' ∈ range (m + 1), ⋃ l' : ℕ, FP s j' l')ᶜ ∩ U ⊆ L := by
    rintro ω ⟨hω, hu⟩
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hu
    refine Set.mem_iUnion.mpr ⟨p, ?_⟩
    have hp1 : m + 1 ≤ p.1 := by
      by_contra h
      refine hω (Set.mem_iUnion₂.mpr ⟨p.1, Finset.mem_range.mpr (by omega), Set.mem_iUnion.mpr ⟨p.2, hp⟩⟩)
    rw [if_pos hp1]; refine hp
  have hdisj : Pairwise (Function.onFun Disjoint fun p : ℕ × ℕ => if m + 1 ≤ p.1 then FP s p.1 p.2 else ∅) := by
    intro p q hpq
    have := FP_disjoint s hpq
    simp only [Function.onFun] at this ⊢
    split_ifs
    · refine this
    all_goals simp
  have hmeas : ∀ p : ℕ × ℕ, MeasurableSet (if m + 1 ≤ p.1 then FP s p.1 p.2 else ∅) := fun p => by
    split_ifs
    · refine measurableSet_FP s p.1 p.2
    · refine MeasurableSet.empty
  calc P (⋃ j' ∈ range (m + 1), ⋃ l' : ℕ, FP s j' l')ᶜ
        = P ((⋃ j' ∈ range (m + 1), ⋃ l' : ℕ, FP s j' l')ᶜ ∩ U) := (measure_inter_conull hUc).symm
    _ ≤ P L := measure_mono hsub
    _ = ∑' p : ℕ × ℕ, P (if m + 1 ≤ p.1 then FP s p.1 p.2 else ∅) := measure_iUnion hdisj hmeas
    _ = ∑' j, ∑' l, (if m + 1 ≤ j then P (FP s j l) else 0) := by
        rw [ENNReal.tsum_prod']
        refine tsum_congr fun j => tsum_congr fun l => ?_
        split_ifs <;> simp

/-! ## Late passage beats every power (`SESSION 493`) -/

section LateSmall
open Filter Topology

/-- **Explicit late passage**: for `10 s ≤ m`, `P(no FP over s by step m) ≤ 121/40 · (83/100)^m + (m+1)(87/100)^m`. -/
theorem P_no_FP_by_explicit {s m : ℕ} (hs : 10 * s ≤ m) :
    P (⋃ j' ∈ range (m + 1), ⋃ l' : ℕ, FP s j' l')ᶜ ≤
      ENNReal.ofReal (121 / 40 * (83 / 100 : ℝ) ^ m + (m + 1) * (87 / 100) ^ m) := by
  have h := P_no_FP_by_le s m ((m + 1) / 2) (by omega) (y := 9 / 10) (by norm_num) (by norm_num) (by norm_num)
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have e1 : (9 / 10 : ℝ) ^ 2 / (2 - 9 / 10) ^ 2 = (9 / 11) ^ 2 := by norm_num
  rw [e1]
  -- first term
  have hA : ((9 / 11 : ℝ) ^ 2) ^ ((m + 1) / 2) ≤ (9 / 11) ^ m := by
    rw [← pow_mul]; refine pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hB : 1 / (9 / 10 : ℝ) ^ s ≤ (1011 / 1000) ^ m := by
    rw [one_div, ← inv_pow, show (9 / 10 : ℝ)⁻¹ = 10 / 9 by norm_num]
    calc (10 / 9 : ℝ) ^ s ≤ ((1011 / 1000) ^ 10) ^ s := by gcongr; norm_num
      _ = (1011 / 1000) ^ (10 * s) := by rw [← pow_mul, mul_comm]
      _ ≤ (1011 / 1000) ^ m := pow_le_pow_right₀ (by norm_num) hs
  have hT1 : ((9 / 11 : ℝ) ^ 2) ^ ((m + 1) / 2) / (1 - (9 / 11) ^ 2) / (9 / 10) ^ s ≤ 121 / 40 * (83 / 100) ^ m := by
    rw [div_div, div_eq_mul_inv, show (1 - (9 / 11 : ℝ) ^ 2) = 40 / 121 by norm_num]
    have hpos : (0 : ℝ) < (9 / 10) ^ s := by positivity
    have : (40 / 121 * (9 / 10 : ℝ) ^ s)⁻¹ = 121 / 40 * (1 / (9 / 10) ^ s) := by
      rw [mul_inv, one_div]; norm_num
    rw [this]
    calc ((9 / 11 : ℝ) ^ 2) ^ ((m + 1) / 2) * (121 / 40 * (1 / (9 / 10) ^ s))
        ≤ (9 / 11) ^ m * (121 / 40 * (1011 / 1000) ^ m) := by gcongr
      _ = 121 / 40 * ((9 / 11) * (1011 / 1000)) ^ m := by rw [mul_pow]; ring
      _ ≤ 121 / 40 * (83 / 100) ^ m := by gcongr; norm_num
  -- second term
  have hT2 : ((s : ℝ) + 1) * (3 / 4) ^ (m + 1 - (m + 1) / 2) ≤ (m + 1) * (87 / 100) ^ m := by
    have h1 : (s : ℝ) + 1 ≤ m + 1 := by
      have : (s : ℝ) ≤ m := by exact_mod_cast (by omega : s ≤ m)
      linarith
    have h2 : (3 / 4 : ℝ) ^ (m + 1 - (m + 1) / 2) ≤ (87 / 100) ^ m := by
      calc (3 / 4 : ℝ) ^ (m + 1 - (m + 1) / 2) ≤ ((87 / 100) ^ 2) ^ (m + 1 - (m + 1) / 2) := by gcongr; norm_num
        _ = (87 / 100) ^ (2 * (m + 1 - (m + 1) / 2)) := by rw [← pow_mul]
        _ ≤ (87 / 100) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    gcongr
  linarith

/-- **Late passage beats every power**: for `A` and `c > 0` there is `m₀` with
`P(no FP over s by step m) ≤ c · m^{−A}` for `m ≥ m₀` and `10 s ≤ m`. -/
theorem P_no_FP_by_small (A : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∀ s, 10 * s ≤ m →
      P (⋃ j' ∈ range (m + 1), ⋃ l' : ℕ, FP s j' l')ᶜ ≤ ENNReal.ofReal (c * (1 / m) ^ A) := by
  have t1 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one A (r := 83 / 100) (by norm_num [abs_of_pos])).const_mul (121 / 40)
  have t2 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (A + 1) (r := 87 / 100) (by norm_num [abs_of_pos])).const_mul 2
  have t := t1.add t2
  rw [mul_zero, mul_zero, add_zero] at t
  obtain ⟨m0, hm0⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds hc))
  refine ⟨m0 + 1, fun m hm s hs => (P_no_FP_by_explicit hs).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hmA : (0 : ℝ) < (m : ℝ) ^ A := by positivity
  have hx : (1 / (m : ℝ)) ^ A * (m : ℝ) ^ A = 1 := by
    rw [← mul_pow, one_div_mul_cancel (by positivity), one_pow]
  have key := hm0 m (by omega)
  -- `(m+1) ≤ 2m`
  have hm2 : ((m : ℝ) + 1) * (m : ℝ) ^ A ≤ 2 * (m : ℝ) ^ (A + 1) := by
    rw [pow_succ]; nlinarith
  have hp1 : (0 : ℝ) ≤ (83 / 100) ^ m := by positivity
  have hp2 : (0 : ℝ) ≤ (87 / 100) ^ m := by positivity
  have hstep : (121 / 40 * (83 / 100 : ℝ) ^ m + (m + 1) * (87 / 100) ^ m) * (m : ℝ) ^ A < c := by
    have : (121 / 40 * (83 / 100 : ℝ) ^ m + (m + 1) * (87 / 100) ^ m) * (m : ℝ) ^ A ≤
        121 / 40 * ((m : ℝ) ^ A * (83 / 100) ^ m) + 2 * ((m : ℝ) ^ (A + 1) * (87 / 100) ^ m) := by
      nlinarith [mul_le_mul_of_nonneg_right hm2 hp2]
    linarith
  have hxpos : 0 < (1 / (m : ℝ)) ^ A := by positivity
  calc 121 / 40 * (83 / 100 : ℝ) ^ m + (m + 1) * (87 / 100) ^ m
      = (121 / 40 * (83 / 100 : ℝ) ^ m + (m + 1) * (87 / 100) ^ m) * (m : ℝ) ^ A * (1 / (m : ℝ)) ^ A := by
        rw [mul_assoc, mul_comm ((m : ℝ) ^ A), hx, mul_one]
    _ ≤ c * (1 / m) ^ A := mul_le_mul_of_nonneg_right hstep.le hxpos.le

end LateSmall

/-! ## Large-`m` parameters for Cases 1 and 2 (`SESSION 494`) -/

section Params
open Filter Topology

/-- `log^n m / (m − 1) → 0` along the naturals. -/
theorem tendsto_log_pow_div_pred (n : ℕ) :
    Tendsto (fun m : ℕ => Real.log m ^ n / ((m : ℝ) - 1)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) n one_ne_zero).comp tendsto_natCast_atTop_atTop
  refine h.congr fun m => ?_
  simp only [Function.comp, one_mul]; ring_nf

/-- **Case 1's thresholds hold for large `m`**: `4A log m/(m−1) ≤ ε²` and `4(3/4)^m m^A ≤ ε²`. -/
theorem case1_params (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m1 : ℕ, ∀ m, m1 ≤ m → 2 ≤ m ∧ 4 * (A * Real.log m / (m - 1)) ≤ ε ^ 2 ∧
      4 * (3 / 4 : ℝ) ^ m * (m : ℝ) ^ A ≤ ε ^ 2 := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have t1 := ((tendsto_log_pow_div_pred 1).const_mul ((4 : ℝ) * A))
  have t2 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one A (r := 3 / 4) (by norm_num [abs_of_pos])).const_mul 4
  rw [mul_zero] at t1 t2
  obtain ⟨a, ha⟩ := eventually_atTop.mp (t1.eventually (gt_mem_nhds hε2))
  obtain ⟨b, hb⟩ := eventually_atTop.mp (t2.eventually (gt_mem_nhds hε2))
  refine ⟨a + b + 2, fun m hm => ⟨by omega, ?_, ?_⟩⟩
  · have := ha m (by omega)
    simp only [pow_one] at this
    have e : 4 * (A * Real.log m / ((m : ℝ) - 1)) = 4 * A * (Real.log m / ((m : ℝ) - 1)) := by ring
    rw [e]; refine this.le
  · have := hb m (by omega)
    have e : 4 * (3 / 4 : ℝ) ^ m * (m : ℝ) ^ A = 4 * ((m : ℝ) ^ A * (3 / 4) ^ m) := by ring
    rw [e]; refine this.le

/-- **Case 2's numeric hypotheses hold for large `m`, uniformly in `s ≤ m/log² m`** (Tao's Case 2 range): `10s ≤ m`, the `hη` of
`Qt_case2`, and its `hK`. -/
theorem case2_params (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∀ s : ℕ, (s : ℝ) ≤ m / Real.log m ^ 2 →
      10 * s ≤ m ∧ Real.exp (A * Real.log m / (m - 1) / 2) * (20 / 21) ≤ 41 / 42 ∧
      882 * (21 * Chold) * (A * Real.log m / (m - 1)) * (s + 1) * Real.exp (A * Real.log m / (m - 1) * s / 2) ≤
        ε ^ 2 / 8 := by
  have hC : 0 ≤ Chold := tsum_nonneg fun p => mul_nonneg (hold_nonneg _ _) (by positivity)
  set η : ℕ → ℝ := fun m => A * Real.log m / ((m : ℝ) - 1)
  set u : ℕ → ℝ := fun m => A * ((m : ℝ) / (((m : ℝ) - 1) * Real.log m)) + A * (Real.log m ^ 1 / ((m : ℝ) - 1))
  have tL : Tendsto (fun m : ℕ => Real.log m) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tη : Tendsto η atTop (𝓝 0) := by
    have := (tendsto_log_pow_div_pred 1).const_mul (A : ℝ)
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    simp only [η, pow_one]; ring
  have ta : Tendsto (fun m : ℕ => (m : ℝ) / (((m : ℝ) - 1) * Real.log m)) atTop (𝓝 0) := by
    have tinv := (tL.inv_tendsto_atTop).const_mul 2
    rw [mul_zero] at tinv
    refine squeeze_zero' ?_ ?_ tinv
    · filter_upwards [eventually_ge_atTop 3, tL.eventually_ge_atTop 1] with m hm hL
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm
      have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      positivity
    · filter_upwards [eventually_ge_atTop 3, tL.eventually_ge_atTop 1] with m hm hL
      have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
      have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hL0 : (0 : ℝ) < Real.log m := by linarith
      show (m : ℝ) / (((m : ℝ) - 1) * Real.log m) ≤ 2 * (Real.log m)⁻¹
      rw [div_le_iff₀ (by positivity)]
      have e : 2 * (Real.log m)⁻¹ * (((m : ℝ) - 1) * Real.log m) = 2 * ((m : ℝ) - 1) := by field_simp
      rw [e]; linarith
  have tu : Tendsto u atTop (𝓝 0) := by
    have := (ta.const_mul (A : ℝ)).add ((tendsto_log_pow_div_pred 1).const_mul (A : ℝ))
    rw [mul_zero, add_zero] at this; refine this
  have tK : Tendsto (fun m => 882 * (21 * Chold) * u m * Real.exp (u m / 2)) atTop (𝓝 0) := by
    have tu2 : Tendsto (fun m => u m / 2) atTop (𝓝 0) := by have := tu.div_const 2; rw [zero_div] at this; refine this
    have := ((tu.const_mul (882 * (21 * Chold))).mul ((Real.continuous_exp.tendsto 0).comp tu2))
    simp only [mul_zero, zero_mul] at this
    refine this.congr fun m => ?_
    simp only [Function.comp]
  have tE : Tendsto (fun m => Real.exp (η m / 2) * (20 / 21)) atTop (𝓝 (20 / 21)) := by
    have tη2 : Tendsto (fun m => η m / 2) atTop (𝓝 0) := by have := tη.div_const 2; rw [zero_div] at this; refine this
    have := ((Real.continuous_exp.tendsto 0).comp tη2).mul_const (20 / 21 : ℝ)
    simp only [Real.exp_zero, one_mul] at this
    refine this
  have hε8 : 0 < ε ^ 2 / 8 := by positivity
  obtain ⟨a, ha⟩ := eventually_atTop.mp (tK.eventually (gt_mem_nhds hε8))
  obtain ⟨b, hb⟩ := eventually_atTop.mp (tE.eventually (gt_mem_nhds (by norm_num : (20 / 21 : ℝ) < 41 / 42)))
  obtain ⟨c, hc⟩ := eventually_atTop.mp (tL.eventually_ge_atTop 4)
  refine ⟨a + b + c + 3, fun m hm s hs => ?_⟩
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hL4 : (4 : ℝ) ≤ Real.log m := hc m (by omega)
  have hL0 : (0 : ℝ) < Real.log m := by linarith
  have hη0 : 0 ≤ η m := by simp only [η]; positivity
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  refine ⟨?_, (hb m (by omega)).le, ?_⟩
  · have h16 : (16 : ℝ) ≤ Real.log m ^ 2 := by nlinarith
    have : (10 * s : ℝ) ≤ m := by
      have h1 : (s : ℝ) * Real.log m ^ 2 ≤ m := by rw [le_div_iff₀ (by positivity)] at hs; refine hs
      have h0 : (0 : ℝ) ≤ m := by linarith
      nlinarith
    exact_mod_cast this
  · -- `η (s+1) ≤ u` and `η s / 2 ≤ u / 2`
    have hu : η m * (s + 1) ≤ u m := by
      have e : u m = η m * (m / Real.log m ^ 2 + 1) := by
        simp only [u, η]; field_simp
      rw [e]; refine mul_le_mul_of_nonneg_left (by linarith) hη0
    have hu2 : η m * s / 2 ≤ u m / 2 := by
      have : η m * s ≤ η m * (s + 1) := by nlinarith
      linarith
    have h := ha m (by omega)
    have hC' : 0 ≤ 882 * (21 * Chold) := by positivity
    calc 882 * (21 * Chold) * (A * Real.log m / (m - 1)) * (s + 1) * Real.exp (A * Real.log m / (m - 1) * s / 2)
        = 882 * (21 * Chold) * (η m * (s + 1)) * Real.exp (η m * s / 2) := by simp only [η]; ring
      _ ≤ 882 * (21 * Chold) * u m * Real.exp (u m / 2) := by
          gcongr
      _ ≤ ε ^ 2 / 8 := h.le

end Params

/-! ## Case 2 for large `m`, and for Tao's phase (`SESSION 495`) -/

/-- **Tao's Prop 7.8, Case 2, for large `m`** (any phase `φ`): there is `R₀` such that for `R ≥ R₀`, `A`, and `0 < ε ≤ 1/2` there is
`m₀` with the following. If `m ≥ m₀`, the window above `(N−m−1, l−3)` up to the row `ls` is white, and `ls − (l−3) ≤ m/log² m`, then
`Qt(N−m, l) ≤ m^{−A} M`. -/
theorem Qt_case2_large : ∃ R0 : ℕ, ∀ R, R0 ≤ R → ∀ (A : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
    ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∀ (φ : ℤ → ℤ → ℝ) (N : ℕ), m ≤ N → ∀ {M : ℝ},
      (∀ (j' : ℕ) (l' : ℤ), N - m < j' → j' ≤ N → (max ((N : ℝ) - j') 1) ^ A * Qt ε φ N j' l' ≤ M) →
      ∀ (l ls : ℤ), l - 3 ≤ ls → (((ls - (l - 3)).toNat : ℕ) : ℝ) ≤ m / Real.log m ^ 2 →
      (∀ j' l' : ℕ, j' ≤ 3 * (ls - (l - 3)).toNat / 10 + R → ls < l - 3 + l' → l - 3 + l' ≤ ls + R →
        ε < |φ (((N - m : ℕ) : ℤ) - 1 + j') (l - 3 + l')|) →
      Qt ε φ N (N - m) l ≤ (1 / m) ^ A * M := by
  obtain ⟨R0, hR0⟩ := window_half
  refine ⟨R0, fun R hR A ε hε hε1 => ?_⟩
  obtain ⟨m1, hm1⟩ := case1_params A hε
  obtain ⟨m2, hm2⟩ := case2_params A hε
  obtain ⟨m3, hm3⟩ := P_no_FP_by_small A (c := ε ^ 2 / 16) (by positivity)
  refine ⟨m2 + m3 + 2 * m1 + 2 * R + 4, fun m hm φ N hmN M hM l ls hls hs hwhite => ?_⟩
  set s := (ls - (l - 3)).toNat with hsdef
  have hsl : ((s : ℕ) : ℤ) = ls - (l - 3) := Int.toNat_of_nonneg (by omega)
  obtain ⟨h10, hη, hK⟩ := hm2 m (by omega) s hs
  refine Qt_case2 hε.le hε1 φ (by omega) hmN A hM l s R ?_ (hR0 R hR s) hη hK (hm3 m (by omega) s h10)
  intro j' l' hj1 hjw hsl' hl2
  obtain ⟨h2, ht, h4⟩ := hm1 (m - j') (by omega)
  refine ⟨h2, ht, h4, ?_⟩
  have hw := hwhite j' l' (by omega) (by omega) (by omega)
  have e1 : (((N - m + j' : ℕ) : ℤ) - 1) = ((N - m : ℕ) : ℤ) - 1 + j' := by push_cast; ring
  have e2 : l + l' - 3 = l - 3 + l' := by ring
  rw [e1, e2]; refine hw

/-- **Case 2 for Tao's phase**: with `R₀ ≤ R`, `1 ≤ R`, `18^R ε ≤ 1/100`, and `m ≥ m₀`, a black point `(N−m−1, l−3)` of `taoθ n ξ` (with
`1 ≤ N−m−1 ≤ J`, `2(J−1) < n`) lies below a triangle top `ls`. If `ls − (l−3) ≤ m/log² m`, then `Qt(N−m, l) ≤ m^{−A} M`. -/
theorem tao_Qt_case2 : ∃ R0 : ℕ, ∀ R, R0 ≤ R → 1 ≤ R → ∀ (A : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → (18 : ℝ) ^ R * ε ≤ 1 / 100 →
    ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∀ {n : ℕ} {ξ : ZMod (3 ^ n)}, ¬ 3 ∣ ξ.val → ∀ {J : ℤ}, 2 * (J - 1) < n →
      ∀ (N : ℕ), m ≤ N → ∀ {M : ℝ},
      (∀ (j' : ℕ) (l' : ℤ), N - m < j' → j' ≤ N → (max ((N : ℝ) - j') 1) ^ A * Qt ε (taoθ n ξ) N j' l' ≤ M) →
      ∀ l : ℤ, 1 ≤ ((N - m : ℕ) : ℤ) - 1 → ((N - m : ℕ) : ℤ) - 1 ≤ J →
        |taoθ n ξ (((N - m : ℕ) : ℤ) - 1) (l - 3)| ≤ ε →
        ∃ ls : ℤ, l - 3 ≤ ls ∧ ((((ls - (l - 3)).toNat : ℕ) : ℝ) ≤ m / Real.log m ^ 2 →
          Qt ε (taoθ n ξ) N (N - m) l ≤ (1 / m) ^ A * M) := by
  obtain ⟨R0, hR0⟩ := Qt_case2_large
  refine ⟨R0, fun R hR hR1 A ε hε hε1 h18 => ?_⟩
  obtain ⟨m0, hm0⟩ := hR0 R hR A hε hε1
  refine ⟨m0, fun m hm n ξ hξ J hJ N hmN M hM l hj1 hjJ hb => ?_⟩
  obtain ⟨ls, hls, hw⟩ := tao_window_white hξ hε h18 hR1 hJ hj1 hjJ hb
  refine ⟨ls, hls, fun hs => hm0 m hm (taoθ n ξ) N hmN hM l ls hls hs hw⟩

/-! ## Case 3's late first passage at ratio `3.989` (`SESSION 497`) -/

section Late08
open Filter Topology

/-- The Chernoff constant at ratio `3.989`: with `y = 997/1000` and `ρ = y²/(2−y)²`, `ρ^{1000} < y^{3989}`. -/
theorem chernoff_3989 : ((997 / 1000 : ℝ) ^ 2 / (2 - 997 / 1000) ^ 2) ^ 1000 < (997 / 1000) ^ 3989 := by
  rw [show (997 / 1000 : ℝ) ^ 2 / (2 - 997 / 1000) ^ 2 = (997 / 1003) ^ 2 by norm_num, ← pow_mul, div_pow, div_pow,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : (997 : ℕ) ^ (2 * 1000) * 1000 ^ 3989 < 997 ^ 3989 * 1003 ^ (2 * 1000) := by decide +kernel
  exact_mod_cast h

/-- **The late tail at Tao's ratio**: for `1000 s ≤ 3989 i₀`, `(ρ^{i₀}/y^s)^{1000} ≤ K^{i₀}` with `K = ρ^{1000}/y^{3989} < 1`. -/
theorem chernoff_ratio_le {s i0 : ℕ} (h : 1000 * s ≤ 3989 * i0) :
    (((997 / 1000 : ℝ) ^ 2 / (2 - 997 / 1000) ^ 2) ^ i0 / (997 / 1000) ^ s) ^ 1000 ≤
      (((997 / 1000 : ℝ) ^ 2 / (2 - 997 / 1000) ^ 2) ^ 1000 / (997 / 1000) ^ 3989) ^ i0 := by
  have key : ∀ ρ y : ℝ, 0 ≤ ρ → 0 < y → y ≤ 1 → (ρ ^ i0 / y ^ s) ^ 1000 ≤ (ρ ^ 1000 / y ^ 3989) ^ i0 := by
    intro ρ y hρ hy hy1
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm i0 1000, mul_comm s 1000]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_of_le_one hy.le hy1 ?_)
    omega
  refine key _ _ (by positivity) (by norm_num) (by norm_num)

/-- **Case 3's late first passage**: for `A` and `c > 0` there is `m₀` such that for `m ≥ m₀` and `100 s ≤ 317(m+1)` (the depth bound
(7.52)), first passage over `s` at a step `≥ ⌊4m/5⌋` has mass `≤ c m^{−A}`. -/
theorem late_08_small (A : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∀ s, 100 * s ≤ 317 * (m + 1) →
      ∑' j, ∑' l, (if 4 * m / 5 ≤ j then P (FP s j l) else 0) ≤ ENNReal.ofReal (c * (1 / m) ^ A) := by
  set ρ : ℝ := (997 / 1000 : ℝ) ^ 2 / (2 - 997 / 1000) ^ 2 with hρdef
  set K : ℝ := ρ ^ 1000 / (997 / 1000) ^ 3989
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρdef]; norm_num
  have hK0 : 0 ≤ K := by positivity
  have hK1 : K < 1 := by
    rw [div_lt_one (by positivity)]; refine chernoff_3989
  set r : ℝ := 9989 / 10000
  have hr : (3 / 4 : ℝ) ≤ r ^ 250 := by
    have h : 3 * (10000 : ℕ) ^ 250 ≤ 4 * 9989 ^ 250 := by decide +kernel
    have h' : (3 : ℝ) * 10000 ^ 250 ≤ 4 * 9989 ^ 250 := by exact_mod_cast h
    rw [show r ^ 250 = (9989 : ℝ) ^ 250 / 10000 ^ 250 by rw [div_pow]]
    rw [le_div_iff₀ (by positivity)]; linarith
  -- the two decaying sequences
  set c1 : ℝ := c * (1 - ρ) / 2
  have hc1 : 0 < c1 := by have : 0 < 1 - ρ := by linarith
                          positivity
  have t1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one (2000 * A) (r := K) (by rw [abs_of_nonneg hK0]; refine hK1)
  have t2 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (A + 1) (r := r) (by norm_num [r, abs_of_pos])).const_mul 10
  rw [mul_zero] at t2
  obtain ⟨a, ha⟩ := eventually_atTop.mp (t1.eventually (gt_mem_nhds (pow_pos hc1 2000)))
  obtain ⟨b, hb⟩ := eventually_atTop.mp (t2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c / 4)))
  refine ⟨a + b + 2000, fun m hm s hs => ?_⟩
  set i0 := 4 * m / 5 - m / 250
  have hi0 : i0 ≤ 4 * m / 5 := Nat.sub_le _ _
  have h := tsum_FP_late_le s (4 * m / 5) i0 hi0 (y := 997 / 1000) (by norm_num) (by norm_num) hρ1
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hmA : (0 : ℝ) < (m : ℝ) ^ A := by positivity
  have hx : (1 / (m : ℝ)) ^ A * (m : ℝ) ^ A = 1 := by
    rw [← mul_pow, one_div_mul_cancel (by positivity), one_pow]
  have hxpos : (0 : ℝ) < (1 / (m : ℝ)) ^ A := by positivity
  -- first term
  set Y : ℝ := ρ ^ i0 / (997 / 1000) ^ s
  have hY0 : 0 ≤ Y := by positivity
  have hY : Y ≤ c1 * (1 / m) ^ A := by
    have h1 : Y ^ 1000 ≤ K ^ i0 := chernoff_ratio_le (by omega)
    have h2 : Y ^ 2000 ≤ K ^ m := by
      calc Y ^ 2000 = (Y ^ 1000) ^ 2 := by rw [← pow_mul]
        _ ≤ (K ^ i0) ^ 2 := by gcongr
        _ = K ^ (2 * i0) := by rw [← pow_mul, mul_comm]
        _ ≤ K ^ m := pow_le_pow_of_le_one hK0 hK1.le (by omega)
    have h3 : K ^ m ≤ (c1 * (1 / m) ^ A) ^ 2000 := by
      have := (ha m (by omega)).le
      rw [mul_pow, ← pow_mul, mul_comm A 2000]
      have hm2 : (0 : ℝ) < (m : ℝ) ^ (2000 * A) := by positivity
      have hinv : (1 / (m : ℝ)) ^ (2000 * A) * (m : ℝ) ^ (2000 * A) = 1 := by
        rw [← mul_pow, one_div_mul_cancel (by positivity), one_pow]
      calc K ^ m = (m : ℝ) ^ (2000 * A) * K ^ m * (1 / (m : ℝ)) ^ (2000 * A) := by
            rw [mul_comm ((m : ℝ) ^ (2000 * A)), mul_assoc, mul_comm ((m : ℝ) ^ (2000 * A)), hinv, mul_one]
        _ ≤ c1 ^ 2000 * (1 / (m : ℝ)) ^ (2000 * A) := mul_le_mul_of_nonneg_right this (by positivity)
    refine (pow_le_pow_iff_left₀ hY0 (by positivity) (by norm_num : (2000 : ℕ) ≠ 0)).mp (h2.trans h3)
  have hT1 : ρ ^ i0 / (1 - ρ) / (997 / 1000) ^ s ≤ c / 2 * (1 / m) ^ A := by
    have e : ρ ^ i0 / (1 - ρ) / (997 / 1000) ^ s = Y / (1 - ρ) := by simp only [Y]; ring
    rw [e, div_le_iff₀ (by linarith)]
    calc Y ≤ c1 * (1 / m) ^ A := hY
      _ = c / 2 * (1 / m) ^ A * (1 - ρ) := by simp only [c1]; ring
  -- second term
  have hT2 : ((s : ℝ) + 1) * (3 / 4) ^ (4 * m / 5 - i0) ≤ c / 2 * (1 / m) ^ A := by
    have hJ : 4 * m / 5 - i0 = m / 250 := by omega
    rw [hJ]
    have hs1 : (s : ℝ) + 1 ≤ 10 * m := by
      have : s + 1 ≤ 10 * m := by omega
      exact_mod_cast this
    have hp : (3 / 4 : ℝ) ^ (m / 250) ≤ r ^ m * 2 := by
      have hr0 : (0 : ℝ) ≤ r := by norm_num [r]
      have hr1 : r ≤ 1 := by norm_num [r]
      have e : r ^ m = r ^ (250 * (m / 250)) * r ^ (m % 250) := by rw [← pow_add, Nat.div_add_mod]
      have hmod : (1 : ℝ) / 2 ≤ r ^ (m % 250) := by
        have : r ^ 250 ≤ r ^ (m % 250) := pow_le_pow_of_le_one hr0 hr1 (Nat.mod_lt _ (by norm_num)).le
        refine le_trans (by norm_num) (hr.trans this)
      have h1 : (3 / 4 : ℝ) ^ (m / 250) ≤ r ^ (250 * (m / 250)) := by
        rw [pow_mul]; gcongr
      have hX : (0 : ℝ) ≤ r ^ (250 * (m / 250)) := by positivity
      rw [e]; nlinarith
    have hb' := hb m (by omega)
    have hr0 : (0 : ℝ) ≤ r ^ m := by positivity
    have key : ((s : ℝ) + 1) * (3 / 4) ^ (m / 250) * (m : ℝ) ^ A ≤ c / 2 := by
      calc ((s : ℝ) + 1) * (3 / 4) ^ (m / 250) * (m : ℝ) ^ A ≤ 10 * m * (r ^ m * 2) * (m : ℝ) ^ A := by
            gcongr
        _ = 2 * (10 * ((m : ℝ) ^ (A + 1) * r ^ m)) := by ring
        _ ≤ c / 2 := by nlinarith
    calc ((s : ℝ) + 1) * (3 / 4) ^ (m / 250)
        = ((s : ℝ) + 1) * (3 / 4) ^ (m / 250) * (m : ℝ) ^ A * (1 / (m : ℝ)) ^ A := by
          rw [mul_assoc _ ((m : ℝ) ^ A), mul_comm ((m : ℝ) ^ A), hx, mul_one]
      _ ≤ c / 2 * (1 / m) ^ A := mul_le_mul_of_nonneg_right key hxpos.le
  linarith

end Late08

/-! ## Iterated first passage, Tao's (7.53) (`SESSION 498`) -/

/-- **Iterated first passage** (the recursion behind Tao's (7.53)): for a list of levels `s₁, s₂, …`, restart at the first passage over
`s₁`, keep the penalty of the step into the landing point, then restart over `s₂` from there, and so on. Once the list is empty, use the
terminal function `F`. Mass with no passage by the horizon `K` is counted as `1`. -/
noncomputable def Vit (ε : ℝ) (φ : ℤ → ℤ → ℝ) (F : ℕ → ℤ → ℤ → ENNReal) : List ℕ → ℕ → ℤ → ℤ → ENNReal
  | [], K, j, l => F K j l
  | s :: ss, K, j, l =>
      (∑ j' ∈ range (K + 1), ∑' l' : ℕ, P (FP s j' l') *
        (ENNReal.ofReal (cw ε φ (j + j' - 1) (l + l' - 3)) * Vit ε φ F ss (K - j') (j + j') (l + l'))) +
      P (⋃ j' ∈ range (K + 1), ⋃ l' : ℕ, FP s j' l')ᶜ

/-- `Vit` is monotone in the terminal function. -/
theorem Vit_mono {ε : ℝ} {φ : ℤ → ℤ → ℝ} {F G : ℕ → ℤ → ℤ → ENNReal} (h : ∀ K j l, F K j l ≤ G K j l) :
    ∀ (ss : List ℕ) (K : ℕ) (j l : ℤ), Vit ε φ F ss K j l ≤ Vit ε φ G ss K j l
  | [], K, j, l => h K j l
  | s :: ss, K, j, l => by
    simp only [Vit]
    gcongr with j' hj' l'
    refine Vit_mono h ss _ _ _

/-- **(7.53)**: `QG` is bounded by the iterated first-passage recursion with terminal `QG`, for any list of levels. -/
theorem QG_le_Vit {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) :
    ∀ (ss : List ℕ) (K : ℕ) (j l : ℤ),
      ENNReal.ofReal (QG ε φ K j l) ≤ Vit ε φ (fun K j l => ENNReal.ofReal (QG ε φ K j l)) ss K j l
  | [], K, j, l => le_rfl
  | s :: ss, K, j, l => by
    refine (QG_le_FP hε hε1 φ K j l s).trans ?_
    simp only [Vit]
    gcongr with j' hj' l'
    rw [ENNReal.ofReal_mul (cw_bounds hε hε1 φ _ _).1]
    gcongr
    refine QG_le_Vit hε hε1 φ ss _ _ _

/-! ## First passage is local in time, Tao's (7.48) (`SESSION 500`) -/

/-- **A renewal at a given place is `O(i^{−1/2})`-rare**: `P(A(i, l'')) ≤ √2/√(i+1)`, from `green_le`. -/
theorem P_Aset_le (i l'' : ℕ) : P (Aset i l'') ≤ ENNReal.ofReal (Real.sqrt 2 / Real.sqrt (i + 1)) := by
  rcases Nat.lt_or_ge i 2 with hi | hi
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.mpr ?_)
    rw [le_div_iff₀ (by positivity), one_mul]
    refine Real.sqrt_le_sqrt ?_
    have : (i : ℝ) ≤ 1 := by exact_mod_cast (by omega : i ≤ 1)
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  rcases Nat.lt_or_ge l'' 4 with hl | hl
  · have : P (Aset (m + 2) l'') = 0 := by
      rw [← measure_inter_conull (s := Aset (m + 2) l'') P_G2_compl]
      have : Aset (m + 2) l'' ∩ G2 = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨-, hB⟩ hg
        have := B_add_le hg 0 (m + 2)
        simp only [B, Finset.range_zero, Finset.sum_empty, zero_add] at this
        simp only [B] at hB
        omega
      rw [this, measure_empty]
    rw [this]; refine zero_le
  obtain ⟨L, rfl⟩ : ∃ L, l'' = L + 4 := ⟨l'' - 4, by omega⟩
  have e : Aset (m + 2) (L + 4) = {ω | ω (m + 1) = 3 ∧ B (m + 2) ω = L + 1 + 3} := by
    ext ω; simp only [Aset, Set.mem_ofPred_eq, show m + 2 - 1 = m + 1 by omega]
    constructor
    · rintro ⟨h | h, hB⟩
      · omega
      · refine ⟨h, by omega⟩
    · rintro ⟨h, hB⟩; refine ⟨Or.inr h, by omega⟩
  rw [e]
  refine (green_le m L).trans (ENNReal.ofReal_le_ofReal ?_)
  set a := Real.sqrt (2 * m + 2)
  set b := Real.sqrt ((((m + 2 : ℕ) : ℝ)) + 1)
  set c := Real.sqrt 2
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have ha2 : a ^ 2 = 2 * m + 2 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = (m : ℝ) + 3 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  have hc2 : c ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hbac : b ≤ 2 * a * c := by
    refine (pow_le_pow_iff_left₀ hb.le (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
    rw [mul_pow, mul_pow, ha2, hb2, hc2]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have h8 : (0 : ℝ) < 8 * (2 * m + 1) := by positivity
  have hq := div_nonneg (sq_nonneg ((L : ℝ) - 2 * (2 * m + 1))) h8.le
  have he1 : Real.exp (-(((L : ℝ) - 2 * (2 * m + 1)) ^ 2 / (8 * (2 * m + 1)))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have he2 : Real.exp (-(|(L : ℝ) - 2 * (2 * m + 1)| / 8)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := abs_nonneg ((L : ℝ) - 2 * (2 * m + 1)); linarith)
  calc 1 / 4 * (1 / a * (Real.exp (-(((L : ℝ) - 2 * (2 * m + 1)) ^ 2 / (8 * (2 * m + 1)))) +
        Real.exp (-(|(L : ℝ) - 2 * (2 * m + 1)| / 8))))
      ≤ 1 / 4 * (1 / a * 2) := by gcongr; linarith
    _ = 1 / (2 * a) := by field_simp; ring
    _ ≤ c / b := by
        rw [div_le_div_iff₀ (by positivity) hb]
        nlinarith


theorem hold_le_Chold (d L : ℕ) : hold d L ≤ Chold * (20 / 21 : ℝ) ^ (d + L) := by
  have hs := summable_hold_mul_exp
  have h := hs.le_tsum (d, L) (fun p _ => mul_nonneg (hold_nonneg _ _) (by positivity))
  simp only at h
  have e : hold d L = hold d L * (21 / 20 : ℝ) ^ (d + L) * (20 / 21) ^ (d + L) := by
    rw [mul_assoc, ← mul_pow]; norm_num
  rw [e]; gcongr; refine h

/-- `Σ_{n} (n+1) (20/21)^n = 441`, as a bound on partial sums. -/
theorem sum_succ_mul_pow_le (N : ℕ) : ∑ n ∈ range N, ((n : ℝ) + 1) * (20 / 21) ^ n ≤ 441 := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 20 / 21) (by norm_num [abs_of_pos])
  have h2 := hasSum_geometric_of_lt_one (r := (20 / 21 : ℝ)) (by norm_num) (by norm_num)
  have h := h1.add h2
  have e : (20 / 21 : ℝ) / (1 - 20 / 21) ^ 2 + (1 - 20 / 21)⁻¹ = 441 := by norm_num
  rw [e] at h
  have h' : HasSum (fun n : ℕ => ((n : ℝ) + 1) * (20 / 21) ^ n) 441 := by
    refine h.congr_fun fun n => ?_; ring
  rw [← h'.tsum_eq]
  refine h'.summable.sum_le_tsum _ fun n _ => by positivity

/-- **Tao's (7.48) in time**: first passage over any level `s` at a given step `j` has mass `≪ (j+1)^{−1/2}`:
`Σ_l P(FP s j l) ≤ 185220 √2 C / √(j+1)`. -/
theorem tsum_FP_time_le (s j : ℕ) :
    ∑' l, P (FP s j l) ≤ ENNReal.ofReal (185220 * Real.sqrt 2 * Chold / Real.sqrt (j + 1)) := by
  set r : ℝ := 20 / 21
  have hr0 : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hC : 0 ≤ Chold := tsum_nonneg fun p => mul_nonneg (hold_nonneg _ _) (by positivity)
  set a : ℕ → ℝ := fun i => Real.sqrt 2 / Real.sqrt (i + 1)
  have ha0 : ∀ i, 0 ≤ a i := fun i => by positivity
  set K : ℝ := ∑ i ∈ range j, ∑ l'' ∈ range (s + 1), a i * (Chold * (r ^ (j - i) * r ^ (s + 1 - l'')))
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l'' _ => by positivity
  -- pointwise in `l`
  have hpt : ∀ t : ℕ, P (FP s j (t + (s + 1))) ≤ ENNReal.ofReal (K * r ^ t) := by
    intro t
    refine (P_FP_le s j (t + (s + 1))).trans ?_
    have e : K * r ^ t = ∑ i ∈ range j, ∑ l'' ∈ range (s + 1),
        a i * (Chold * r ^ ((j - i) + (t + (s + 1) - l''))) := by
      simp only [K, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l'' hl'' => ?_
      rw [Finset.mem_range] at hl''
      rw [show t + (s + 1) - l'' = (s + 1 - l'') + t by omega, pow_add, pow_add]; ring
    rw [e, ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun l'' _ => by positivity)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun l'' _ => by positivity)]
    refine Finset.sum_le_sum fun l'' _ => ?_
    rw [ENNReal.ofReal_mul (ha0 i)]
    gcongr
    · refine P_Aset_le i l''
    · refine hold_le_Chold _ _
  -- levels `l ≤ s` carry no mass
  have hz : ∀ l, l < s + 1 → P (FP s j l) = 0 := fun l hl =>
    measure_mono_null (fun ω hω => absurd hω.2.2.2.1 (by omega)) measure_empty
  have hsum : ∑' l, P (FP s j l) ≤ ENNReal.ofReal (K * (1 - r)⁻¹) := by
    rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := s + 1), Finset.sum_eq_zero fun l hl => hz l (Finset.mem_range.mp hl),
      zero_add]
    refine (ENNReal.tsum_le_tsum hpt).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => by positivity) ((summable_geometric_of_lt_one hr0 hr1).mul_left K),
      tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
  -- `K ≤ 20 C Σ_i a_i r^{j−i}`
  have hgeo : ∑ l'' ∈ range (s + 1), r ^ (s + 1 - l'') ≤ 20 := by
    have e : ∑ l'' ∈ range (s + 1), r ^ (s + 1 - l'') = ∑ k ∈ range (s + 1), r ^ (k + 1) := by
      rw [← Finset.sum_range_reflect (fun k => r ^ (k + 1)) (s + 1)]
      refine Finset.sum_congr rfl fun l'' hl'' => ?_
      rw [Finset.mem_range] at hl''
      congr 1; omega
    rw [e]
    have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := s + 1) hr0 hr1
    rw [← Finset.range_eq_Ico, pow_zero] at hg
    calc ∑ k ∈ range (s + 1), r ^ (k + 1) = r * ∑ k ∈ range (s + 1), r ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ r * (1 / (1 - r)) := by gcongr
      _ = 20 := by norm_num [r]
  have hK : K ≤ 20 * Chold * ∑ i ∈ range j, a i * r ^ (j - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have e : ∑ l'' ∈ range (s + 1), a i * (Chold * (r ^ (j - i) * r ^ (s + 1 - l''))) =
        a i * Chold * r ^ (j - i) * ∑ l'' ∈ range (s + 1), r ^ (s + 1 - l'') := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l'' _ => by ring
    rw [e]
    have : 0 ≤ a i * Chold * r ^ (j - i) := by positivity
    calc a i * Chold * r ^ (j - i) * ∑ l'' ∈ range (s + 1), r ^ (s + 1 - l'') ≤ a i * Chold * r ^ (j - i) * 20 :=
          mul_le_mul_of_nonneg_left hgeo this
      _ = 20 * Chold * (a i * r ^ (j - i)) := by ring
  -- `Σ_i a_i r^{j−i} ≤ 441 √2/√(j+1)`
  have hJ : (0 : ℝ) < Real.sqrt (j + 1) := Real.sqrt_pos.mpr (by positivity)
  have ha : ∀ i ∈ range j, a i * r ^ (j - i) ≤ Real.sqrt 2 / Real.sqrt (j + 1) * (((j - 1 - i : ℕ) : ℝ) + 2) * r ^ (j - 1 - i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show j - 1 - i + 1 = j - i by omega]
    have hd : (((j - 1 - i : ℕ) : ℝ) + 2) = ((j : ℝ) - i + 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hd]
    have hai : a i ≤ Real.sqrt 2 / Real.sqrt (j + 1) * ((j : ℝ) - i + 1) := by
      simp only [a]
      have hi1 : (0 : ℝ) < Real.sqrt (i + 1) := Real.sqrt_pos.mpr (by positivity)
      have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hi1 hJ]
      have key : Real.sqrt (j + 1) ≤ ((j : ℝ) - i + 1) * Real.sqrt (i + 1) := by
        rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (j : ℝ) - i + 1), ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        have hd0 : (0 : ℝ) ≤ (j : ℝ) - i := by linarith
        nlinarith [mul_nonneg (sq_nonneg ((j : ℝ) - i)) (by linarith : (0 : ℝ) ≤ (i : ℝ) + 1), mul_nonneg hd0 hi0]
      have h2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith
    refine mul_le_mul_of_nonneg_right hai (by positivity)
  have hsum2 : ∑ i ∈ range j, a i * r ^ (j - i) ≤ Real.sqrt 2 / Real.sqrt (j + 1) * 441 := by
    refine (Finset.sum_le_sum ha).trans ?_
    rw [Finset.sum_range_reflect (fun d => Real.sqrt 2 / Real.sqrt (j + 1) * ((d : ℝ) + 2) * r ^ (d + 1)) j]
    have e : ∑ d ∈ range j, Real.sqrt 2 / Real.sqrt (j + 1) * ((d : ℝ) + 2) * r ^ (d + 1) =
        Real.sqrt 2 / Real.sqrt (j + 1) * ∑ d ∈ range j, (((d + 1 : ℕ) : ℝ) + 1) * r ^ (d + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by push_cast; ring
    rw [e]
    gcongr
    show ∑ d ∈ range j, (((d + 1 : ℕ) : ℝ) + 1) * (20 / 21 : ℝ) ^ (d + 1) ≤ 441
    have h := sum_succ_mul_pow_le (j + 1)
    rw [Finset.sum_range_succ'] at h
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one] at h
    linarith
  calc K * (1 - r)⁻¹ = 21 * K := by norm_num [r]; ring
    _ ≤ 21 * (20 * Chold * (Real.sqrt 2 / Real.sqrt (j + 1) * 441)) := by
        gcongr; refine hK.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity))
    _ = 185220 * Real.sqrt 2 * Chold / Real.sqrt (j + 1) := by ring

/-! ## First passage in time with its Gaussian, Tao's (7.48) (`SESSION 502`) -/

/-- Tao's profile `G`: a Gaussian of variance `≍ V` plus an exponential tail. -/
noncomputable def gaussT (x V : ℝ) : ℝ := Real.exp (-(x ^ 2 / (64 * V))) + Real.exp (-(|x| / 400))

theorem gaussT_pos (x V : ℝ) : 0 < gaussT x V := by unfold gaussT; positivity

/-- **The renewal bound with its Gaussian kept**: for `i < j` and `l'' ≤ s`, with `x = s + 3 − 4j`, `e = s+1−l''`, `d = j−i`,
`P(A(i, l'')) ≤ 2√2/√(i+1) · G(x, j+1) · e^{(e+d)/50}`. -/
theorem P_Aset_gauss {s j i l'' : ℕ} (hi : i < j) (hl : l'' ≤ s) :
    P (Aset i l'') ≤ ENNReal.ofReal (2 * Real.sqrt 2 / Real.sqrt (i + 1) * gaussT ((s : ℝ) + 3 - 4 * j) (j + 1) *
      Real.exp (1 / 50) ^ ((s + 1 - l'') + (j - i))) := by
  set x : ℝ := (s : ℝ) + 3 - 4 * j
  set n := (s + 1 - l'') + (j - i)
  have hE : 1 ≤ Real.exp (1 / 50) ^ n := one_le_pow₀ (Real.one_le_exp (by norm_num))
  have hEn : Real.exp (1 / 50) ^ n = Real.exp ((n : ℝ) / 50) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hG := gaussT_pos x (j + 1)
  -- the shift: if `|x| ≤ 8n`, the tail absorbs everything
  have hfar : |x| ≤ 8 * n → 1 ≤ gaussT x (j + 1) * Real.exp (1 / 50) ^ n := by
    intro h
    rw [hEn]
    have : Real.exp (-(|x| / 400)) * Real.exp ((n : ℝ) / 50) ≥ 1 := by
      rw [← Real.exp_add]; refine Real.one_le_exp (by linarith)
    have : Real.exp (-(|x| / 400)) * Real.exp ((n : ℝ) / 50) ≤ gaussT x (j + 1) * Real.exp ((n : ℝ) / 50) := by
      gcongr; unfold gaussT; linarith [Real.exp_pos (-(x ^ 2 / (64 * ((j : ℝ) + 1))))]
    linarith
  rcases Nat.lt_or_ge i 2 with hi2 | hi2
  · -- `i ≤ 1`: only `l'' ≤ 3` has mass
    rcases Nat.lt_or_ge l'' 4 with hl4 | hl4
    · refine prob_le_one.trans (ENNReal.one_le_ofReal.mpr ?_)
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 / Real.sqrt (i + 1) := by
        rw [le_div_iff₀ (by positivity), one_mul]
        refine Real.sqrt_le_sqrt ?_
        have : (i : ℝ) ≤ 1 := by exact_mod_cast (by omega : i ≤ 1)
        linarith
      have hx : |x| ≤ 8 * n := by
        have hn : s + 3 + 4 * j ≤ 8 * n := by omega
        have hn' : ((s : ℝ) + 3 + 4 * j) ≤ 8 * (n : ℝ) := by exact_mod_cast hn
        rw [abs_le]; constructor <;> (simp only [x]; nlinarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) j])
      have h2 := hfar hx
      have h3 : 0 ≤ gaussT x (j + 1) * Real.exp (1 / 50) ^ n := by positivity
      calc (1 : ℝ) ≤ 1 * (gaussT x (j + 1) * Real.exp (1 / 50) ^ n) := by linarith
        _ ≤ (2 * (Real.sqrt 2 / Real.sqrt (i + 1))) * (gaussT x (j + 1) * Real.exp (1 / 50) ^ n) := by
            gcongr; linarith
        _ = _ := by ring
    · have : Aset i l'' = ∅ := by
        ext ω; simp only [Aset, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h hB
        interval_cases i
        · simp [B] at hB; omega
        · rcases h with h | h
          · omega
          · simp [B] at hB h; omega
      rw [this, measure_empty]; refine zero_le
  rcases Nat.lt_or_ge l'' 4 with hl4 | hl4
  · have : P (Aset i l'') = 0 := by
      rw [← measure_inter_conull (s := Aset i l'') P_G2_compl]
      have : Aset i l'' ∩ G2 = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨-, hB⟩ hg
        have := B_add_le hg 0 i
        simp only [B, Finset.range_zero, Finset.sum_empty, zero_add] at this
        simp only [B] at hB
        omega
      rw [this, measure_empty]
    rw [this]; refine zero_le
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  obtain ⟨L, rfl⟩ : ∃ L, l'' = L + 4 := ⟨l'' - 4, by omega⟩
  have e : Aset (m + 2) (L + 4) = {ω | ω (m + 1) = 3 ∧ B (m + 2) ω = L + 1 + 3} := by
    ext ω; simp only [Aset, Set.mem_ofPred_eq, show m + 2 - 1 = m + 1 by omega]
    constructor
    · rintro ⟨h | h, hB⟩
      · omega
      · refine ⟨h, by omega⟩
    · rintro ⟨h, hB⟩; refine ⟨Or.inr h, by omega⟩
  rw [e]
  refine (green_le m L).trans (ENNReal.ofReal_le_ofReal ?_)
  set y : ℝ := (L : ℝ) - 2 * (2 * m + 1)
  set V : ℝ := 8 * (2 * m + 1)
  have hV : 0 < V := by positivity
  have hVj : 4 * V ≤ 64 * ((j : ℝ) + 1) := by
    have : (m : ℝ) + 2 + 1 ≤ j := by exact_mod_cast (by omega : m + 2 + 1 ≤ j)
    simp only [V]; nlinarith
  -- the bracket is `≤ 2 G(x, j+1) e^{n/50}`
  have hxy : |y - x| ≤ (s + 1 - (L + 4) : ℕ) + 4 * ((j - (m + 2) : ℕ) : ℝ) := by
    have e1 : (((s + 1 - (L + 4) : ℕ) : ℝ)) = (s : ℝ) + 1 - (L + 4) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have e2 : (((j - (m + 2) : ℕ) : ℝ)) = (j : ℝ) - (m + 2) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e1, e2]
    have : y - x = -((s : ℝ) + 1 - (L + 4)) + 4 * ((j : ℝ) - (m + 2)) := by simp only [y, x]; ring
    rw [this]
    have h1 : (0 : ℝ) ≤ (s : ℝ) + 1 - (L + 4) := by
      have : ((L + 4 : ℕ) : ℝ) ≤ s := by exact_mod_cast hl
      push_cast at this; linarith
    have h2 : (0 : ℝ) ≤ (j : ℝ) - (m + 2) := by
      have : ((m + 2 : ℕ) : ℝ) ≤ j := by exact_mod_cast hi.le
      push_cast at this; linarith
    rw [abs_le]; constructor <;> linarith
  have hn8 : (((s + 1 - (L + 4) : ℕ) : ℝ)) + 4 * ((j - (m + 2) : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
    simp only [n]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (s + 1 - (L + 4)), Nat.cast_nonneg (α := ℝ) (j - (m + 2))]
  have hbr : Real.exp (-(y ^ 2 / V)) + Real.exp (-(|y| / 8)) ≤ 2 * (gaussT x (j + 1) * Real.exp (1 / 50) ^ n) := by
    by_cases hc : 2 * |y - x| ≤ |x|
    · have hy : |x| / 2 ≤ |y| := by
        have h1 := abs_sub_abs_le_abs_sub x y
        have h2 : |x - y| = |y - x| := abs_sub_comm x y
        linarith
      have g1 : Real.exp (-(y ^ 2 / V)) ≤ Real.exp (-(x ^ 2 / (64 * ((j : ℝ) + 1)))) := by
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        have hy2 : x ^ 2 / 4 ≤ y ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hy 2
          rw [div_pow, sq_abs, sq_abs] at this; linarith
        calc x ^ 2 / (64 * ((j : ℝ) + 1)) ≤ x ^ 2 / (4 * V) := by
              gcongr
          _ = (x ^ 2 / 4) / V := by ring
          _ ≤ y ^ 2 / V := by gcongr
      have g2 : Real.exp (-(|y| / 8)) ≤ Real.exp (-(|x| / 400)) :=
        Real.exp_le_exp.mpr (by have := abs_nonneg x; linarith)
      have h3 : gaussT x (j + 1) ≤ gaussT x (j + 1) * Real.exp (1 / 50) ^ n := le_mul_of_one_le_right hG.le hE
      have h4 : 0 ≤ gaussT x (j + 1) * Real.exp (1 / 50) ^ n := by positivity
      have h5 : Real.exp (-(y ^ 2 / V)) + Real.exp (-(|y| / 8)) ≤ gaussT x (j + 1) := by unfold gaussT; linarith
      linarith
    · push Not at hc
      have hx8 : |x| ≤ 8 * n := by linarith
      have := hfar hx8
      have e1 : Real.exp (-(y ^ 2 / V)) ≤ 1 := Real.exp_le_one_iff.mpr (by have := div_nonneg (sq_nonneg y) hV.le; linarith)
      have e2 : Real.exp (-(|y| / 8)) ≤ 1 := Real.exp_le_one_iff.mpr (by have := abs_nonneg y; linarith)
      linarith
  -- the prefactor
  set a := Real.sqrt (2 * m + 2)
  set b := Real.sqrt ((((m + 2 : ℕ) : ℝ)) + 1)
  set c := Real.sqrt 2
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = 2 * m + 2 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = (m : ℝ) + 3 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  have hc2 : c ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hbac : b ≤ 2 * a * c := by
    refine (pow_le_pow_iff_left₀ hb.le (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
    rw [mul_pow, mul_pow, ha2, hb2, hc2]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hpre : 1 / 4 * (1 / a) * 2 ≤ 2 * c / b := by
    rw [show 1 / 4 * (1 / a) * 2 = 1 / (2 * a) by ring, div_le_div_iff₀ (by positivity) hb]
    nlinarith
  have hW : 0 ≤ gaussT x (j + 1) * Real.exp (1 / 50) ^ n := by positivity
  calc 1 / 4 * (1 / a * (Real.exp (-(y ^ 2 / V)) + Real.exp (-(|y| / 8))))
      ≤ 1 / 4 * (1 / a * (2 * (gaussT x (j + 1) * Real.exp (1 / 50) ^ n))) := by gcongr
    _ = (1 / 4 * (1 / a) * 2) * (gaussT x (j + 1) * Real.exp (1 / 50) ^ n) := by ring
    _ ≤ (2 * c / b) * (gaussT x (j + 1) * Real.exp (1 / 50) ^ n) := by gcongr
    _ = _ := by ring


theorem sum_succ_mul_pow_le' {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 35 / 36) (N : ℕ) :
    ∑ n ∈ range N, ((n : ℝ) + 1) * q ^ n ≤ 1296 := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 35 / 36) (by norm_num [abs_of_pos])
  have h2 := hasSum_geometric_of_lt_one (r := (35 / 36 : ℝ)) (by norm_num) (by norm_num)
  have h := h1.add h2
  have e : (35 / 36 : ℝ) / (1 - 35 / 36) ^ 2 + (1 - 35 / 36)⁻¹ = 1296 := by norm_num
  rw [e] at h
  have h' : HasSum (fun n : ℕ => ((n : ℝ) + 1) * (35 / 36) ^ n) 1296 := by
    refine h.congr_fun fun n => ?_; ring
  calc ∑ n ∈ range N, ((n : ℝ) + 1) * q ^ n ≤ ∑ n ∈ range N, ((n : ℝ) + 1) * (35 / 36) ^ n := by
        gcongr
    _ ≤ 1296 := by rw [← h'.tsum_eq]; refine h'.summable.sum_le_tsum _ fun n _ => by positivity

/-- **Tao's (7.48) in time, with the Gaussian**: with `x = s + 3 − 4j`,
`Σ_l P(FP s j l) ≤ 1905120 √2 C · G(x, j+1)/√(j+1)`, where `G(x,V) = e^{−x²/(64V)} + e^{−|x|/400}`. -/
theorem tsum_FP_time_gauss (s j : ℕ) :
    ∑' l, P (FP s j l) ≤ ENNReal.ofReal (1905120 * Real.sqrt 2 * Chold * gaussT ((s : ℝ) + 3 - 4 * j) (j + 1) /
      Real.sqrt (j + 1)) := by
  set r : ℝ := 20 / 21
  set E : ℝ := Real.exp (1 / 50)
  set q : ℝ := r * E
  set Φ : ℝ := gaussT ((s : ℝ) + 3 - 4 * j) (j + 1)
  have hr0 : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hE0 : 0 < E := Real.exp_pos _
  have hq0 : 0 ≤ q := by positivity
  have hq : q ≤ 35 / 36 := by
    have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 50) (by norm_num) (by norm_num)
    simp only [q, r, E]; nlinarith
  have hΦ : 0 < Φ := gaussT_pos _ _
  have hC : 0 ≤ Chold := tsum_nonneg fun p => mul_nonneg (hold_nonneg _ _) (by positivity)
  set b : ℕ → ℕ → ℝ := fun i l'' => 2 * Real.sqrt 2 / Real.sqrt (i + 1) * Φ * E ^ ((s + 1 - l'') + (j - i))
  have hb0 : ∀ i l'', 0 ≤ b i l'' := fun i l'' => by positivity
  set K : ℝ := ∑ i ∈ range j, ∑ l'' ∈ range (s + 1), b i l'' * (Chold * (r ^ (j - i) * r ^ (s + 1 - l'')))
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l'' _ => by positivity
  have hpt : ∀ t : ℕ, P (FP s j (t + (s + 1))) ≤ ENNReal.ofReal (K * r ^ t) := by
    intro t
    refine (P_FP_le s j (t + (s + 1))).trans ?_
    have e : K * r ^ t = ∑ i ∈ range j, ∑ l'' ∈ range (s + 1),
        b i l'' * (Chold * r ^ ((j - i) + (t + (s + 1) - l''))) := by
      simp only [K, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l'' hl'' => ?_
      rw [Finset.mem_range] at hl''
      rw [show t + (s + 1) - l'' = (s + 1 - l'') + t by omega, pow_add, pow_add]; ring
    rw [e, ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun l'' _ => by positivity)]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun l'' _ => by positivity)]
    refine Finset.sum_le_sum fun l'' hl'' => ?_
    rw [ENNReal.ofReal_mul (hb0 i l'')]
    gcongr
    · refine P_Aset_gauss (Finset.mem_range.mp hi) (by have := Finset.mem_range.mp hl''; omega)
    · refine hold_le_Chold _ _
  have hz : ∀ l, l < s + 1 → P (FP s j l) = 0 := fun l hl =>
    measure_mono_null (fun ω hω => absurd hω.2.2.2.1 (by omega)) measure_empty
  have hsum : ∑' l, P (FP s j l) ≤ ENNReal.ofReal (K * (1 - r)⁻¹) := by
    rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := s + 1), Finset.sum_eq_zero fun l hl => hz l (Finset.mem_range.mp hl),
      zero_add]
    refine (ENNReal.tsum_le_tsum hpt).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => by positivity) ((summable_geometric_of_lt_one hr0 hr1).mul_left K),
      tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the overshoot sum
  have hgeo : ∑ l'' ∈ range (s + 1), q ^ (s + 1 - l'') ≤ 35 := by
    have e : ∑ l'' ∈ range (s + 1), q ^ (s + 1 - l'') = ∑ k ∈ range (s + 1), q ^ (k + 1) := by
      rw [← Finset.sum_range_reflect (fun k => q ^ (k + 1)) (s + 1)]
      refine Finset.sum_congr rfl fun l'' hl'' => ?_
      rw [Finset.mem_range] at hl''
      congr 1; omega
    rw [e]
    have hq1 : q < 1 := by linarith
    have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := s + 1) hq0 hq1
    rw [← Finset.range_eq_Ico, pow_zero] at hg
    calc ∑ k ∈ range (s + 1), q ^ (k + 1) = q * ∑ k ∈ range (s + 1), q ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ q * (1 / (1 - q)) := by gcongr
      _ ≤ 35 := by rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have hK : K ≤ 2 * Real.sqrt 2 * Φ * Chold * 35 * ∑ i ∈ range j, 1 / Real.sqrt (i + 1) * q ^ (j - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have e : ∑ l'' ∈ range (s + 1), b i l'' * (Chold * (r ^ (j - i) * r ^ (s + 1 - l''))) =
        2 * Real.sqrt 2 * Φ * Chold * (1 / Real.sqrt (i + 1) * q ^ (j - i)) * ∑ l'' ∈ range (s + 1), q ^ (s + 1 - l'') := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l'' _ => ?_
      simp only [b, q]; rw [pow_add, mul_pow, mul_pow]; ring
    rw [e]
    have : 0 ≤ 2 * Real.sqrt 2 * Φ * Chold * (1 / Real.sqrt (i + 1) * q ^ (j - i)) := by positivity
    calc _ ≤ 2 * Real.sqrt 2 * Φ * Chold * (1 / Real.sqrt (i + 1) * q ^ (j - i)) * 35 := mul_le_mul_of_nonneg_left hgeo this
      _ = _ := by ring
  have hJ : (0 : ℝ) < Real.sqrt (j + 1) := Real.sqrt_pos.mpr (by positivity)
  have ha : ∀ i ∈ range j, 1 / Real.sqrt (i + 1) * q ^ (j - i) ≤
      1 / Real.sqrt (j + 1) * (((j - 1 - i + 1 : ℕ) : ℝ) + 1) * q ^ (j - 1 - i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show j - 1 - i + 1 = j - i by omega]
    have hd : (((j - i : ℕ) : ℝ) + 1) = ((j : ℝ) - i + 1) := by
      rw [Nat.cast_sub (by omega)]
    rw [hd]
    have hai : 1 / Real.sqrt (i + 1) ≤ 1 / Real.sqrt (j + 1) * ((j : ℝ) - i + 1) := by
      have hi1 : (0 : ℝ) < Real.sqrt (i + 1) := Real.sqrt_pos.mpr (by positivity)
      have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hi1 hJ]
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (j : ℝ) - i + 1)]
      simp only [one_mul]
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hd0 : (0 : ℝ) ≤ (j : ℝ) - i := by linarith
      nlinarith [mul_nonneg (sq_nonneg ((j : ℝ) - i)) (by linarith : (0 : ℝ) ≤ (i : ℝ) + 1), mul_nonneg hd0 hi0]
    refine mul_le_mul_of_nonneg_right hai (by positivity)
  have hsum2 : ∑ i ∈ range j, 1 / Real.sqrt (i + 1) * q ^ (j - i) ≤ 1 / Real.sqrt (j + 1) * 1296 := by
    refine (Finset.sum_le_sum ha).trans ?_
    rw [Finset.sum_range_reflect (fun d => 1 / Real.sqrt (j + 1) * (((d + 1 : ℕ) : ℝ) + 1) * q ^ (d + 1)) j]
    have e : ∑ d ∈ range j, 1 / Real.sqrt (j + 1) * (((d + 1 : ℕ) : ℝ) + 1) * q ^ (d + 1) =
        1 / Real.sqrt (j + 1) * ∑ d ∈ range j, (((d + 1 : ℕ) : ℝ) + 1) * q ^ (d + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    rw [e]
    gcongr
    have h := sum_succ_mul_pow_le' hq0 hq (j + 1)
    rw [Finset.sum_range_succ'] at h
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one] at h
    linarith
  calc K * (1 - r)⁻¹ = 21 * K := by norm_num [r]; ring
    _ ≤ 21 * (2 * Real.sqrt 2 * Φ * Chold * 35 * (1 / Real.sqrt (j + 1) * 1296)) := by
        gcongr; refine hK.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity))
    _ = 1905120 * Real.sqrt 2 * Chold * Φ / Real.sqrt (j + 1) := by ring

/-! ## Late first passage, sharp form (`SESSION 503`) -/

theorem B_mono (ω : ℕ → ℕ) {i k : ℕ} (h : i ≤ k) : B i ω ≤ B k ω :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- **Late first passage, sharp form**: for `i₀ ≤ J`, `P(j_FP ≥ J) ≤ P(B_{i₀} ≤ s) + i₀ (3/4)^{J−i₀}`. Split at the last renewal `i`
before first passage. If `i ≥ i₀`, then `B_{i₀} ≤ B_i ≤ s`. If `i < i₀`, then the steps `i, …, i + J − i₀ − 1` contain no `3`. -/
theorem tsum_FP_late_sharp (s J i0 : ℕ) (hi0 : i0 ≤ J) :
    ∑' j, ∑' l, (if J ≤ j then P (FP s j l) else 0) ≤
      P {ω | B i0 ω ≤ s} + ENNReal.ofReal (i0 * (3 / 4) ^ (J - i0)) := by
  classical
  set F : ℕ × ℕ → Set (ℕ → ℕ) := fun p => if J ≤ p.1 then FP s p.1 p.2 else ∅
  have hdisj : Pairwise (Function.onFun Disjoint F) := by
    intro p q hpq
    have := FP_disjoint s hpq
    simp only [Function.onFun, F] at this ⊢
    split_ifs
    · refine this
    all_goals simp
  have hmeas : ∀ p, MeasurableSet (F p) := fun p => by
    simp only [F]; split_ifs
    · refine measurableSet_FP s p.1 p.2
    · refine MeasurableSet.empty
  have e : ∑' j, ∑' l, (if J ≤ j then P (FP s j l) else 0) = P (⋃ p, F p) := by
    rw [measure_iUnion hdisj hmeas, ENNReal.tsum_prod']
    refine tsum_congr fun j => tsum_congr fun l => ?_
    simp only [F]; split_ifs <;> simp
  rw [e]
  have hsub : (⋃ p, F p) ⊆ {ω | B i0 ω ≤ s} ∪ ⋃ i ∈ range i0, {ω | ∀ t < J - i0, ω (i + t) ≠ 3} := by
    intro ω hω
    obtain ⟨⟨j, l⟩, hp⟩ := Set.mem_iUnion.mp hω
    simp only [F] at hp
    split_ifs at hp with hJ
    · obtain ⟨hj1, -, -, -, hfirst⟩ := hp
      set S := (range j).filter (fun k => k = 0 ∨ ω (k - 1) = 3)
      have hS : S.Nonempty := ⟨0, by simp [S]; omega⟩
      set i := S.max' hS
      have hiS : i ∈ S := S.max'_mem hS
      simp only [S, Finset.mem_filter, Finset.mem_range] at hiS
      obtain ⟨hij, hren⟩ := hiS
      have hBi : B i ω ≤ s := by
        rcases Nat.eq_zero_or_pos i with h0 | hpos
        · rw [h0]; simp [B]
        · rcases hren with h0' | h3
          · omega
          · refine hfirst i hpos hij h3
      by_cases hi : i0 ≤ i
      · left; refine le_trans (B_mono ω hi) hBi
      · right
        refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (by omega), fun t ht h3 => ?_⟩
        have hk : i + t + 1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, Or.inr (by rw [show i + t + 1 - 1 = i + t by omega]; refine h3)⟩
        have := S.le_max' _ hk
        omega
    · simp at hp
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp only [P_no_three]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-! ## First passage concentrates at scale `√s` (`SESSION 504`) -/

/-- `log(1+x) − log(1−x) ≥ 2x` for `0 ≤ x < 1` (the first term of the `artanh` series). -/
theorem two_mul_le_log_sub_log {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 2 * x ≤ Real.log (1 + x) - Real.log (1 - x) := by
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg hx0]; refine hx1)
  have := sum_le_hasSum (range 1) (fun n _ => by positivity) h
  simpa using this

/-- `log(1+u) ≥ 2u/(2+u)` for `u ≥ 0`. -/
theorem log_one_add_ge {u : ℝ} (hu : 0 ≤ u) : 2 * u / (2 + u) ≤ Real.log (1 + u) := by
  have hx0 : 0 ≤ u / (2 + u) := by positivity
  have hx1 : u / (2 + u) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h := two_mul_le_log_sub_log hx0 hx1
  have e1 : (1 + u / (2 + u)) = (2 + 2 * u) / (2 + u) := by field_simp; ring
  have e2 : (1 - u / (2 + u)) = 2 / (2 + u) := by field_simp; ring
  rw [e1, e2, ← Real.log_div (by positivity) (by positivity),
    show (2 + 2 * u) / (2 + u) / (2 / (2 + u)) = 1 + u by field_simp] at h
  calc 2 * u / (2 + u) = 2 * (u / (2 + u)) := by ring
    _ ≤ _ := h

/-- `−log(1−u) ≤ u + 2u²` for `0 ≤ u ≤ 1/2`. -/
theorem neg_log_one_sub_le {u : ℝ} (hu : u ≤ 1 / 2) : -Real.log (1 - u) ≤ u + 2 * u ^ 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 - u) (by linarith)
  have h1 : (1 - u)⁻¹ - 1 ≤ u + 2 * u ^ 2 := by
    rw [inv_eq_one_div, div_sub_one (by linarith), div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- **Chernoff just below `1`**: at `y = 1 − u`, `ρ^{i₀}/y^s ≤ e^{−u(4i₀ − s) + 2su²}`. -/
theorem chernoff_low {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 2) (i0 s : ℕ) :
    ((1 - u) ^ 2 / (2 - (1 - u)) ^ 2) ^ i0 / (1 - u) ^ s ≤
      Real.exp (-(u * (4 * i0 - s)) + 2 * s * u ^ 2) := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < 1 + u := by linarith
  set L1 := Real.log (1 - u)
  set L2 := Real.log (1 + u)
  have e : ((1 - u) ^ 2 / (2 - (1 - u)) ^ 2) ^ i0 / (1 - u) ^ s = Real.exp (i0 * (2 * L1 - 2 * L2) - s * L1) := by
    rw [show 2 - (1 - u) = 1 + u by ring, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_sub,
      show 2 * L1 = (2 : ℕ) * L1 by norm_num, show 2 * L2 = (2 : ℕ) * L2 by norm_num, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log h1, Real.exp_log h2]
  rw [e]
  refine Real.exp_le_exp.mpr ?_
  have hA := two_mul_le_log_sub_log hu0.le (by linarith)
  have hB := neg_log_one_sub_le hu
  have hi : (0 : ℝ) ≤ i0 := Nat.cast_nonneg i0
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  nlinarith [mul_le_mul_of_nonneg_left hA hi, mul_le_mul_of_nonneg_left hB hs]

/-- **Chernoff just above `1`**: at `y = 1 + u` with `4J ≤ s + 1`, `ρ^J/y^{s+1} ≤ e^{−u(s+1−4J) + 2(s+1)u²}`. -/
theorem chernoff_high {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) {s J : ℕ} (hJ : 4 * J ≤ s + 1) :
    ((1 + u) ^ 2 / (2 - (1 + u)) ^ 2) ^ J / (1 + u) ^ (s + 1) ≤
      Real.exp (-(u * ((s : ℝ) + 1 - 4 * J)) + 2 * ((s : ℝ) + 1) * u ^ 2) := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < 1 + u := by linarith
  set L1 := Real.log (1 - u)
  set L2 := Real.log (1 + u)
  have e : ((1 + u) ^ 2 / (2 - (1 + u)) ^ 2) ^ J / (1 + u) ^ (s + 1) =
      Real.exp (J * (2 * L2 - 2 * L1) - ((s + 1 : ℕ) : ℝ) * L2) := by
    rw [show 2 - (1 + u) = 1 - u by ring, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_sub,
      show 2 * L1 = (2 : ℕ) * L1 by norm_num, show 2 * L2 = (2 : ℕ) * L2 by norm_num, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log h1, Real.exp_log h2]
  rw [e]
  refine Real.exp_le_exp.mpr ?_
  have hA : L2 ≤ u := by have := Real.log_le_sub_one_of_pos h2; linarith
  have hB := neg_log_one_sub_le hu
  have hC : u - u ^ 2 / 2 ≤ L2 := by
    refine le_trans ?_ (log_one_add_ge hu0)
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hJ' : 4 * (J : ℝ) ≤ s + 1 := by exact_mod_cast hJ
  have hj0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (show 2 * L2 - 2 * L1 ≤ 4 * u + 4 * u ^ 2 by linarith) hj0,
    mul_le_mul_of_nonneg_left hC (by positivity : (0 : ℝ) ≤ (s : ℝ) + 1), sq_nonneg u]

/-- **First passage concentrates late**: for `i₀ ≤ J` and `0 < u ≤ 1/2`,
`P(j_FP ≥ J) ≤ e^{−u(4i₀ − s) + 2su²} + i₀(3/4)^{J−i₀}`. -/
theorem fp_conc_late (s J i0 : ℕ) (hi0 : i0 ≤ J) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    ∑' j, ∑' l, (if J ≤ j then P (FP s j l) else 0) ≤
      ENNReal.ofReal (Real.exp (-(u * (4 * i0 - s)) + 2 * s * u ^ 2) + i0 * (3 / 4) ^ (J - i0)) := by
  refine (tsum_FP_late_sharp s J i0 hi0).trans ?_
  rw [ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
  refine add_le_add ?_ le_rfl
  refine (P_B_le_chernoff (y := 1 - u) (by linarith) (by linarith) i0 s).trans (ENNReal.ofReal_le_ofReal ?_)
  refine chernoff_low hu0 hu i0 s

/-- **First passage concentrates early**: for `4J ≤ s + 1` and `0 ≤ u ≤ 1/2`,
`P(j_FP ≤ J) ≤ e^{−u(s+1−4J) + 2(s+1)u²}`. -/
theorem fp_conc_early (s J : ℕ) (hJ : 4 * J ≤ s + 1) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    ∑ j ∈ range (J + 1), ∑' l, P (FP s j l) ≤
      ENNReal.ofReal (Real.exp (-(u * ((s : ℝ) + 1 - 4 * J)) + 2 * ((s : ℝ) + 1) * u ^ 2)) := by
  refine (tsum_FP_early_le s J (y := 1 + u) (by linarith) (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  refine chernoff_high hu0 hu hJ

/-! ## First passage near a separated set, Lemma 7.10's counting (`SESSION 505`) -/

/-- An `s'`-separated set has at most `L/s' + 1` points in `[a, a+L]`: `σ ↦ (σ − a)/s'` is injective on it. -/
theorem card_sep_le (S : Finset ℕ) {s' : ℕ} (hs' : 0 < s') (hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → a + s' ≤ b) (a L : ℕ) :
    (S.filter fun σ => a ≤ σ ∧ σ ≤ a + L).card ≤ L / s' + 1 := by
  have h := Finset.card_le_card_of_injOn (fun σ => (σ - a) / s') (s := S.filter fun σ => a ≤ σ ∧ σ ≤ a + L)
    (t := range (L / s' + 1)) ?_ ?_
  · simpa using h
  · intro σ hσ
    simp only [coe_filter, Set.mem_ofPred_eq] at hσ
    simp only [coe_range, Set.mem_Iio]
    have := Nat.div_le_div_right (c := s') (show σ - a ≤ L by omega)
    omega
  · intro x hx y hy hxy
    simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
    simp only at hxy
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have hs := hsep x hx.1 y hy.1 h
      have : (x - a) / s' + 1 ≤ (y - a) / s' := by
        rw [← Nat.add_div_right _ hs']; refine Nat.div_le_div_right (by omega)
      omega
    · have hs := hsep y hy.1 x hx.1 h
      have : (y - a) / s' + 1 ≤ (x - a) / s' := by
        rw [← Nat.add_div_right _ hs']; refine Nat.div_le_div_right (by omega)
      omega

/-- **Times near a separated set**: at most `((J₁ + 2D − J₀)/s' + 1)(2D + 1)` times in `(J₀, J₁)` lie within `D` of an
`s'`-separated set. -/
theorem card_near_sep (S : Finset ℕ) {s' : ℕ} (hs' : 0 < s') (hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → a + s' ≤ b)
    (J0 J1 D : ℕ) :
    ((Ioo J0 J1).filter fun j => ∃ σ ∈ S, j ≤ σ + D ∧ σ ≤ j + D).card ≤ ((J1 + 2 * D - J0) / s' + 1) * (2 * D + 1) := by
  set T := S.filter fun σ => J0 - D ≤ σ ∧ σ ≤ J0 - D + (J1 + 2 * D - J0)
  have hsub : ((Ioo J0 J1).filter fun j => ∃ σ ∈ S, j ≤ σ + D ∧ σ ≤ j + D) ⊆ T.biUnion fun σ => Icc (σ - D) (σ + D) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hj
    obtain ⟨⟨h0, h1⟩, σ, hσ, hjσ, hσj⟩ := hj
    refine Finset.mem_biUnion.mpr ⟨σ, ?_, ?_⟩
    · simp only [T, Finset.mem_filter]; refine ⟨hσ, by omega, by omega⟩
    · simp only [Finset.mem_Icc]; omega
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ σ ∈ T, (Icc (σ - D) (σ + D)).card ≤ ∑ _σ ∈ T, (2 * D + 1) :=
        Finset.sum_le_sum fun σ _ => by rw [Nat.card_Icc]; omega
    _ = T.card * (2 * D + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_sep_le S hs' hsep _ _)

/-- **First passage on a set of times**: for any finite set `T` of times, `P(j_FP ∈ T)` is at most the early tail up to `J₀`,
plus `#(T ∩ (J₀, J₁))` times the sup bound at `J₀ + 1`, plus the late tail from `J₁`. -/
theorem sum_FP_on_le (s J0 J1 : ℕ) (T : Finset ℕ) :
    ∑ j ∈ T, ∑' l, P (FP s j l) ≤
      ((T.filter fun j => J0 < j ∧ j < J1).card : ENNReal) *
          ENNReal.ofReal (185220 * Real.sqrt 2 * Chold / Real.sqrt (J0 + 2)) +
        ∑ j ∈ range (J0 + 1), ∑' l, P (FP s j l) + ∑' j, ∑' l, (if J1 ≤ j then P (FP s j l) else 0) := by
  set f : ℕ → ENNReal := fun j => ∑' l, P (FP s j l)
  rw [← Finset.sum_filter_add_sum_filter_not T (fun j => J0 < j ∧ j < J1)]
  rw [add_assoc]
  refine add_le_add ?_ ?_
  · rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
    simp only [Finset.mem_filter] at hj
    refine (tsum_FP_time_le s j).trans (ENNReal.ofReal_le_ofReal ?_)
    have hC : 0 ≤ Chold := tsum_nonneg fun p => mul_nonneg (hold_nonneg _ _) (by positivity)
    have hj' : (J0 : ℝ) + 2 ≤ j + 1 := by have : J0 + 1 ≤ j := hj.2.1; exact_mod_cast (by omega : J0 + 2 ≤ j + 1)
    gcongr
  · rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => j ≤ J0)]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => zero_le
      simp only [Finset.mem_filter] at hj; refine Finset.mem_range.mpr (by omega)
    · calc ∑ j ∈ (T.filter fun j => ¬(J0 < j ∧ j < J1)).filter (fun j => ¬j ≤ J0), f j
          = ∑ j ∈ (T.filter fun j => ¬(J0 < j ∧ j < J1)).filter (fun j => ¬j ≤ J0),
              ∑' l, (if J1 ≤ j then P (FP s j l) else 0) :=
            Finset.sum_congr rfl fun j hj => by
              simp only [Finset.mem_filter] at hj
              simp only [f]; refine tsum_congr fun l => by rw [if_pos (by omega)]
        _ ≤ _ := ENNReal.sum_le_tsum _

/-- **First passage near a separated set** (the counting step of Tao's Lemma 7.10): for an `s'`-separated set `S` and
radius `D`, `P(j_FP` within `D` of `S) ≤ ((J₁ + 2D − J₀)/s' + 1)(2D+1) · C'/√(J₀+2)` plus the early and late tails. -/
theorem sum_FP_near_sep (s J0 J1 D : ℕ) (S : Finset ℕ) {s' : ℕ} (hs' : 0 < s')
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → a + s' ≤ b) (K : ℕ) :
    ∑ j ∈ (range K).filter (fun j => ∃ σ ∈ S, j ≤ σ + D ∧ σ ≤ j + D), ∑' l, P (FP s j l) ≤
      ((((J1 + 2 * D - J0) / s' + 1) * (2 * D + 1) : ℕ) : ENNReal) *
          ENNReal.ofReal (185220 * Real.sqrt 2 * Chold / Real.sqrt (J0 + 2)) +
        ∑ j ∈ range (J0 + 1), ∑' l, P (FP s j l) + ∑' j, ∑' l, (if J1 ≤ j then P (FP s j l) else 0) := by
  refine (sum_FP_on_le s J0 J1 _).trans ?_
  gcongr
  refine (Finset.card_le_card fun j hj => ?_).trans (card_near_sep S hs' hsep J0 J1 D)
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo] at hj ⊢
  refine ⟨⟨hj.2.1, hj.2.2⟩, hj.1.2⟩

/-! ## Fresh walk after first passage (`SESSION 507`) -/

/-- **Blocks are stationary**: the law of `b_{i+1..i+m}` does not depend on the offset `i`. -/
theorem P_Rb_preimage (i m : ℕ) (E : Set (Fin m → ℕ)) : P (Rb i m ⁻¹' E) = P (Rb 0 m ⁻¹' E) := by
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  have key : ∀ k, P (Rb k m ⁻¹' E) = ∫⁻ ω, E.indicator 1 (Rb k m ω) ∂P := fun k => by
    rw [← lintegral_indicator_one ((measurable_Rb k m) hE)]
    refine lintegral_congr fun ω => ?_
    simp only [Set.indicator, Set.mem_preimage, Pi.one_apply]
    rfl
  rw [key, key, lintegral_Rb, lintegral_Rb]

/-- **Fresh walk after first passage** (strong Markov in event form): `P(FP s j l ∩ {b_{j+1..j+n} ∈ E}) = P(FP s j l) · P(b_{1..n} ∈ E)`. -/
theorem P_FP_inter_Rb (s j l n : ℕ) (E : Set (Fin n → ℕ)) :
    P (FP s j l ∩ Rb j n ⁻¹' E) = P (FP s j l) * P (Rb 0 n ⁻¹' E) := by
  rw [← P_Rb_preimage j n E, FP_eq_preimage]
  refine (indepFun_R_Rb j n).measure_inter_preimage_eq_mul _ _ (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet

theorem B_add (j n : ℕ) (ω : ℕ → ℕ) : B (j + n) ω = B j ω + ∑ t, Rb j n ω t := by
  simp only [B, Rb]
  rw [Finset.sum_range_add, Fin.sum_univ_eq_sum_range (fun t => ω (j + t)) n]

theorem B_eq_Rb (n : ℕ) (ω : ℕ → ℕ) : B n ω = ∑ t, Rb 0 n ω t := by
  have := B_add 0 n ω; simpa [B] using this

/-- **Increment tail after first passage**: `P(FP s j l ∧ B_{j+n} − B_j ≥ x) ≤ P(FP s j l) · (y²/(2−y)²)^n / y^x` for `1 ≤ y < 2`. -/
theorem P_FP_inc_ge (s j l n x : ℕ) {y : ℝ} (hy1 : 1 ≤ y) (hy2 : y < 2) :
    P (FP s j l ∩ {ω | B j ω + x ≤ B (j + n) ω}) ≤ P (FP s j l) * ENNReal.ofReal ((y ^ 2 / (2 - y) ^ 2) ^ n / y ^ x) := by
  have e : FP s j l ∩ {ω | B j ω + x ≤ B (j + n) ω} = FP s j l ∩ Rb j n ⁻¹' {v | x ≤ ∑ t, v t} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, B_add]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, by omega⟩
  rw [e, P_FP_inter_Rb]
  gcongr
  have e2 : Rb 0 n ⁻¹' {v | x ≤ ∑ t, v t} = {ω | x ≤ B n ω} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, B_eq_Rb]
  rw [e2]; refine P_B_ge_chernoff hy1 hy2 n x

/-! ## Few renewals is rare (`SESSION 508`) -/

/-- The number of renewals (`b = 3` steps) among the first `τ` steps. -/
def N3 (τ : ℕ) (ω : ℕ → ℕ) : ℕ := ((range τ).filter fun t => ω t = 3).card

theorem N3_succ (τ : ℕ) (ω : ℕ → ℕ) : N3 (τ + 1) ω = N3 τ ω + if ω τ = 3 then 1 else 0 := by
  unfold N3
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem P_eq_three (τ : ℕ) : P {ω | ω τ = 3} = ENNReal.ofReal (1 / 4) := by
  have hA : MeasurableSet {ω : ℕ → ℕ | ω τ = 3} := measurable_pi_apply τ (measurableSet_singleton 3)
  have hc : P {ω : ℕ → ℕ | ω τ = 3}ᶜ = ENNReal.ofReal (3 / 4) := by
    have e : {ω : ℕ → ℕ | ω τ = 3}ᶜ = {ω | ∀ t < 1, ω (τ + t) ≠ 3} := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      constructor
      · intro h t ht; rw [show t = 0 by omega, add_zero]; refine h
      · intro h; simpa using h 0 one_pos
    rw [e, P_no_three, pow_one]
  rw [prob_compl_eq_one_sub hA] at hc
  have hle : P {ω : ℕ → ℕ | ω τ = 3} ≤ 1 := prob_le_one
  have h1 : P {ω : ℕ → ℕ | ω τ = 3} ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have : P {ω : ℕ → ℕ | ω τ = 3} = 1 - ENNReal.ofReal (3 / 4) := by
    rw [← hc, ENNReal.sub_sub_cancel ENNReal.one_ne_top hle]
  rw [this, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num

/-- **Renewal-count mgf**: `E (1/2)^{N₃(τ)} = (7/8)^τ`. -/
theorem lintegral_half_pow_N3 (τ : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((1 / 2 : ℝ) ^ N3 τ ω) ∂P = ENNReal.ofReal ((7 / 8 : ℝ) ^ τ) := by
  induction τ with
  | zero => simp [N3]
  | succ τ ih =>
    set g : (ℕ → ℕ) → ENNReal := fun ω => ENNReal.ofReal (if ω τ = 3 then 1 / 2 else 1)
    have hsplit : (fun ω => ENNReal.ofReal ((1 / 2 : ℝ) ^ N3 (τ + 1) ω)) =
        (fun ω => ENNReal.ofReal ((1 / 2 : ℝ) ^ N3 τ ω)) * g := by
      funext ω
      simp only [Pi.mul_apply, g]
      rw [N3_succ, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; split_ifs <;> simp [pow_succ]
    set F : (Fin τ → ℕ) → ENNReal := fun v =>
      ENNReal.ofReal ((1 / 2 : ℝ) ^ N3 τ (fun k => if h : k < τ then v ⟨k, h⟩ else 0))
    set G : (Fin 1 → ℕ) → ENNReal := fun v => ENNReal.ofReal (if v 0 = 3 then 1 / 2 else 1)
    have hF : (fun ω => ENNReal.ofReal ((1 / 2 : ℝ) ^ N3 τ ω)) = F ∘ R τ := by
      funext ω
      simp only [F, Function.comp, R, N3]
      congr 3
      refine Finset.filter_congr fun t ht => ?_
      rw [dif_pos (Finset.mem_range.mp ht)]
    have hG : g = G ∘ Rb τ 1 := by
      funext ω; simp only [g, G, Function.comp, Rb, Fin.val_zero, add_zero]
    have hind : IndepFun (fun ω => ENNReal.ofReal ((1 / 2 : ℝ) ^ N3 τ ω)) g P := by
      rw [hF, hG]; refine (indepFun_R_Rb τ 1).comp (measurable_of_countable _) (measurable_of_countable _)
    have hmF : Measurable (fun ω => ENNReal.ofReal ((1 / 2 : ℝ) ^ N3 τ ω)) := by
      rw [hF]; refine (measurable_of_countable F).comp (measurable_R τ)
    have hmG : Measurable g := by rw [hG]; refine (measurable_of_countable G).comp (measurable_Rb τ 1)
    rw [hsplit, lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hmF hmG hind, ih]
    have hA : MeasurableSet {ω : ℕ → ℕ | ω τ = 3} := measurable_pi_apply τ (measurableSet_singleton 3)
    have hg : ∫⁻ ω, g ω ∂P = ENNReal.ofReal (7 / 8) := by
      have e : g = fun ω => {ω : ℕ → ℕ | ω τ = 3}.indicator (fun _ => ENNReal.ofReal (1 / 2)) ω +
          {ω : ℕ → ℕ | ω τ = 3}ᶜ.indicator (fun _ => (1 : ENNReal)) ω := by
        funext ω
        simp only [g, Set.indicator, Set.mem_ofPred_eq, Set.mem_compl_iff]
        split_ifs <;> simp
      rw [e, lintegral_add_left ((measurable_const.indicator hA)), lintegral_indicator_const hA,
        lintegral_indicator_const hA.compl, prob_compl_eq_one_sub hA, P_eq_three, one_mul]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [hg, ← ENNReal.ofReal_mul (by positivity), pow_succ]

/-- **Few renewals is rare**: `P(N₃(τ) < p) ≤ (7/8)^τ · 2^p`. -/
theorem P_N3_lt (τ p : ℕ) : P {ω | N3 τ ω < p} ≤ ENNReal.ofReal ((7 / 8 : ℝ) ^ τ * 2 ^ p) := by
  have hm : Measurable (fun ω => ENNReal.ofReal ((1 / 2 : ℝ) ^ N3 τ ω)) := by
    have : (fun ω => ENNReal.ofReal ((1 / 2 : ℝ) ^ N3 τ ω)) =
        (fun v : Fin τ → ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ N3 τ (fun k => if h : k < τ then v ⟨k, h⟩ else 0))) ∘ R τ := by
      funext ω
      simp only [Function.comp, R, N3]
      congr 3
      refine Finset.filter_congr fun t ht => ?_
      rw [dif_pos (Finset.mem_range.mp ht)]
    rw [this]; refine (measurable_of_countable _).comp (measurable_R τ)
  have hM := mul_meas_ge_le_lintegral₀ (μ := P) hm.aemeasurable (ENNReal.ofReal ((1 / 2 : ℝ) ^ p))
  rw [lintegral_half_pow_N3] at hM
  have hsub : {ω | N3 τ ω < p} ⊆ {ω | ENNReal.ofReal ((1 / 2 : ℝ) ^ p) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ N3 τ ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) hω.le)
  have hpos : ENNReal.ofReal ((1 / 2 : ℝ) ^ p) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hfin : ENNReal.ofReal ((1 / 2 : ℝ) ^ p) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine (measure_mono hsub).trans ?_
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hfin)] at hM
  refine hM.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  rw [div_eq_mul_inv, ← inv_pow, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]

/-! ## Lemma 7.10's window split (`SESSION 510`) -/

/-- **Deterministic core of the window split**: after first passage over `s` at `(j', l')` with `J₀ < j' < J₁`, overshoot `l' ≤ s + b`, and
increment `< c` over the next `τ` steps, a visit at time `i ∈ [j', j'+τ]` to a member of size `≥ s'` of a `SameCorner` family puts `j + j'`
within `a` before, and `τ` after, the corner time of a `BigNear` member. -/
theorem window_core {ε : ℝ} {𝒯 : Set (ℤ × ℤ × ℝ)} (h𝒯 : SameCorner ε 𝒯) {Δ : ℤ × ℤ × ℝ} (hΔ : Δ ∈ 𝒯) {j l : ℤ}
    (h0 : InTri Δ.1 Δ.2.1 Δ.2.2 ε (j, l)) {s : ℕ} (hs : (s : ℤ) = Δ.2.1 - l) {s' : ℤ} {a b c τ J0 J1 : ℕ}
    (hbc : b + c ≤ a) (haJ : a ≤ J0) (hJ : 10 * (J1 + τ) ≤ 3 * s) {j' l' : ℕ} {ω : ℕ → ℕ} (hω : ω ∈ FP s j' l')
    (hj0 : J0 < j') (hj1 : j' < J1) (hl' : l' ≤ s + b) (hinc : ¬ (B j' ω + c ≤ B (j' + τ) ω)) {i : ℕ} (hi1 : j' ≤ i)
    (hi2 : i ≤ j' + τ) {Δ' : ℤ × ℤ × ℝ} (hΔ' : Δ' ∈ 𝒯) (hbig : (2 : ℝ) ^ s' * Δ'.2.2 ≤ ε)
    (hin : InTri Δ'.1 Δ'.2.1 Δ'.2.2 ε (j + i, l + B i ω)) :
    BigNear ε Δ.2.1 a s' Δ' ∧ j + j' < Δ'.1 + a ∧ Δ'.1 ≤ j + j' + τ := by
  obtain ⟨-, -, hBl, hsl, -⟩ := hω
  have hBi := B_mono ω hi1
  have hBi2 := B_mono ω hi2
  have h9 : (9 : ℝ) ^ (j + i - j) ≤ (2 : ℝ) ^ (Δ.2.1 - l) := by
    rw [show j + i - j = ((i : ℕ) : ℤ) by ring, ← hs, zpow_natCast, zpow_natCast]
    have hi3 : i ≤ 3 * s / 10 := by rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
    refine (pow_le_pow_right₀ (by norm_num) hi3).trans (nine_pow_le_two_pow s)
  obtain ⟨hA, hB, hC⟩ := land_near_corner h𝒯 hΔ hΔ' (a := a) h0 hin (by omega) (by omega)
    (by have := h0.1; simp only at this; omega) h9 hbig
  refine ⟨hC, by omega, by omega⟩

open Classical in
/-- **Window split for Lemma 7.10.** For a `SameCorner` family, the probability that the walk from `(j, l) ∈ Δ` visits a member of size
`≥ s'` at some time within `τ` after first passage over `s = ls − l` is at most: an early term (`j_FP ≤ J₀`), a late term (`j_FP ≥ J₁`), an
overshoot term (`l_FP > s + b`), an increment term (`B` grows by `≥ c` in `τ` steps after first passage), and a near term (`j + j_FP` is within
`a` before, and `τ` after, the corner time of a `BigNear` member). -/
theorem window_split {ε : ℝ} {𝒯 : Set (ℤ × ℤ × ℝ)} (h𝒯 : SameCorner ε 𝒯) {Δ : ℤ × ℤ × ℝ} (hΔ : Δ ∈ 𝒯) {j l : ℤ}
    (h0 : InTri Δ.1 Δ.2.1 Δ.2.2 ε (j, l)) {s : ℕ} (hs : (s : ℤ) = Δ.2.1 - l) (s' : ℤ) {a b c τ J0 J1 : ℕ}
    (hbc : b + c ≤ a) (haJ : a ≤ J0) (hJ : 10 * (J1 + τ) ≤ 3 * s) :
    ∑' j', ∑' l', P (FP s j' l' ∩ {ω | ∃ i, j' ≤ i ∧ i ≤ j' + τ ∧ ∃ Δ' ∈ 𝒯, (2 : ℝ) ^ s' * Δ'.2.2 ≤ ε ∧
        InTri Δ'.1 Δ'.2.1 Δ'.2.2 ε (j + i, l + B i ω)}) ≤
      ∑' j', ∑' l', (if j' ≤ J0 then P (FP s j' l') else 0) +
      ∑' j', ∑' l', (if J1 ≤ j' then P (FP s j' l') else 0) +
      ∑' j', ∑' l', (if s + b < l' then P (FP s j' l') else 0) +
      ∑' j', ∑' l', P (FP s j' l' ∩ {ω | B j' ω + c ≤ B (j' + τ) ω}) +
      ∑' j', ∑' l', (if J0 < j' ∧ j' < J1 ∧ ∃ Δ' ∈ 𝒯, BigNear ε Δ.2.1 a s' Δ' ∧ j + j' < Δ'.1 + a ∧ Δ'.1 ≤ j + j' + τ
        then P (FP s j' l') else 0) := by
  simp only [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j' => ENNReal.tsum_le_tsum fun l' => ?_
  set G := FP s j' l' ∩ {ω | ∃ i, j' ≤ i ∧ i ≤ j' + τ ∧ ∃ Δ' ∈ 𝒯, (2 : ℝ) ^ s' * Δ'.2.2 ≤ ε ∧
        InTri Δ'.1 Δ'.2.1 Δ'.2.2 ε (j + i, l + B i ω)}
  have hGF : P G ≤ P (FP s j' l') := measure_mono Set.inter_subset_left
  by_cases e1 : j' ≤ J0
  · rw [if_pos e1]; refine hGF.trans (le_trans le_self_add (le_trans le_self_add (le_trans le_self_add le_self_add)))
  by_cases e2 : J1 ≤ j'
  · rw [if_pos e2]; refine hGF.trans (le_trans le_add_self (le_trans le_self_add (le_trans le_self_add le_self_add)))
  by_cases e3 : s + b < l'
  · rw [if_pos e3]; refine hGF.trans (le_trans le_add_self (le_trans le_self_add le_self_add))
  by_cases e5 : J0 < j' ∧ j' < J1 ∧ ∃ Δ' ∈ 𝒯, BigNear ε Δ.2.1 a s' Δ' ∧ j + j' < Δ'.1 + a ∧ Δ'.1 ≤ j + j' + τ
  · rw [if_pos e5]; refine hGF.trans le_add_self
  rw [if_neg e1, if_neg e2, if_neg e3, if_neg e5]
  simp only [zero_add, add_zero]
  refine measure_mono fun ω hω => ⟨hω.1, ?_⟩
  by_contra hinc
  obtain ⟨hF, i, hi1, hi2, Δ', hΔ', hbig, hin⟩ := hω
  refine e5 ⟨by omega, by omega, Δ', hΔ', window_core h𝒯 hΔ h0 hs hbc haJ hJ hF (by omega) (by omega) (by omega) hinc hi1 hi2
    hΔ' hbig hin⟩

/-! ## Lemma 7.10's near term (`SESSION 511`) -/

open Classical in
/-- **The near term of Lemma 7.10**: for a `SameCorner` family, with `a ≤ h ≤ s'`, `0 ≤ x`, `9^x ≤ 2^{h−a}`, `a ≤ J₀` and `D = a + τ`,
the passage times `j' ∈ (J₀, J₁)` near the corner time of a `BigNear` member carry probability at most
`((J₁ + 2D − J₀)/(x+1) + 1)(2D+1) · C'/√(J₀+2)`. -/
theorem near_term_le {ε : ℝ} {𝒯 : Set (ℤ × ℤ × ℝ)} (h𝒯 : SameCorner ε 𝒯) (ls j s' : ℤ) {a τ J0 J1 : ℕ} {h x : ℤ}
    (hah : (a : ℤ) ≤ h) (hhs : h ≤ s') (hx0 : 0 ≤ x) (hx : (9 : ℝ) ^ x ≤ (2 : ℝ) ^ (h - a)) (haJ : a ≤ J0) (s : ℕ) :
    ∑' j', ∑' l', (if J0 < j' ∧ j' < J1 ∧ ∃ Δ' ∈ 𝒯, BigNear ε ls a s' Δ' ∧ j + j' < Δ'.1 + a ∧ Δ'.1 ≤ j + j' + τ
        then P (FP s j' l') else 0) ≤
      ((((J1 + 2 * (a + τ) - J0) / (x.toNat + 1) + 1) * (2 * (a + τ) + 1) : ℕ) : ENNReal) *
        ENNReal.ofReal (185220 * Real.sqrt 2 * Chold / Real.sqrt (J0 + 2)) := by
  set D := a + τ
  set S : Finset ℕ := (range (J1 + τ + 1)).filter fun σ => ∃ Δ' ∈ 𝒯, BigNear ε ls a s' Δ' ∧ Δ'.1 = j + σ
  have hsep : ∀ σ₁ ∈ S, ∀ σ₂ ∈ S, σ₁ < σ₂ → σ₁ + (x.toNat + 1) ≤ σ₂ := by
    intro σ₁ h₁ σ₂ h₂ hlt
    simp only [S, Finset.mem_filter] at h₁ h₂
    obtain ⟨-, Δ₁, hΔ₁, hb₁, he₁⟩ := h₁
    obtain ⟨-, Δ₂, hΔ₂, hb₂, he₂⟩ := h₂
    have := corner_times_sep h𝒯 hΔ₁ hΔ₂ hb₁ hb₂ hah hhs hx (by rw [he₁, he₂]; omega)
    rw [he₁, he₂] at this
    have hx' : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
    omega
  set T := (Ioo J0 J1).filter fun j' => ∃ σ ∈ S, j' ≤ σ + D ∧ σ ≤ j' + D
  set g : ℕ → ENNReal := fun j' => ∑' l', P (FP s j' l')
  have hpt : ∀ j', ∑' l', (if J0 < j' ∧ j' < J1 ∧ ∃ Δ' ∈ 𝒯, BigNear ε ls a s' Δ' ∧ j + j' < Δ'.1 + a ∧ Δ'.1 ≤ j + j' + τ
      then P (FP s j' l') else 0) ≤ if j' ∈ T then g j' else 0 := by
    intro j'
    by_cases hc : J0 < j' ∧ j' < J1 ∧ ∃ Δ' ∈ 𝒯, BigNear ε ls a s' Δ' ∧ j + j' < Δ'.1 + a ∧ Δ'.1 ≤ j + j' + τ
    · obtain ⟨h1, h2, Δ', hΔ', hb, hn1, hn2⟩ := hc
      have hT : j' ∈ T := by
        simp only [T, Finset.mem_filter, Finset.mem_Ioo]
        refine ⟨⟨h1, h2⟩, (Δ'.1 - j).toNat, ?_, ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, Δ', hΔ', hb, by omega⟩
        · omega
        · omega
      rw [if_pos hT]
      refine le_of_eq (tsum_congr fun l' => if_pos ⟨h1, h2, Δ', hΔ', hb, hn1, hn2⟩)
    · simp only [if_neg hc, tsum_zero]; refine zero_le
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  rw [tsum_eq_sum (s := T) (fun j' hj' => if_neg hj'), Finset.sum_congr rfl fun j' hj' => if_pos hj']
  have hC : 0 ≤ Chold := tsum_nonneg fun p => mul_nonneg (hold_nonneg _ _) (by positivity)
  calc ∑ j' ∈ T, g j' ≤ T.card • ENNReal.ofReal (185220 * Real.sqrt 2 * Chold / Real.sqrt (J0 + 2)) := by
        refine Finset.sum_le_card_nsmul _ _ _ fun j' hj' => ?_
        simp only [T, Finset.mem_filter, Finset.mem_Ioo] at hj'
        refine (tsum_FP_time_le s j').trans (ENNReal.ofReal_le_ofReal ?_)
        have hj'' : (J0 : ℝ) + 2 ≤ j' + 1 := by exact_mod_cast (by omega : J0 + 2 ≤ j' + 1)
        gcongr
    _ ≤ _ := by
        rw [nsmul_eq_mul]
        gcongr
        refine card_near_sep S (by omega) hsep J0 J1 D

/-! ## Tao's Lemma 7.10, window form (`SESSION 512`) -/

/-- **Tao's Lemma 7.10, window form, explicit.** Let `𝒯` be a `SameCorner` family and `(j,l) ∈ Δ ∈ 𝒯` with `s = ls − l`. Assume
`b + c ≤ a ≤ J₀`, `10(J₁ + τ) ≤ 3s`, `4J₀ ≤ s + 1`, `i₀ ≤ J₁`, `a ≤ h ≤ s'`, `0 ≤ x`, `9^x ≤ 2^{h−a}`, `0 < u, u' ≤ 1/2`, `1 ≤ y < 2`.
Then the probability that the walk visits a member of size `≥ s'` within `τ` steps after first passage over `s` is at most
`e^{−u(s+1−4J₀)+2(s+1)u²} + e^{−u'(4i₀−s)+2su'²} + i₀(3/4)^{J₁−i₀} + 441 C (20/21)^{b+1} + (y²/(2−y)²)^τ/y^c`
` + ((J₁+2D−J₀)/(x+1)+1)(2D+1)·C'/√(J₀+2)`, with `D = a + τ`. -/
theorem lemma710_window {ε : ℝ} {𝒯 : Set (ℤ × ℤ × ℝ)} (h𝒯 : SameCorner ε 𝒯) {Δ : ℤ × ℤ × ℝ} (hΔ : Δ ∈ 𝒯) {j l : ℤ}
    (h0 : InTri Δ.1 Δ.2.1 Δ.2.2 ε (j, l)) {s : ℕ} (hs : (s : ℤ) = Δ.2.1 - l) (s' : ℤ) {a b c τ J0 J1 i0 : ℕ}
    (hbc : b + c ≤ a) (haJ : a ≤ J0) (hJ : 10 * (J1 + τ) ≤ 3 * s) (hJ0 : 4 * J0 ≤ s + 1) (hi0 : i0 ≤ J1)
    {h x : ℤ} (hah : (a : ℤ) ≤ h) (hhs : h ≤ s') (hx0 : 0 ≤ x) (hx : (9 : ℝ) ^ x ≤ (2 : ℝ) ^ (h - a))
    {u u' y : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (hu0' : 0 < u') (hu' : u' ≤ 1 / 2) (hy1 : 1 ≤ y) (hy2 : y < 2) :
    ∑' j', ∑' l', P (FP s j' l' ∩ {ω | ∃ i, j' ≤ i ∧ i ≤ j' + τ ∧ ∃ Δ' ∈ 𝒯, (2 : ℝ) ^ s' * Δ'.2.2 ≤ ε ∧
        InTri Δ'.1 Δ'.2.1 Δ'.2.2 ε (j + i, l + B i ω)}) ≤
      ENNReal.ofReal (Real.exp (-(u * ((s : ℝ) + 1 - 4 * J0)) + 2 * ((s : ℝ) + 1) * u ^ 2)) +
      ENNReal.ofReal (Real.exp (-(u' * (4 * i0 - s)) + 2 * s * u' ^ 2) + i0 * (3 / 4) ^ (J1 - i0)) +
      ENNReal.ofReal (441 * Chold * (20 / 21) ^ (b + 1)) +
      ENNReal.ofReal ((y ^ 2 / (2 - y) ^ 2) ^ τ / y ^ c) +
      ((((J1 + 2 * (a + τ) - J0) / (x.toNat + 1) + 1) * (2 * (a + τ) + 1) : ℕ) : ENNReal) *
        ENNReal.ofReal (185220 * Real.sqrt 2 * Chold / Real.sqrt (J0 + 2)) := by
  classical
  refine (window_split h𝒯 hΔ h0 hs s' hbc haJ hJ).trans ?_
  gcongr ?_ + ?_ + ?_ + ?_ + ?_
  · -- early
    have e : ∑' j', ∑' l', (if j' ≤ J0 then P (FP s j' l') else 0) = ∑ j' ∈ range (J0 + 1), ∑' l', P (FP s j' l') := by
      rw [tsum_eq_sum (s := range (J0 + 1)) fun j' hj' => by
        rw [Finset.mem_range] at hj'; simp only [if_neg (show ¬ j' ≤ J0 by omega), tsum_zero]]
      refine Finset.sum_congr rfl fun j' hj' => tsum_congr fun l' => if_pos (by rw [Finset.mem_range] at hj'; omega)
    rw [e]; refine fp_conc_early s J0 hJ0 hu0 hu
  · refine fp_conc_late s J1 i0 hi0 hu0' hu'
  · -- overshoot
    rw [ENNReal.tsum_comm]
    refine le_trans (le_of_eq (tsum_congr fun l' => ?_)) (tsum_FP_overshoot_le s b)
    split_ifs <;> simp
  · -- increment
    calc ∑' j', ∑' l', P (FP s j' l' ∩ {ω | B j' ω + c ≤ B (j' + τ) ω})
        ≤ ∑' j', ∑' l', P (FP s j' l') * ENNReal.ofReal ((y ^ 2 / (2 - y) ^ 2) ^ τ / y ^ c) :=
          ENNReal.tsum_le_tsum fun j' => ENNReal.tsum_le_tsum fun l' => P_FP_inc_ge s j' l' τ c hy1 hy2
      _ = ENNReal.ofReal ((y ^ 2 / (2 - y) ^ 2) ^ τ / y ^ c) := by
          simp only [ENNReal.tsum_mul_right]
          rw [← ENNReal.tsum_prod (f := fun j' l' => P (FP s j' l')), tsum_FP_eq_one, one_mul]
  · refine near_term_le h𝒯 Δ.2.1 j s' hah hhs hx0 hx haJ s

/-! ## Tao's Lemma 7.10, asymptotic window form (`SESSION 513`) -/

/-- The near term's real arithmetic: with `N ≤ (2T+1)(r+1) + 2D + 1` and `r² ≤ 8(J₀+2)`,
`(N/(x'+1) + 1)(2D+1) · C₁/√(J₀+2) ≤ 6(2T+1)(2D+1)C₁/(x'+1) + 3(2D+2)(2D+1)C₁/r`. -/
theorem near_asymp_bound {r T D x' N J0 : ℕ} (hr : 1 ≤ r) (hN : N ≤ (2 * T + 1) * (r + 1) + 2 * D + 1)
    (hJ0 : r * r ≤ 8 * (J0 + 2)) {C1 : ℝ} (hC1 : 0 ≤ C1) :
    (((N / (x' + 1) + 1) * (2 * D + 1) : ℕ) : ℝ) * (C1 / Real.sqrt (J0 + 2)) ≤
      6 * (2 * T + 1) * (2 * D + 1) * C1 / (x' + 1) + 3 * (2 * D + 2) * (2 * D + 1) * C1 / r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hx0 : (0 : ℝ) < x' + 1 := by positivity
  have hsq : (r : ℝ) / 3 ≤ Real.sqrt (J0 + 2) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : ((r * r : ℕ) : ℝ) ≤ ((8 * (J0 + 2) : ℕ) : ℝ) := by exact_mod_cast hJ0
    push_cast at this; nlinarith
  have hC : C1 / Real.sqrt (J0 + 2) ≤ 3 * C1 / r := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) hr0]
    nlinarith
  have hdiv : ((N / (x' + 1) : ℕ) : ℝ) ≤ ((2 * T + 1) * (r + 1) + 2 * D + 1) / (x' + 1) := by
    refine (Nat.cast_div_le).trans ?_
    push_cast
    gcongr
    exact_mod_cast hN
  have hK : (((N / (x' + 1) + 1) * (2 * D + 1) : ℕ) : ℝ) ≤
      (((2 * T + 1) * (r + 1) + 2 * D + 1) / (x' + 1) + 1) * (2 * D + 1) := by
    push_cast; gcongr
  have h1 : ((2 * D + 1 : ℝ)) / (x' + 1) ≤ 2 * D + 1 := div_le_self (by positivity) (by
    have : (0 : ℝ) ≤ x' := Nat.cast_nonneg _; linarith)
  calc (((N / (x' + 1) + 1) * (2 * D + 1) : ℕ) : ℝ) * (C1 / Real.sqrt (J0 + 2))
      ≤ ((((2 * T + 1) * (r + 1) + 2 * D + 1) / (x' + 1) + 1) * (2 * D + 1)) * (3 * C1 / r) := by
        gcongr
    _ = 3 * (2 * T + 1) * (2 * D + 1) * C1 / (x' + 1) * ((r + 1) / r) +
          3 * ((2 * D + 1) / (x' + 1) + 1) * (2 * D + 1) * C1 / r := by
        field_simp; ring
    _ ≤ 3 * (2 * T + 1) * (2 * D + 1) * C1 / (x' + 1) * 2 + 3 * (2 * D + 2) * (2 * D + 1) * C1 / r := by
        have e1 : ((r : ℝ) + 1) / r ≤ 2 := by
          rw [div_le_iff₀ hr0]; have : (1 : ℝ) ≤ r := by exact_mod_cast hr
          linarith
        have e2 : ((2 * D + 1 : ℝ)) / (x' + 1) + 1 ≤ 2 * D + 2 := by linarith
        have hA : 0 ≤ 3 * (2 * T + 1) * (2 * D + 1) * C1 / (x' + 1) := by positivity
        refine add_le_add (mul_le_mul_of_nonneg_left e1 hA) ?_
        gcongr
    _ = _ := by ring

/-- The integer constraints behind `lemma710_large` (all linear once `rr = r²` and `M = T(r+1)` are atoms). -/
theorem params710 {T a τ r rr s M J0 i0 : ℕ} (hr80 : 80 * (T + a + τ + 1) ≤ r) (hrr : rr ≤ s)
    (hM : 80 * M ≤ rr + r) (hrr80 : 80 * r ≤ rr) (hJ0 : J0 = (s + 1 - 4 * M) / 4) (hi0 : i0 = (s + 4 * M + 3) / 4) :
    4 * J0 + 4 * M ≤ s + 1 ∧ s + 4 * M ≤ 4 * i0 ∧ a ≤ J0 ∧ 10 * (i0 + r + τ) ≤ 3 * s ∧ 4 * J0 ≤ s + 1 ∧
      rr ≤ 8 * (J0 + 2) ∧ i0 + r + 2 * (a + τ) - J0 ≤ 2 * M + r + 1 + 2 * (a + τ) + 1 ∧ i0 ≤ s ∧ 1 ≤ r ∧
      2 * T ≤ r + 1 ∧ i0 + r - i0 = r := by
  subst hJ0 hi0
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

open Filter Topology in
/-- **Tao's Lemma 7.10, asymptotic window form.** Fix `T ≥ 1`, `b + c ≤ a`, `τ`, and `a ≤ h`, `0 ≤ x`, `9^x ≤ 2^{h−a}`, `1 ≤ y < 2`,
`δ > 0`. For all large `s`, any `SameCorner` family, `(j,l) ∈ Δ` with `s = ls − l`, and `s' ≥ h`: the probability of a visit to a member of
size `≥ s'` within `τ` steps after first passage over `s` is at most
`2e^{−2T²} + δ + 441 C (20/21)^{b+1} + (y²/(2−y)²)^τ/y^c + 6(2T+1)(2D+1)C'/(x+1)`, with `D = a + τ`. -/
theorem lemma710_large (T : ℕ) (hT : 1 ≤ T) {a b c τ : ℕ} (hbc : b + c ≤ a) {h x : ℤ} (hah : (a : ℤ) ≤ h) (hx0 : 0 ≤ x)
    (hx : (9 : ℝ) ^ x ≤ (2 : ℝ) ^ (h - a)) {y : ℝ} (hy1 : 1 ≤ y) (hy2 : y < 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s0 : ℕ, ∀ s, s0 ≤ s → ∀ {ε : ℝ} {𝒯 : Set (ℤ × ℤ × ℝ)}, SameCorner ε 𝒯 → ∀ {Δ : ℤ × ℤ × ℝ}, Δ ∈ 𝒯 → ∀ {j l : ℤ},
      InTri Δ.1 Δ.2.1 Δ.2.2 ε (j, l) → (s : ℤ) = Δ.2.1 - l → ∀ s' : ℤ, h ≤ s' →
      ∑' j', ∑' l', P (FP s j' l' ∩ {ω | ∃ i, j' ≤ i ∧ i ≤ j' + τ ∧ ∃ Δ' ∈ 𝒯, (2 : ℝ) ^ s' * Δ'.2.2 ≤ ε ∧
        InTri Δ'.1 Δ'.2.1 Δ'.2.2 ε (j + i, l + B i ω)}) ≤
      ENNReal.ofReal (2 * Real.exp (-(2 * (T : ℝ) ^ 2)) + δ + 441 * Chold * (20 / 21) ^ (b + 1) +
        (y ^ 2 / (2 - y) ^ 2) ^ τ / y ^ c +
        6 * (2 * T + 1) * (2 * (a + τ) + 1) * (185220 * Real.sqrt 2 * Chold) / (x.toNat + 1)) := by
  set C1 : ℝ := 185220 * Real.sqrt 2 * Chold
  have hC : 0 ≤ Chold := tsum_nonneg fun p => mul_nonneg (hold_nonneg _ _) (by positivity)
  have hC1 : 0 ≤ C1 := by positivity
  -- `(r+1)² (3/4)^r ≤ δ/2` eventually
  obtain ⟨R1, hR1⟩ : ∃ R1 : ℕ, ∀ r, R1 ≤ r → ((r : ℝ) + 1) ^ 2 * (3 / 4) ^ r ≤ δ / 2 := by
    have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := (3 / 4 : ℝ)) (by norm_num [abs_of_pos])
    obtain ⟨R, hR⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 8 by positivity)))
    refine ⟨max R 1, fun r hr => ?_⟩
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast le_of_max_le_right hr
    have := hR r (le_of_max_le_left hr)
    calc ((r : ℝ) + 1) ^ 2 * (3 / 4) ^ r ≤ (4 * (r : ℝ) ^ 2) * (3 / 4) ^ r := by
          have : ((r : ℝ) + 1) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
          refine mul_le_mul_of_nonneg_right this (by positivity)
      _ = 4 * ((r : ℝ) ^ 2 * (3 / 4) ^ r) := by ring
      _ ≤ δ / 2 := by linarith
  -- `3(2D+2)(2D+1)C₁/r ≤ δ/2` eventually
  set K2 : ℝ := 3 * (2 * ((a + τ : ℕ) : ℝ) + 2) * (2 * ((a + τ : ℕ) : ℝ) + 1) * C1
  have hK2 : 0 ≤ K2 := by positivity
  set R2 : ℕ := ⌈2 * K2 / δ⌉₊ + 1
  set R : ℕ := max (max R1 R2) (80 * (T + a + τ + 1))
  refine ⟨R * R, fun s hs ε 𝒯 h𝒯 Δ hΔ j l h0 hsl s' hhs => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Nat.sqrt s := ⟨_, rfl⟩
  have hRr : R ≤ r := hr ▸ Nat.le_sqrt.mpr hs
  have hrr : r * r ≤ s := hr ▸ Nat.sqrt_le s
  have hrs : s < (r + 1) * (r + 1) := hr ▸ Nat.lt_succ_sqrt s
  have hr80 : 80 * (T + a + τ + 1) ≤ r := le_trans (le_max_right _ _) hRr
  have hR1r : R1 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRr
  have hR2r : R2 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRr
  obtain ⟨M, hMd⟩ : ∃ M, M = T * (r + 1) := ⟨_, rfl⟩
  have hM : 80 * M ≤ r * r + r := by
    have : 80 * T ≤ r := by omega
    calc 80 * M = (80 * T) * (r + 1) := by rw [hMd]; ring
      _ ≤ r * (r + 1) := Nat.mul_le_mul_right _ this
      _ = r * r + r := by ring
  have hrr80 : 80 * r ≤ r * r := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨J0, hJ0⟩ : ∃ J0, J0 = (s + 1 - 4 * M) / 4 := ⟨_, rfl⟩
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 = (s + 4 * M + 3) / 4 := ⟨_, rfl⟩
  obtain ⟨hJ0a, hi0a, c1, c2, c3, c6, c7', c8, hr1, h2T, hJi⟩ :=
    params710 (rr := r * r) hr80 hrr hM hrr80 hJ0 hi0
  have c4 : i0 ≤ i0 + r := Nat.le_add_right _ _
  have c7 : i0 + r + 2 * (a + τ) - J0 ≤ (2 * T + 1) * (r + 1) + 2 * (a + τ) + 1 := by
    have e : (2 * T + 1) * (r + 1) = 2 * M + r + 1 := by rw [hMd]; ring
    rw [e]; omega
  -- real parameters
  have hr0 : (0 : ℝ) < r + 1 := by positivity
  set u : ℝ := T / (r + 1)
  have hu0 : 0 < u := by positivity
  have hu : u ≤ 1 / 2 := by
    rw [div_le_iff₀ hr0]
    have : (2 * T : ℝ) ≤ r + 1 := by exact_mod_cast h2T
    linarith
  have hsr : (s : ℝ) + 1 ≤ (r + 1) ^ 2 := by
    have : ((s + 1 : ℕ) : ℝ) ≤ (((r + 1) * (r + 1) : ℕ) : ℝ) := by exact_mod_cast hrs
    push_cast at this; rw [sq]; linarith
  have hu2 : ((s : ℝ) + 1) * u ^ 2 ≤ (T : ℝ) ^ 2 := by
    simp only [u]; rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity), mul_comm ((T : ℝ) ^ 2)]
    refine mul_le_mul_of_nonneg_right hsr (sq_nonneg _)
  have hMr : 4 * (M : ℝ) * u = 4 * (T : ℝ) ^ 2 := by
    simp only [u]; rw [hMd]; push_cast; field_simp
  have hW := lemma710_window (J1 := i0 + r) h𝒯 hΔ h0 hsl s' hbc c1 (by omega) c3 c4 hah hhs hx0 hx hu0.le hu hu0 hu hy1 hy2
  refine hW.trans ?_
  have hE1 : Real.exp (-(u * ((s : ℝ) + 1 - 4 * J0)) + 2 * ((s : ℝ) + 1) * u ^ 2) ≤ Real.exp (-(2 * (T : ℝ) ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have hA : ((4 * M : ℕ) : ℝ) ≤ (s : ℝ) + 1 - 4 * J0 := by
      have : ((4 * J0 + 4 * M : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast hJ0a
      push_cast at this ⊢; linarith
    have h1 := mul_le_mul_of_nonneg_left hA hu0.le
    push_cast at h1
    linarith
  have hE2 : Real.exp (-(u * (4 * i0 - s)) + 2 * s * u ^ 2) ≤ Real.exp (-(2 * (T : ℝ) ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have hA : ((4 * M : ℕ) : ℝ) ≤ 4 * (i0 : ℝ) - s := by
      have : ((s + 4 * M : ℕ) : ℝ) ≤ ((4 * i0 : ℕ) : ℝ) := by exact_mod_cast hi0a
      push_cast at this ⊢; linarith
    have hsu : (s : ℝ) * u ^ 2 ≤ ((s : ℝ) + 1) * u ^ 2 := by
      refine mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
    have h1 := mul_le_mul_of_nonneg_left hA hu0.le
    push_cast at h1
    linarith
  have hL : (i0 : ℝ) * (3 / 4) ^ (i0 + r - i0) ≤ δ / 2 := by
    rw [hJi]
    refine le_trans ?_ (hR1 r hR1r)
    have : (i0 : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
      have : ((i0 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast c8
      linarith
    gcongr
  have hN := near_asymp_bound (x' := x.toNat) (D := a + τ) hr1 c7 c6 hC1
  have hNr : K2 / r ≤ δ / 2 := by
    have hR2' : 2 * K2 / δ < r := by
      have := Nat.le_ceil (2 * K2 / δ)
      have : ((R2 : ℕ) : ℝ) ≤ r := by exact_mod_cast hR2r
      simp only [R2] at this; push_cast at this; linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < r)]
    rw [div_lt_iff₀ hδ] at hR2'
    linarith
  have hnear : ((((i0 + r + 2 * (a + τ) - J0) / (x.toNat + 1) + 1) * (2 * (a + τ) + 1) : ℕ) : ENNReal) *
      ENNReal.ofReal (C1 / Real.sqrt (J0 + 2)) ≤
      ENNReal.ofReal (6 * (2 * T + 1) * (2 * (a + τ) + 1) * C1 / (x.toNat + 1) + δ / 2) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (hN.trans ?_)
    push_cast at hNr ⊢
    simp only [K2] at hNr; push_cast at hNr
    linarith
  have hO : (0 : ℝ) ≤ 441 * Chold * (20 / 21) ^ (b + 1) := by positivity
  have hI : (0 : ℝ) ≤ (y ^ 2 / (2 - y) ^ 2) ^ τ / y ^ c := by
    have : (0 : ℝ) < 2 - y := by linarith
    positivity
  have he : (0 : ℝ) ≤ Real.exp (-(2 * (T : ℝ) ^ 2)) := (Real.exp_pos _).le
  calc _ ≤ ENNReal.ofReal (Real.exp (-(2 * (T : ℝ) ^ 2))) + ENNReal.ofReal (Real.exp (-(2 * (T : ℝ) ^ 2)) + δ / 2) +
          ENNReal.ofReal (441 * Chold * (20 / 21) ^ (b + 1)) + ENNReal.ofReal ((y ^ 2 / (2 - y) ^ 2) ^ τ / y ^ c) +
          ENNReal.ofReal (6 * (2 * T + 1) * (2 * (a + τ) + 1) * C1 / (x.toNat + 1) + δ / 2) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add he (by positivity), ← ENNReal.ofReal_add (by positivity) hO,
          ← ENNReal.ofReal_add (by positivity) hI, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ## `QG` is controlled by the chance of few white steps (`SESSION 514`) -/

/-- The number of white renewal steps along a path: steps with `b = 3` taken from a point `(j', l')` with `ε < |φ(j', l')|`. -/
noncomputable def wcount (ε : ℝ) (φ : ℤ → ℤ → ℝ) : (K : ℕ) → ℤ → ℤ → (Fin K → ℕ) → ℕ
  | 0, _, _, _ => 0
  | K + 1, j, l, v => (if v 0 = 3 ∧ ε < |φ j l| then 1 else 0) + wcount ε φ K (j + 1) (l + v 0) (Fin.tail v)

/-- **The path weight is at most `(1 − 2ε²)^{#white renewal steps}`.** -/
theorem wprod_le_pow_wcount {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) :
    ∀ K j l v, wprod ε φ K j l v ≤ (1 - 2 * ε ^ 2) ^ wcount ε φ K j l v
  | 0, _, _, _ => by simp [wprod, wcount]
  | K + 1, j, l, v => by
    have ih := wprod_le_pow_wcount hε hε1 φ K (j + 1) (l + v 0) (Fin.tail v)
    have h0 : 0 ≤ 1 - 2 * ε ^ 2 := by nlinarith
    have hw := (wprod_bounds hε hε1 φ K (j + 1) (l + v 0) (Fin.tail v)).1
    simp only [wprod, wcount, pow_add]
    have hc : cwb ε φ j l (v 0) ≤ (1 - 2 * ε ^ 2) ^ (if v 0 = 3 ∧ ε < |φ j l| then 1 else 0) := by
      unfold cwb cw
      split_ifs with h1 h2 h3 h3 <;> simp_all
    calc cwb ε φ j l (v 0) * wprod ε φ K (j + 1) (l + v 0) (Fin.tail v)
        ≤ (1 - 2 * ε ^ 2) ^ (if v 0 = 3 ∧ ε < |φ j l| then 1 else 0) * wprod ε φ K (j + 1) (l + v 0) (Fin.tail v) :=
          mul_le_mul_of_nonneg_right hc hw
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (pow_nonneg h0 _)

/-- **`QG` is controlled by the chance of few white renewal steps** (Tao's step from (7.55) to (7.56)):
`QG K j l ≤ P(#white renewal steps ≤ K₀) + (1 − 2ε²)^{K₀+1}`. -/
theorem QG_le_few_white {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) (K : ℕ) (j l : ℤ) (K0 : ℕ) :
    QG ε φ K j l ≤ (P {ω | wcount ε φ K j l (R K ω) ≤ K0}).toReal + (1 - 2 * ε ^ 2) ^ (K0 + 1) := by
  have h0 : 0 ≤ 1 - 2 * ε ^ 2 := by nlinarith
  have h1 : 1 - 2 * ε ^ 2 ≤ 1 := by nlinarith
  set E := {ω : ℕ → ℕ | wcount ε φ K j l (R K ω) ≤ K0}
  have hE : MeasurableSet E := by
    have : E = R K ⁻¹' {v | wcount ε φ K j l v ≤ K0} := rfl
    rw [this]; refine (measurable_R K) (Set.to_countable _).measurableSet
  rw [← integral_wprod hε hε1 φ K j l]
  have hpt : ∀ ω, wprod ε φ K j l (R K ω) ≤ E.indicator 1 ω + (1 - 2 * ε ^ 2) ^ (K0 + 1) := by
    intro ω
    refine (wprod_le_pow_wcount hε hε1 φ K j l (R K ω)).trans ?_
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      have := pow_le_one₀ h0 h1 (n := wcount ε φ K j l (R K ω))
      have := pow_nonneg h0 (K0 + 1)
      linarith
    · rw [Set.indicator_of_notMem hω, zero_add]
      simp only [E, Set.mem_ofPred_eq, not_le] at hω
      refine pow_le_pow_of_le_one h0 h1 hω
  have hint1 : Integrable (fun ω => E.indicator (1 : (ℕ → ℕ) → ℝ) ω) P := (integrable_const 1).indicator hE
  calc ∫ ω, wprod ε φ K j l (R K ω) ∂P ≤ ∫ ω, (E.indicator 1 ω + (1 - 2 * ε ^ 2) ^ (K0 + 1)) ∂P := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
          (wprod_bounds hε hε1 φ K j l (R K ω)).1) (hint1.add (integrable_const _)) (Filter.Eventually.of_forall hpt)
    _ = (P E).toReal + (1 - 2 * ε ^ 2) ^ (K0 + 1) := by
        rw [integral_add hint1 (integrable_const _), integral_indicator_one hE, integral_const, smul_eq_mul,
          probReal_univ, one_mul, measureReal_def]

/-! ## `QG` is submultiplicative in time (`SESSION 515`) -/

/-- **`QG` is submultiplicative in time**: if `QG(K − τ, j + τ, ·) ≤ Bnd` everywhere, then `QG(K, j, l) ≤ QG(τ, j, l) · Bnd`. -/
theorem QG_le_mul_sup {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) {Bnd : ℝ} :
    ∀ (τ K : ℕ) (j l : ℤ), τ ≤ K → (∀ l'', QG ε φ (K - τ) (j + τ) l'' ≤ Bnd) → QG ε φ K j l ≤ QG ε φ τ j l * Bnd
  | 0, K, j, l, _, hB => by
    have := hB l
    simp only [Nat.sub_zero, Nat.cast_zero, add_zero] at this
    simp only [QG, one_mul]; refine this
  | τ + 1, K, j, l, hτ, hB => by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have ih : ∀ l', QG ε φ K' (j + 1) l' ≤ QG ε φ τ (j + 1) l' * Bnd := fun l' =>
      QG_le_mul_sup hε hε1 φ τ K' (j + 1) l' (by omega) fun l'' => by
        have := hB l''
        rw [show K' + 1 - (τ + 1) = K' - τ by omega, show j + ((τ + 1 : ℕ) : ℤ) = j + 1 + (τ : ℤ) by push_cast; ring]
          at this
        refine this
    have hc : ∀ s : ℕ, 0 ≤ ((1 : ℝ) / 2) ^ (s + 2) * wG ε φ j l s := fun s =>
      mul_nonneg (by positivity) (wG_nonneg hε hε1 _ _ _ _)
    have hsum : ∀ (L : ℕ) (q : ℤ), Summable fun s : ℕ =>
        ((1 : ℝ) / 2) ^ (s + 2) * wG ε φ j l s * QG ε φ L (j + 1) (q + (s + 2 : ℕ)) := by
      intro L q
      have h0 : ∀ s : ℕ, 0 ≤ ((1 : ℝ) / 2) ^ (s + 2) * wG ε φ j l s * QG ε φ L (j + 1) (q + (s + 2 : ℕ)) :=
        fun s => mul_nonneg (hc s) (QG_bounds hε hε1 φ _ _ _).1
      have hle : ∀ s : ℕ, ((1 : ℝ) / 2) ^ (s + 2) * wG ε φ j l s * QG ε φ L (j + 1) (q + (s + 2 : ℕ)) ≤
          ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) := by
        intro s
        calc _ ≤ ((1 : ℝ) / 2) ^ (s + 2) * (s + 1) * 1 := by
              gcongr <;> first
                | refine (QG_bounds hε hε1 φ _ _ _).1 | refine (QG_bounds hε hε1 φ _ _ _).2
                | refine wG_nonneg hε hε1 _ _ _ _ | refine wG_le _ _ _ _
          _ = _ := mul_one _
      refine Summable.of_nonneg_of_le h0 hle summable_pascal
    simp only [QG]
    rw [← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun s => ?_) (hsum K' l) ((hsum τ l).mul_right Bnd)
    calc ((1 : ℝ) / 2) ^ (s + 2) * wG ε φ j l s * QG ε φ K' (j + 1) (l + (s + 2 : ℕ))
        ≤ ((1 : ℝ) / 2) ^ (s + 2) * wG ε φ j l s * (QG ε φ τ (j + 1) (l + (s + 2 : ℕ)) * Bnd) :=
          mul_le_mul_of_nonneg_left (ih _) (hc s)
      _ = _ := by ring

/-- **P1 + P2 of `LEADS 514`**: if `QG(K − τ, j + τ, ·) ≤ Bnd`, then
`QG(K, j, l) ≤ (P(#white renewal steps in the first τ ≤ K₀) + (1−2ε²)^{K₀+1}) · Bnd`. -/
theorem QG_le_few_white_mul {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) {τ K : ℕ} (hτ : τ ≤ K) (j l : ℤ)
    {Bnd : ℝ} (hB : ∀ l'', QG ε φ (K - τ) (j + τ) l'' ≤ Bnd) (K0 : ℕ) :
    QG ε φ K j l ≤ ((P {ω | wcount ε φ τ j l (R τ ω) ≤ K0}).toReal + (1 - 2 * ε ^ 2) ^ (K0 + 1)) * Bnd := by
  have hB0 : 0 ≤ Bnd := le_trans (QG_bounds hε hε1 φ _ _ _).1 (hB 0)
  refine (QG_le_mul_sup hε hε1 φ τ K j l hτ hB).trans ?_
  refine mul_le_mul_of_nonneg_right (QG_le_few_white hε hε1 φ τ j l K0) hB0

/-! ## The remainder bound from the induction hypothesis (`SESSION 516`) -/

/-- First passage over level `0` at time `j'` means no renewal before: steps `0, …, j'−2` avoid `3`. -/
theorem FP_zero_sub (j' l' : ℕ) : FP 0 j' l' ⊆ {ω | ∀ t < j' - 1, ω (0 + t) ≠ 3} := by
  intro ω hω t ht h3
  obtain ⟨-, -, -, -, hf⟩ := hω
  have := hf (t + 1) (by omega) (by omega) (by simpa using h3)
  have hB : 3 ≤ B (t + 1) ω := by
    simp only [B, Finset.sum_range_succ]; simp only [zero_add] at h3; omega
  omega

/-- No renewal within `K` steps forces `K` steps without `3`. -/
theorem no_FP_zero_sub (K : ℕ) : (⋃ j' ∈ range (K + 1), ⋃ l' : ℕ, FP 0 j' l')ᶜ ⊆ {ω | ∀ t < K, ω (0 + t) ≠ 3} := by
  classical
  intro ω hω t ht h3
  refine hω ?_
  have hex : ∃ t, t < K ∧ ω t = 3 := ⟨t, ht, by simpa using h3⟩
  obtain ⟨ht0K, ht03⟩ := Nat.find_spec hex
  refine Set.mem_iUnion₂.mpr ⟨Nat.find hex + 1, Finset.mem_range.mpr (by omega),
    Set.mem_iUnion.mpr ⟨B (Nat.find hex + 1) ω, ?_⟩⟩
  refine ⟨by omega, by simpa using ht03, rfl, ?_, fun i hi1 hi2 hi3 => ?_⟩
  · simp only [B, Finset.sum_range_succ]; omega
  · exfalso
    have := Nat.find_min hex (show i - 1 < Nat.find hex by omega)
    refine this ⟨by omega, hi3⟩

/-- **P3 of `LEADS 514`: the remainder bound from the induction hypothesis.** Let `hM` hold on `(N − m, N]`, `N − m ≤ j''`, and
`K = N − j'' ≥ 2`. Then `QG(K, j'', l'') ≤ M (2/K)^A + M (3/4)^{K/2} + (3/4)^K` for every `l''`. -/
theorem QG_rest_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) {N m A : ℕ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (j' : ℕ) (l' : ℤ), N - m < j' → j' ≤ N → (max ((N : ℝ) - j') 1) ^ A * Qt ε φ N j' l' ≤ M)
    {j'' : ℕ} (hj : N - m ≤ j'') (hK : 2 ≤ N - j'') (l'' : ℤ) :
    QG ε φ (N - j'') j'' l'' ≤ M * (2 / ((N - j'' : ℕ) : ℝ)) ^ A + M * (3 / 4) ^ ((N - j'') / 2) + (3 / 4) ^ (N - j'') := by
  classical
  set K := N - j''
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hQ := QG_le_FP hε hε1 φ K (j'' : ℤ) l'' 0
  -- the per-term bound
  set b : ℕ → ℝ := fun j' => if j' ≤ K / 2 then M * (2 / (K : ℝ)) ^ A else M
  have hb : ∀ j' ∈ range (K + 1), ∀ l' : ℕ, P (FP 0 j' l') *
      ENNReal.ofReal (cw ε φ ((j'' : ℤ) + j' - 1) (l'' + l' - 3) * QG ε φ (K - j') ((j'' : ℤ) + j') (l'' + l')) ≤
      P (FP 0 j' l') * ENNReal.ofReal (b j') := by
    intro j' hj' l'
    rw [Finset.mem_range] at hj'
    rcases Nat.eq_zero_or_pos j' with h0 | hpos
    · have : P (FP 0 j' l') = 0 := measure_mono_null (fun ω hω => absurd hω.1 (by omega)) measure_empty
      simp [this]
    gcongr
    have hQt : cw ε φ ((j'' : ℤ) + j' - 1) (l'' + l' - 3) * QG ε φ (K - j') ((j'' : ℤ) + j') (l'' + l') =
        Qt ε φ N (j'' + j') (l'' + l') := by
      simp only [Qt]; push_cast
      rw [show N - (j'' + j') = K - j' by omega]
    rw [hQt]
    have hm := hM (j'' + j') (l'' + l') (by omega) (by omega)
    have hQt0 : 0 ≤ Qt ε φ N (j'' + j') (l'' + l') :=
      mul_nonneg (cw_bounds hε hε1 φ _ _).1 (QG_bounds hε hε1 φ _ _ _).1
    have hmax1 : (1 : ℝ) ≤ max ((N : ℝ) - ((j'' + j' : ℕ) : ℝ)) 1 := le_max_right _ _
    simp only [b]
    split_ifs with hh
    · have hlow : (K : ℝ) / 2 ≤ max ((N : ℝ) - ((j'' + j' : ℕ) : ℝ)) 1 := by
        refine le_trans ?_ (le_max_left _ _)
        have : ((K - K / 2 : ℕ) : ℝ) ≤ (N : ℝ) - ((j'' + j' : ℕ) : ℝ) := by
          rw [← Nat.cast_sub (by omega)]; exact_mod_cast (by omega : K - K / 2 ≤ N - (j'' + j'))
        have h2 : (K : ℝ) / 2 ≤ ((K - K / 2 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (Nat.div_le_self _ _)]
          have := Nat.cast_div_le (α := ℝ) (m := K) (n := 2)
          push_cast at this ⊢; linarith
        linarith
      have hpow : ((K : ℝ) / 2) ^ A ≤ (max ((N : ℝ) - ((j'' + j' : ℕ) : ℝ)) 1) ^ A :=
        pow_le_pow_left₀ (by positivity) hlow A
      have hpos : (0 : ℝ) < ((K : ℝ) / 2) ^ A := by positivity
      calc Qt ε φ N (j'' + j') (l'' + l') ≤ M / ((K : ℝ) / 2) ^ A := by
            rw [le_div_iff₀ hpos, mul_comm]; refine le_trans (mul_le_mul_of_nonneg_right hpow hQt0) hm
        _ = M * (2 / (K : ℝ)) ^ A := by rw [div_eq_mul_inv, ← inv_pow, inv_div]
    · have : (1 : ℝ) ≤ (max ((N : ℝ) - ((j'' + j' : ℕ) : ℝ)) 1) ^ A := one_le_pow₀ hmax1
      nlinarith
  -- sum the per-term bounds
  have hsplit : ∑ j' ∈ range (K + 1), ∑' l' : ℕ, P (FP 0 j' l') * ENNReal.ofReal (b j') ≤
      ENNReal.ofReal (M * (2 / (K : ℝ)) ^ A) + ENNReal.ofReal (M * (3 / 4) ^ (K / 2)) := by
    have hsum1 : ∑ j' ∈ range (K + 1), ∑' l' : ℕ, P (FP 0 j' l') ≤ 1 := by
      calc ∑ j' ∈ range (K + 1), ∑' l' : ℕ, P (FP 0 j' l') ≤ ∑' j', ∑' l', P (FP 0 j' l') := ENNReal.sum_le_tsum _
        _ = 1 := by rw [← ENNReal.tsum_prod (f := fun j' l' => P (FP 0 j' l')), tsum_FP_eq_one]
    have hlate : ∑ j' ∈ (range (K + 1)).filter (fun j' => ¬ j' ≤ K / 2), ∑' l' : ℕ, P (FP 0 j' l') ≤
        ENNReal.ofReal ((3 / 4) ^ (K / 2)) := by
      rw [← P_no_three 0 (K / 2)]
      have hdisj : Pairwise (Function.onFun Disjoint fun p : ℕ × ℕ =>
          if ¬ p.1 ≤ K / 2 then FP 0 p.1 p.2 else ∅) := by
        intro p q hpq
        have := FP_disjoint 0 hpq
        simp only [Function.onFun] at this ⊢
        split_ifs
        all_goals first | refine this | simp
      calc ∑ j' ∈ (range (K + 1)).filter (fun j' => ¬ j' ≤ K / 2), ∑' l' : ℕ, P (FP 0 j' l')
          ≤ ∑' j', ∑' l', P (if ¬ j' ≤ K / 2 then FP 0 j' l' else ∅) := by
            refine le_trans (Finset.sum_le_sum fun j' hj' => le_of_eq (tsum_congr fun l' => ?_)) (ENNReal.sum_le_tsum _)
            simp only [Finset.mem_filter] at hj'
            rw [if_pos hj'.2]
        _ = P (⋃ p : ℕ × ℕ, if ¬ p.1 ≤ K / 2 then FP 0 p.1 p.2 else ∅) := by
            rw [measure_iUnion hdisj (fun p => by
                split_ifs <;> first | refine measurableSet_FP 0 p.1 p.2 | refine MeasurableSet.empty),
              ENNReal.tsum_prod']
        _ ≤ _ := by
            refine measure_mono fun ω hω => ?_
            obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hω
            split_ifs at hp with hh
            all_goals first
              | (simp at hp)
              | (intro t ht; refine FP_zero_sub p.1 p.2 hp t (by omega))
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun j' => j' ≤ K / 2)]
    refine add_le_add ?_ ?_
    · calc ∑ j' ∈ (range (K + 1)).filter (fun j' => j' ≤ K / 2), ∑' l' : ℕ, P (FP 0 j' l') * ENNReal.ofReal (b j')
          = ∑ j' ∈ (range (K + 1)).filter (fun j' => j' ≤ K / 2), ∑' l' : ℕ, P (FP 0 j' l') *
              ENNReal.ofReal (M * (2 / (K : ℝ)) ^ A) :=
            Finset.sum_congr rfl fun j' hj' => tsum_congr fun l' => by
              simp only [Finset.mem_filter] at hj'; simp only [b, if_pos hj'.2]
        _ = (∑ j' ∈ (range (K + 1)).filter (fun j' => j' ≤ K / 2), ∑' l' : ℕ, P (FP 0 j' l')) *
              ENNReal.ofReal (M * (2 / (K : ℝ)) ^ A) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j' _ => ENNReal.tsum_mul_right
        _ ≤ 1 * ENNReal.ofReal (M * (2 / (K : ℝ)) ^ A) := by
            gcongr
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le) hsum1
        _ = _ := one_mul _
    · calc ∑ j' ∈ (range (K + 1)).filter (fun j' => ¬ j' ≤ K / 2), ∑' l' : ℕ, P (FP 0 j' l') * ENNReal.ofReal (b j')
          = (∑ j' ∈ (range (K + 1)).filter (fun j' => ¬ j' ≤ K / 2), ∑' l' : ℕ, P (FP 0 j' l')) * ENNReal.ofReal M := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j' hj' => ?_
            simp only [Finset.mem_filter] at hj'
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun l' => by simp only [b, if_neg hj'.2]
        _ ≤ ENNReal.ofReal ((3 / 4) ^ (K / 2)) * ENNReal.ofReal M := by gcongr
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hrest : P (⋃ j' ∈ range (K + 1), ⋃ l' : ℕ, FP 0 j' l')ᶜ ≤ ENNReal.ofReal ((3 / 4) ^ K) := by
    rw [← P_no_three 0 K]; refine measure_mono (no_FP_zero_sub K)
  have htot : ENNReal.ofReal (QG ε φ K j'' l'') ≤
      ENNReal.ofReal (M * (2 / (K : ℝ)) ^ A + M * (3 / 4) ^ (K / 2) + (3 / 4) ^ K) := by
    refine hQ.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ((Finset.sum_le_sum fun j' hj' => ENNReal.tsum_le_tsum fun l' => hb j' hj' l').trans hsplit) hrest
  rwa [ENNReal.ofReal_le_ofReal_iff (by positivity)] at htot

/-! ## Uniform (7.51): exits land white at least half the time (`SESSION 517`) -/

open Classical in
/-- **Uniform (7.51): exits land white at least half the time.** There is `R₀` such that for `R ≥ R₀`, any phase `θ`, any member
`Δ ∈ BlackTris θ ε R` containing `(j, l)` with `1 ≤ j`, and `s = ls − l`, first passage over `s` lands on a black point
`(j + j', l + l')` with probability at most `1/2`. -/
theorem exit_black_le_half : ∃ R0 : ℕ, ∀ R, R0 ≤ R → ∀ (θ : ℤ → ℤ → ℝ) (ε : ℝ) (Δ : ℤ × ℤ × ℝ), Δ ∈ BlackTris θ ε R →
    ∀ (j l : ℤ), InTri Δ.1 Δ.2.1 Δ.2.2 ε (j, l) → 1 ≤ j → ∀ s : ℕ, (s : ℤ) = Δ.2.1 - l →
    ∑' p : ℕ × ℕ, (if |θ (j + p.1) (l + p.2)| ≤ ε then P (FP s p.1 p.2) else 0) ≤ 1 / 2 := by
  obtain ⟨R0, hR0⟩ := window_half
  refine ⟨R0, fun R hR θ ε Δ hΔ j l h0 hj1 s hs => ?_⟩
  refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) (hR0 R hR s)
  by_cases hb : |θ (j + p.1) (l + p.2)| ≤ ε
  · rw [if_pos hb]
    by_cases hw : 3 * s / 10 + R + 1 ≤ p.1 ∨ s + R < p.2
    · rw [if_pos hw]
    · push Not at hw
      by_cases hsl : s < p.2
      · exfalso
        have ht : 0 ≤ Δ.2.2 := by rw [hΔ.2.1]; refine abs_nonneg _
        have hst : (Δ.2.1 - l).toNat = s := by omega
        obtain ⟨hnot, hnear⟩ := window_near_tri (R := R) (j' := p.1) (l' := p.2) ht h0 (by rw [hst]; omega)
          (by omega) (by omega)
        have := hΔ.2.2.2 (j + p.1, l + p.2) (by simp only; omega) hnot hnear
        simp only at this
        linarith
      · rw [measure_mono_null (fun ω hω => absurd hω.2.2.2.1 (by omega)) measure_empty]; refine zero_le
  · rw [if_neg hb]; refine zero_le

/-! ## Lemma 7.9's trial chain (`SESSION 518`) -/

/-- The walk seen from step `k`: `b_{k+1}, b_{k+2}, …`. -/
def shiftω (k : ℕ) (ω : ℕ → ℕ) : ℕ → ℕ := fun t => ω (k + t)

theorem FP_congr {s j l : ℕ} {ω ω' : ℕ → ℕ} (h : ∀ k < j, ω k = ω' k) : ω ∈ FP s j l ↔ ω' ∈ FP s j l := by
  have hR : R j ω = R j ω' := funext fun t => h t t.2
  constructor
  · intro hω; rw [FP_eq_preimage] at hω ⊢; simp only [Set.mem_preimage] at hω ⊢; rw [← hR]; refine hω
  · intro hω; rw [FP_eq_preimage] at hω ⊢; simp only [Set.mem_preimage] at hω ⊢; rw [hR]; refine hω

open Classical in
/-- The first renewal time `t < n` (`t = 0` or `b_t = 3`) at which the walk from `x` stands on a black point of `θ`. -/
noncomputable def firstBlackT (θ : ℤ → ℤ → ℝ) (ε : ℝ) (n : ℕ) (x : ℤ × ℤ) (ω : ℕ → ℕ) : Option ℕ :=
  if h : ∃ t, t < n ∧ (t = 0 ∨ ω (t - 1) = 3) ∧ |θ (x.1 + t) (x.2 + B t ω)| ≤ ε then some (Nat.find h) else none

open Classical in
/-- The first-passage time over level `s` if it is `< n`. -/
noncomputable def fpT (s n : ℕ) (ω : ℕ → ℕ) : Option ℕ :=
  if h : ∃ t, t < n ∧ ω ∈ FP s t (B t ω) then some (Nat.find h) else none

theorem firstBlackT_congr (θ : ℤ → ℤ → ℝ) (ε : ℝ) (n : ℕ) (x : ℤ × ℤ) {ω ω' : ℕ → ℕ} (h : ∀ k < n, ω k = ω' k) :
    firstBlackT θ ε n x ω = firstBlackT θ ε n x ω' := by
  classical
  have key : ∀ t, t < n → (((t = 0 ∨ ω (t - 1) = 3) ∧ |θ (x.1 + t) (x.2 + B t ω)| ≤ ε) ↔
      ((t = 0 ∨ ω' (t - 1) = 3) ∧ |θ (x.1 + t) (x.2 + B t ω')| ≤ ε)) := by
    intro t ht
    rw [B_congr fun k hk => h k (by omega)]
    rcases Nat.eq_zero_or_pos t with h0 | hp
    · simp [h0]
    · rw [h (t - 1) (by omega)]
  have hex : (∃ t, t < n ∧ (t = 0 ∨ ω (t - 1) = 3) ∧ |θ (x.1 + t) (x.2 + B t ω)| ≤ ε) ↔
      (∃ t, t < n ∧ (t = 0 ∨ ω' (t - 1) = 3) ∧ |θ (x.1 + t) (x.2 + B t ω')| ≤ ε) :=
    ⟨fun ⟨t, ht, hp⟩ => ⟨t, ht, (key t ht).mp hp⟩, fun ⟨t, ht, hp⟩ => ⟨t, ht, (key t ht).mpr hp⟩⟩
  unfold firstBlackT
  by_cases h1 : ∃ t, t < n ∧ (t = 0 ∨ ω (t - 1) = 3) ∧ |θ (x.1 + t) (x.2 + B t ω)| ≤ ε
  · have h2 := hex.mp h1
    rw [dif_pos h1, dif_pos h2]
    congr 1
    refine le_antisymm (Nat.find_mono fun t ⟨ht, hp⟩ => ⟨ht, (key t ht).mpr hp⟩)
      (Nat.find_mono fun t ⟨ht, hp⟩ => ⟨ht, (key t ht).mp hp⟩)
  · rw [dif_neg h1, dif_neg (fun h2 => h1 (hex.mpr h2))]

theorem fpT_congr (s n : ℕ) {ω ω' : ℕ → ℕ} (h : ∀ k < n, ω k = ω' k) : fpT s n ω = fpT s n ω' := by
  classical
  have key : ∀ t, t < n → (ω ∈ FP s t (B t ω) ↔ ω' ∈ FP s t (B t ω')) := by
    intro t ht
    rw [B_congr fun k hk => h k (by omega)]
    refine FP_congr fun k hk => h k (by omega)
  have hex : (∃ t, t < n ∧ ω ∈ FP s t (B t ω)) ↔ (∃ t, t < n ∧ ω' ∈ FP s t (B t ω')) :=
    ⟨fun ⟨t, ht, hp⟩ => ⟨t, ht, (key t ht).mp hp⟩, fun ⟨t, ht, hp⟩ => ⟨t, ht, (key t ht).mpr hp⟩⟩
  unfold fpT
  by_cases h1 : ∃ t, t < n ∧ ω ∈ FP s t (B t ω)
  · rw [dif_pos h1, dif_pos (hex.mp h1)]
    congr 1
    refine le_antisymm (Nat.find_mono fun t ⟨ht, hp⟩ => ⟨ht, (key t ht).mpr hp⟩)
      (Nat.find_mono fun t ⟨ht, hp⟩ => ⟨ht, (key t ht).mp hp⟩)
  · rw [dif_neg h1, dif_neg (fun h2 => h1 (hex.mpr h2))]

/-- **The trial chain of Lemma 7.9.** From `x`, with `n` steps left, a trial goes to the first black renewal point `y`, then makes a first passage
over the top of `y`'s triangle `tri y`, landing at `z`. The trial succeeds if `z` is white. The chain then restarts from `z`. The value is the
number of successes among `R` trials, or `none` if they do not finish within `n` steps. -/
noncomputable def chainS (θ : ℤ → ℤ → ℝ) (ε : ℝ) (tri : ℤ × ℤ → ℤ × ℤ × ℝ) :
    ℕ → ℕ → ℤ × ℤ → (ℕ → ℕ) → Option ℕ
  | 0, _, _, _ => some 0
  | R + 1, n, x, ω =>
    match firstBlackT θ ε n x ω with
    | none => none
    | some t1 =>
      match fpT ((tri (x.1 + t1, x.2 + B t1 ω)).2.1 - (x.2 + B t1 ω)).toNat (n - t1) (shiftω t1 ω) with
      | none => none
      | some e =>
        (chainS θ ε tri R (n - t1 - e) (x.1 + t1 + e, x.2 + B t1 ω + B e (shiftω t1 ω)) (shiftω (t1 + e) ω)).map
          fun k => k + if |θ (x.1 + t1 + e) (x.2 + B t1 ω + B e (shiftω t1 ω))| ≤ ε then 0 else 1

/-- The trial chain depends only on the first `n` steps. -/
theorem chainS_congr (θ : ℤ → ℤ → ℝ) (ε : ℝ) (tri : ℤ × ℤ → ℤ × ℤ × ℝ) :
    ∀ (R n : ℕ) (x : ℤ × ℤ) {ω ω' : ℕ → ℕ}, (∀ k < n, ω k = ω' k) → chainS θ ε tri R n x ω = chainS θ ε tri R n x ω'
  | 0, _, _, _, _, _ => rfl
  | R + 1, n, x, ω, ω', h => by
    classical
    simp only [chainS]
    rw [firstBlackT_congr θ ε n x h]
    rcases hfb : firstBlackT θ ε n x ω' with _ | t1
    · rfl
    · have ht1 : t1 < n := by
        unfold firstBlackT at hfb
        split_ifs at hfb with hh
        simp only [Option.some.injEq] at hfb
        rw [← hfb]; refine (Nat.find_spec hh).1
      have hB : B t1 ω = B t1 ω' := B_congr fun k hk => h k (by omega)
      have hsh : ∀ k < n - t1, shiftω t1 ω k = shiftω t1 ω' k := fun k hk => h (t1 + k) (by omega)
      simp only
      rw [hB, fpT_congr _ _ hsh]
      rcases hfp : fpT ((tri (x.1 + t1, x.2 + B t1 ω')).2.1 - (x.2 + B t1 ω')).toNat (n - t1) (shiftω t1 ω') with _ | e
      · rfl
      · have he : e < n - t1 := by
          unfold fpT at hfp
          split_ifs at hfp with hh
          simp only [Option.some.injEq] at hfp
          rw [← hfp]; refine (Nat.find_spec hh).1
        have hBe : B e (shiftω t1 ω) = B e (shiftω t1 ω') := B_congr fun k hk => hsh k (by omega)
        simp only
        rw [hBe, chainS_congr θ ε tri R (n - t1 - e) _ (ω := shiftω (t1 + e) ω) (ω' := shiftω (t1 + e) ω') fun k hk => h (t1 + e + k) (by omega)]

/-! ## Strong Markov for locally determined data (`SESSION 519`) -/

/-- A set that depends only on the first `k` steps is a cylinder over `R k`. -/
theorem eq_preimage_of_local {k : ℕ} {E : Set (ℕ → ℕ)} (h : ∀ ω ω', (∀ t < k, ω t = ω' t) → ω ∈ E → ω' ∈ E) :
    E = R k ⁻¹' (R k '' E) := by
  refine (Set.subset_preimage_image _ _).antisymm ?_
  rintro ω ⟨ω', hω', hR⟩
  refine h ω' ω (fun t ht => congrFun hR ⟨t, ht⟩) hω'

theorem measurableSet_of_local {k : ℕ} {E : Set (ℕ → ℕ)} (h : ∀ ω ω', (∀ t < k, ω t = ω' t) → ω ∈ E → ω' ∈ E) :
    MeasurableSet E := by
  rw [eq_preimage_of_local h]; refine (measurable_R k) (Set.to_countable _).measurableSet

/-- Extend a finite path by zeros. -/
def extP {n : ℕ} (v : Fin n → ℕ) : ℕ → ℕ := fun t => if h : t < n then v ⟨t, h⟩ else 0

theorem extP_Rb (i n : ℕ) (ω : ℕ → ℕ) : ∀ k < n, extP (Rb i n ω) k = shiftω i ω k := by
  intro k hk; simp [extP, hk, Rb, shiftω]

/-- **Past and future factor**: for a cylinder `E = R k ⁻¹' S` and `G ≥ 0`,
`∫ 1_E · G(b_{k+1..k+n}) = P(E) · ∫ G(b_{1..n})`. -/
theorem lintegral_indicator_mul_Rb (k n : ℕ) (S : Set (Fin k → ℕ)) (G : (Fin n → ℕ) → ENNReal) :
    ∫⁻ ω, (R k ⁻¹' S).indicator 1 ω * G (Rb k n ω) ∂P = P (R k ⁻¹' S) * ∫⁻ ω, G (Rb 0 n ω) ∂P := by
  have hS : MeasurableSet (R k ⁻¹' S) := (measurable_R k) (Set.to_countable _).measurableSet
  have hf : (fun ω => (R k ⁻¹' S).indicator (1 : (ℕ → ℕ) → ENNReal) ω) = (S.indicator 1) ∘ R k := by
    funext ω; rfl
  have hind : IndepFun (fun ω => (R k ⁻¹' S).indicator (1 : (ℕ → ℕ) → ENNReal) ω) (fun ω => G (Rb k n ω)) P := by
    rw [hf]; refine (indepFun_R_Rb k n).comp (measurable_of_countable _) (measurable_of_countable _)
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (measurable_one.indicator hS).aemeasurable
    (g := fun ω => G (Rb k n ω)) ((measurable_of_countable G).comp (measurable_Rb k n)).aemeasurable hind,
    lintegral_indicator_one hS]
  rw [lintegral_Rb k n G, lintegral_Rb 0 n G]

theorem fpT_eq_some_iff {s n e : ℕ} {ω : ℕ → ℕ} : fpT s n ω = some e ↔ e < n ∧ ω ∈ FP s e (B e ω) := by
  classical
  unfold fpT
  constructor
  · intro h
    split_ifs at h with hh
    simp only [Option.some.injEq] at h
    rw [← h]; refine Nat.find_spec hh
  · intro ⟨he, hF⟩
    have hh : ∃ t, t < n ∧ ω ∈ FP s t (B t ω) := ⟨e, he, hF⟩
    rw [dif_pos hh]
    congr 1
    have hspec := Nat.find_spec hh
    by_contra hne
    have := FP_disjoint s (show ((Nat.find hh, B (Nat.find hh) ω) : ℕ × ℕ) ≠ (e, B e ω) by
      intro heq; refine hne (Prod.mk.inj heq).1)
    refine Set.disjoint_left.mp this hspec.2 hF

theorem firstBlackT_eq_some_iff {θ : ℤ → ℤ → ℝ} {ε : ℝ} {n t1 : ℕ} {x : ℤ × ℤ} {ω : ℕ → ℕ} :
    firstBlackT θ ε n x ω = some t1 ↔ t1 < n ∧ ((t1 = 0 ∨ ω (t1 - 1) = 3) ∧ |θ (x.1 + t1) (x.2 + B t1 ω)| ≤ ε) ∧
      ∀ t < t1, ¬ ((t = 0 ∨ ω (t - 1) = 3) ∧ |θ (x.1 + t) (x.2 + B t ω)| ≤ ε) := by
  classical
  unfold firstBlackT
  constructor
  · intro h
    split_ifs at h with hh
    simp only [Option.some.injEq] at h
    rw [← h]
    refine ⟨(Nat.find_spec hh).1, (Nat.find_spec hh).2, fun t ht hp => ?_⟩
    refine Nat.find_min hh ht ⟨by have := (Nat.find_spec hh).1; omega, hp⟩
  · intro ⟨h1, h2, h3⟩
    have hh : ∃ t, t < n ∧ (t = 0 ∨ ω (t - 1) = 3) ∧ |θ (x.1 + t) (x.2 + B t ω)| ≤ ε := ⟨t1, h1, h2⟩
    rw [dif_pos hh]
    congr 1
    refine le_antisymm (Nat.find_min' hh ⟨h1, h2⟩) ?_
    by_contra hlt
    push Not at hlt
    refine h3 _ hlt (Nat.find_spec hh).2

/-- **Strong Markov for locally determined data.** Let `D` take values in a countable type, with `{D = some d}` determined by the first `τ d`
steps, and let `G d` depend only on the first `m d` steps. Then the walk after `τ d` on `{D = some d}` contributes
`P(D = some d) · ∫ G d`. -/
theorem lintegral_local_markov {α : Type*} [Countable α] [DecidableEq α] (D : (ℕ → ℕ) → Option α) (τ m : α → ℕ) (F : α → ENNReal)
    (G : α → (ℕ → ℕ) → ENNReal) (hD : ∀ d ω ω', (∀ t < τ d, ω t = ω' t) → D ω = some d → D ω' = some d)
    (hG : ∀ d ω ω', (∀ t < m d, ω t = ω' t) → G d ω = G d ω') :
    ∫⁻ ω, (∑' d, if D ω = some d then F d * G d (shiftω (τ d) ω) else 0) ∂P =
      ∑' d, F d * P {ω | D ω = some d} * ∫⁻ ω, G d ω ∂P := by
  have hE : ∀ d, {ω | D ω = some d} = R (τ d) ⁻¹' (R (τ d) '' {ω | D ω = some d}) := fun d =>
    eq_preimage_of_local fun ω ω' h hω => hD d ω ω' h hω
  have hterm : ∀ d, (fun ω => if D ω = some d then F d * G d (shiftω (τ d) ω) else 0) =
      fun ω => F d * ((R (τ d) ⁻¹' (R (τ d) '' {ω | D ω = some d})).indicator 1 ω *
        (fun v => G d (extP v)) (Rb (τ d) (m d) ω)) := by
    intro d; funext ω
    have hg : G d (shiftω (τ d) ω) = G d (extP (Rb (τ d) (m d) ω)) :=
      hG d _ _ fun t ht => (extP_Rb (τ d) (m d) ω t ht).symm
    rw [← hE d]
    by_cases h : D ω = some d
    · rw [if_pos h, Set.indicator_of_mem (show ω ∈ {ω | D ω = some d} from h), hg]; simp
    · rw [if_neg h, Set.indicator_of_notMem (show ω ∉ {ω | D ω = some d} from h)]; simp
  have hmeas : ∀ d, Measurable fun ω => (R (τ d) ⁻¹' (R (τ d) '' {ω | D ω = some d})).indicator (1 : (ℕ → ℕ) → ENNReal) ω *
      (fun v => G d (extP v)) (Rb (τ d) (m d) ω) :=
    fun d => (measurable_one.indicator ((measurable_R _) (Set.to_countable _).measurableSet)).mul
      ((measurable_of_countable (fun v : Fin (m d) → ℕ => G d (extP v))).comp (measurable_Rb _ _))
  rw [lintegral_tsum fun d => by rw [hterm d]; refine ((hmeas d).const_mul _).aemeasurable]
  refine tsum_congr fun d => ?_
  rw [hterm d, lintegral_const_mul _ (hmeas d), lintegral_indicator_mul_Rb (τ d) (m d) _ (fun v => G d (extP v)),
    ← hE d, mul_assoc]
  congr 2
  refine lintegral_congr fun ω => ?_
  refine hG d _ _ fun t ht => ?_
  rw [extP_Rb 0 (m d) ω t ht]; simp [shiftω]

/-! ## One trial's moment (`SESSION 520`) -/

theorem measurableSet_fpT_B (s M e b : ℕ) : MeasurableSet {ω : ℕ → ℕ | fpT s M ω = some e ∧ B e ω = b} := by
  refine measurableSet_of_local (k := M + e) fun ω ω' h hω => ⟨?_, ?_⟩
  · rw [← fpT_congr s M fun t ht => h t (by omega)]; refine hω.1
  · rw [← B_congr fun t ht => h t (by omega)]; refine hω.2

open Classical in
/-- **One trial's moment.** From a point `y` whose first passage over `s` lands black with probability `≤ 1/2`, weighting a white landing by
`λ ≤ 1` and a black one by `1` has expectation `≤ λ + (1 − λ)/2`. -/
theorem lintegral_exit_moment (θ : ℤ → ℤ → ℝ) (ε : ℝ) (y : ℤ × ℤ) (s M : ℕ) {lam : ENNReal} (hlam : lam ≤ 1)
    (hhalf : ∑' p : ℕ × ℕ, (if |θ (y.1 + p.1) (y.2 + p.2)| ≤ ε then P (FP s p.1 p.2) else 0) ≤ 1 / 2) :
    ∫⁻ ω, (∑' p : ℕ × ℕ, if fpT s M ω = some p.1 ∧ B p.1 ω = p.2 then
      (if |θ (y.1 + p.1) (y.2 + p.2)| ≤ ε then 1 else lam) else 0) ∂P ≤ lam + (1 - lam) * (1 / 2) := by
  set c : ℕ × ℕ → ENNReal := fun p => if |θ (y.1 + p.1) (y.2 + p.2)| ≤ ε then 1 else lam with hc
  have hterm : ∀ p : ℕ × ℕ, (fun ω => if fpT s M ω = some p.1 ∧ B p.1 ω = p.2 then c p else 0) =
      {ω | fpT s M ω = some p.1 ∧ B p.1 ω = p.2}.indicator (fun _ => c p) := by
    intro p; funext ω; simp only [Set.indicator, Set.mem_ofPred_eq]
  have hsub : ∀ p : ℕ × ℕ, {ω | fpT s M ω = some p.1 ∧ B p.1 ω = p.2} ⊆ FP s p.1 p.2 := by
    intro p ω ⟨h1, h2⟩
    have := (fpT_eq_some_iff.mp h1).2
    rw [h2] at this; refine this
  calc ∫⁻ ω, (∑' p : ℕ × ℕ, if fpT s M ω = some p.1 ∧ B p.1 ω = p.2 then c p else 0) ∂P
      = ∑' p : ℕ × ℕ, c p * P {ω | fpT s M ω = some p.1 ∧ B p.1 ω = p.2} := by
        rw [lintegral_tsum fun p => by
          rw [hterm p]; refine (measurable_const.indicator (measurableSet_fpT_B s M p.1 p.2)).aemeasurable]
        refine tsum_congr fun p => ?_
        rw [hterm p, lintegral_indicator_const (measurableSet_fpT_B s M p.1 p.2)]
    _ ≤ ∑' p : ℕ × ℕ, c p * P (FP s p.1 p.2) := ENNReal.tsum_le_tsum fun p => by gcongr; refine hsub p
    _ = ∑' p : ℕ × ℕ, (lam * P (FP s p.1 p.2) +
          (1 - lam) * (if |θ (y.1 + p.1) (y.2 + p.2)| ≤ ε then P (FP s p.1 p.2) else 0)) := by
        refine tsum_congr fun p => ?_
        simp only [hc]
        split_ifs
        · rw [← add_mul, add_tsub_cancel_of_le hlam]
        · rw [mul_zero, add_zero, mul_comm]
    _ = lam * ∑' p : ℕ × ℕ, P (FP s p.1 p.2) +
          (1 - lam) * ∑' p : ℕ × ℕ, (if |θ (y.1 + p.1) (y.2 + p.2)| ≤ ε then P (FP s p.1 p.2) else 0) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ lam + (1 - lam) * (1 / 2) := by
        rw [tsum_FP_eq_one, mul_one]; gcongr

/-! ## Lemma 7.9's moment bound (`SESSION 521`) -/

theorem firstBlackT_stop {θ : ℤ → ℤ → ℝ} {ε : ℝ} {n t1 : ℕ} {x : ℤ × ℤ} {ω ω' : ℕ → ℕ} (h : ∀ k < t1, ω k = ω' k)
    (h1 : firstBlackT θ ε n x ω = some t1) : firstBlackT θ ε n x ω' = some t1 := by
  have key : ∀ t, t ≤ t1 → (((t = 0 ∨ ω (t - 1) = 3) ∧ |θ (x.1 + t) (x.2 + B t ω)| ≤ ε) ↔
      ((t = 0 ∨ ω' (t - 1) = 3) ∧ |θ (x.1 + t) (x.2 + B t ω')| ≤ ε)) := by
    intro t ht
    rw [B_congr fun k hk => h k (by omega)]
    rcases Nat.eq_zero_or_pos t with h0 | hp
    · simp [h0]
    · rw [h (t - 1) (by omega)]
  obtain ⟨ha, hb, hc⟩ := firstBlackT_eq_some_iff.mp h1
  refine firstBlackT_eq_some_iff.mpr ⟨ha, (key t1 le_rfl).mp hb, fun t ht hp => hc t ht ((key t ht.le).mpr hp)⟩

theorem fpT_stop {s M e : ℕ} {ω ω' : ℕ → ℕ} (h : ∀ k < e, ω k = ω' k) (h1 : fpT s M ω = some e) : fpT s M ω' = some e := by
  obtain ⟨ha, hb⟩ := fpT_eq_some_iff.mp h1
  refine fpT_eq_some_iff.mpr ⟨ha, ?_⟩
  rw [← B_congr h]; refine (FP_congr h).mp hb

/-- The level a trial must cross from the black point `(x.1 + t₁, x.2 + b₁)`: the top of its triangle. -/
noncomputable def trialS (tri : ℤ × ℤ → ℤ × ℤ × ℝ) (x : ℤ × ℤ) (t1 b1 : ℕ) : ℕ :=
  ((tri (x.1 + t1, x.2 + b1)).2.1 - (x.2 + b1)).toNat

/-- The data of the first trial: `((t₁, B_{t₁}), (e, B_e after t₁))`. -/
noncomputable def trialD (θ : ℤ → ℤ → ℝ) (ε : ℝ) (tri : ℤ × ℤ → ℤ × ℤ × ℝ) (n : ℕ) (x : ℤ × ℤ) (ω : ℕ → ℕ) :
    Option ((ℕ × ℕ) × (ℕ × ℕ)) :=
  match firstBlackT θ ε n x ω with
  | none => none
  | some t1 =>
    match fpT (trialS tri x t1 (B t1 ω)) (n - t1) (shiftω t1 ω) with
    | none => none
    | some e => some ((t1, B t1 ω), (e, B e (shiftω t1 ω)))

theorem trialD_eq_some {θ : ℤ → ℤ → ℝ} {ε : ℝ} {tri : ℤ × ℤ → ℤ × ℤ × ℝ} {n : ℕ} {x : ℤ × ℤ} {ω : ℕ → ℕ}
    {t1 b1 e b2 : ℕ} : trialD θ ε tri n x ω = some ((t1, b1), (e, b2)) ↔ firstBlackT θ ε n x ω = some t1 ∧ B t1 ω = b1 ∧
      fpT (trialS tri x t1 b1) (n - t1) (shiftω t1 ω) = some e ∧ B e (shiftω t1 ω) = b2 := by
  unfold trialD
  rcases h1 : firstBlackT θ ε n x ω with _ | t1'
  · simp
  · simp only [Option.some.injEq]
    rcases h2 : fpT (trialS tri x t1' (B t1' ω)) (n - t1') (shiftω t1' ω) with _ | e'
    · simp only [reduceCtorEq, false_iff]
      rintro ⟨rfl, rfl, h3, -⟩
      rw [h2] at h3; cases h3
    · simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩; refine ⟨rfl, rfl, h2, rfl⟩
      · rintro ⟨rfl, rfl, h3, rfl⟩
        rw [h2] at h3; cases h3
        refine ⟨⟨rfl, rfl⟩, rfl, rfl⟩

theorem trialD_local {θ : ℤ → ℤ → ℝ} {ε : ℝ} {tri : ℤ × ℤ → ℤ × ℤ × ℝ} {n : ℕ} {x : ℤ × ℤ}
    (d : (ℕ × ℕ) × (ℕ × ℕ)) (ω ω' : ℕ → ℕ) (h : ∀ t < d.1.1 + d.2.1, ω t = ω' t)
    (hd : trialD θ ε tri n x ω = some d) : trialD θ ε tri n x ω' = some d := by
  obtain ⟨⟨t1, b1⟩, ⟨e, b2⟩⟩ := d
  obtain ⟨h1, h2, h3, h4⟩ := trialD_eq_some.mp hd
  simp only at h
  have hsh : ∀ k < e, shiftω t1 ω k = shiftω t1 ω' k := fun k hk => h (t1 + k) (by omega)
  refine trialD_eq_some.mpr ⟨firstBlackT_stop (fun k hk => h k (by omega)) h1, ?_, fpT_stop hsh h3, ?_⟩
  · rw [← h2]; refine (B_congr fun k hk => h k (by omega)).symm
  · rw [← h4]; refine (B_congr hsh).symm

/-- `λ^k` on finished chains, `0` on unfinished ones. -/
noncomputable def gL (lam : ENNReal) : Option ℕ → ENNReal
  | none => 0
  | some k => lam ^ k

open Classical in
/-- One unfolding of the chain's moment along the first trial's data. -/
theorem gL_chainS_succ (θ : ℤ → ℤ → ℝ) (ε : ℝ) (tri : ℤ × ℤ → ℤ × ℤ × ℝ) (lam : ENNReal) (R n : ℕ) (x : ℤ × ℤ)
    (ω : ℕ → ℕ) : gL lam (chainS θ ε tri (R + 1) n x ω) =
      ∑' d : (ℕ × ℕ) × (ℕ × ℕ), if trialD θ ε tri n x ω = some d then
        (if |θ (x.1 + d.1.1 + d.2.1) (x.2 + d.1.2 + d.2.2)| ≤ ε then 1 else lam) *
          gL lam (chainS θ ε tri R (n - d.1.1 - d.2.1) (x.1 + d.1.1 + d.2.1, x.2 + d.1.2 + d.2.2)
            (shiftω (d.1.1 + d.2.1) ω)) else 0 := by
  rcases hD : trialD θ ε tri n x ω with _ | ⟨⟨t1, b1⟩, ⟨e, b2⟩⟩
  · have hz : chainS θ ε tri (R + 1) n x ω = none := by
      simp only [chainS]
      rcases h1 : firstBlackT θ ε n x ω with _ | t1
      · rfl
      · simp only
        rcases h2 : fpT ((tri (x.1 + t1, x.2 + B t1 ω)).2.1 - (x.2 + B t1 ω)).toNat (n - t1) (shiftω t1 ω) with _ | e
        · rfl
        · exfalso
          have := trialD_eq_some (tri := tri) (b1 := B t1 ω) (b2 := B e (shiftω t1 ω)) |>.mpr ⟨h1, rfl, h2, rfl⟩
          rw [hD] at this; cases this
    rw [hz]; simp [gL]
  · obtain ⟨h1, h2, h3, h4⟩ := trialD_eq_some.mp hD
    rw [tsum_eq_single ((t1, b1), (e, b2)) fun d hd => by rw [if_neg fun h => hd (Option.some.inj h).symm], if_pos rfl]
    simp only [chainS, h1]
    subst h2 h4
    simp only [show ((tri (x.1 + t1, x.2 + B t1 ω)).2.1 - (x.2 + B t1 ω)).toNat = trialS tri x t1 (B t1 ω) from rfl, h3]
    rcases chainS θ ε tri R (n - t1 - e) (x.1 + t1 + e, x.2 + B t1 ω + B e (shiftω t1 ω)) (shiftω (t1 + e) ω) with _ | k
    · simp [gL]
    · simp only [Option.map_some, gL, pow_add]
      split_ifs <;> simp [mul_comm]

/-- The first black renewal point's data `(t₁, B_{t₁})`. -/
noncomputable def blackD (θ : ℤ → ℤ → ℝ) (ε : ℝ) (n : ℕ) (x : ℤ × ℤ) (ω : ℕ → ℕ) : Option (ℕ × ℕ) :=
  (firstBlackT θ ε n x ω).map fun t1 => (t1, B t1 ω)

theorem blackD_eq_some {θ : ℤ → ℤ → ℝ} {ε : ℝ} {n : ℕ} {x : ℤ × ℤ} {ω : ℕ → ℕ} {a : ℕ × ℕ} :
    blackD θ ε n x ω = some a ↔ firstBlackT θ ε n x ω = some a.1 ∧ B a.1 ω = a.2 := by
  obtain ⟨t1, b1⟩ := a
  unfold blackD
  rcases h : firstBlackT θ ε n x ω with _ | t
  · simp
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; refine ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; refine ⟨rfl, rfl⟩

open Classical in
/-- **The first trial's weight has mean `≤ λ + (1−λ)/2`.** -/
theorem tsum_trialD_weight_le (θ : ℤ → ℤ → ℝ) (ε : ℝ) (tri : ℤ × ℤ → ℤ × ℤ × ℝ) {lam : ENNReal} (hlam : lam ≤ 1)
    (hhalf : ∀ y : ℤ × ℤ, 1 ≤ y.1 → |θ y.1 y.2| ≤ ε →
      ∑' p : ℕ × ℕ, (if |θ (y.1 + p.1) (y.2 + p.2)| ≤ ε then P (FP ((tri y).2.1 - y.2).toNat p.1 p.2) else 0) ≤ 1 / 2)
    (n : ℕ) (x : ℤ × ℤ) (hx : 1 ≤ x.1) :
    ∑' d : (ℕ × ℕ) × (ℕ × ℕ), (if |θ (x.1 + d.1.1 + d.2.1) (x.2 + d.1.2 + d.2.2)| ≤ ε then 1 else lam) *
      P {ω | trialD θ ε tri n x ω = some d} ≤ lam + (1 - lam) * (1 / 2) := by
  set c := lam + (1 - lam) * (1 / 2) with hc
  set F : (ℕ × ℕ) × (ℕ × ℕ) → ENNReal := fun d => if |θ (x.1 + d.1.1 + d.2.1) (x.2 + d.1.2 + d.2.2)| ≤ ε then 1 else lam
  set H : ℕ × ℕ → (ℕ → ℕ) → ENNReal := fun a ω' => ∑' p : ℕ × ℕ,
    if fpT (trialS tri x a.1 a.2) (n - a.1) ω' = some p.1 ∧ B p.1 ω' = p.2 then
      (if |θ ((x.1 + a.1 : ℤ) + p.1) ((x.2 + a.2 : ℤ) + p.2)| ≤ ε then 1 else lam) else 0 with hH
  have hmT : ∀ d, MeasurableSet {ω | trialD θ ε tri n x ω = some d} := fun d =>
    measurableSet_of_local (k := d.1.1 + d.2.1) fun ω ω' h hω => trialD_local d ω ω' h hω
  have hmB : ∀ a, MeasurableSet {ω | blackD θ ε n x ω = some a} := fun a =>
    measurableSet_of_local (k := a.1) fun ω ω' h hω => by
      obtain ⟨h1, h2⟩ := blackD_eq_some.mp hω
      refine blackD_eq_some.mpr ⟨firstBlackT_stop h h1, ?_⟩
      rw [← h2]; refine (B_congr h).symm
  -- step 1: the sum is an integral
  have hstep1 : ∑' d, F d * P {ω | trialD θ ε tri n x ω = some d} =
      ∫⁻ ω, (∑' d, if trialD θ ε tri n x ω = some d then F d else 0) ∂P := by
    have hind : ∀ d, (fun ω => if trialD θ ε tri n x ω = some d then F d else 0) =
        {ω | trialD θ ε tri n x ω = some d}.indicator (fun _ => F d) := by
      intro d; funext ω; simp only [Set.indicator, Set.mem_ofPred_eq]
    rw [lintegral_tsum fun d => by rw [hind d]; refine (measurable_const.indicator (hmT d)).aemeasurable]
    refine tsum_congr fun d => ?_
    rw [hind d, lintegral_indicator_const (hmT d)]
  -- step 2: pointwise regrouping along the black point
  have hstep2 : ∀ ω, (∑' d, if trialD θ ε tri n x ω = some d then F d else 0) =
      ∑' a : ℕ × ℕ, if blackD θ ε n x ω = some a then 1 * H a (shiftω a.1 ω) else 0 := by
    intro ω
    refine (ENNReal.tsum_prod (f := fun a p => if trialD θ ε tri n x ω = some (a, p) then F (a, p) else 0)).trans ?_
    refine tsum_congr fun a => ?_
    obtain ⟨t1, b1⟩ := a
    by_cases hb : blackD θ ε n x ω = some (t1, b1)
    · obtain ⟨h1, h2⟩ := blackD_eq_some.mp hb
      rw [if_pos hb, one_mul]
      refine tsum_congr fun p => ?_
      obtain ⟨e, b2⟩ := p
      have hiff : trialD θ ε tri n x ω = some ((t1, b1), (e, b2)) ↔
          fpT (trialS tri x t1 b1) (n - t1) (shiftω t1 ω) = some e ∧ B e (shiftω t1 ω) = b2 := by
        rw [trialD_eq_some]
        constructor
        · rintro ⟨-, -, h3, h4⟩; refine ⟨h3, h4⟩
        · rintro ⟨h3, h4⟩; refine ⟨h1, h2, h3, h4⟩
      by_cases ht : trialD θ ε tri n x ω = some ((t1, b1), (e, b2))
      · rw [if_pos ht, if_pos (hiff.mp ht)]
      · rw [if_neg ht, if_neg (fun h => ht (hiff.mpr h))]
    · rw [if_neg hb]
      refine ENNReal.tsum_eq_zero.mpr fun p => if_neg fun ht => hb ?_
      obtain ⟨e, b2⟩ := p
      obtain ⟨h1, h2, -, -⟩ := trialD_eq_some.mp ht
      refine blackD_eq_some.mpr ⟨h1, h2⟩
  -- step 3: strong Markov at the black point
  have hstep3 : ∫⁻ ω, (∑' a : ℕ × ℕ, if blackD θ ε n x ω = some a then 1 * H a (shiftω a.1 ω) else 0) ∂P =
      ∑' a, 1 * P {ω | blackD θ ε n x ω = some a} * ∫⁻ ω, H a ω ∂P := by
    refine lintegral_local_markov (blackD θ ε n x) (fun a => a.1) (fun a => n - a.1) (fun _ => 1) H ?_ ?_
    · intro a ω ω' h hω
      obtain ⟨h1, h2⟩ := blackD_eq_some.mp hω
      refine blackD_eq_some.mpr ⟨firstBlackT_stop h h1, ?_⟩
      rw [← h2]; refine (B_congr h).symm
    · intro a ω ω' h
      simp only [hH]
      refine tsum_congr fun p => ?_
      rw [fpT_congr _ _ h]
      by_cases hf : fpT (trialS tri x a.1 a.2) (n - a.1) ω' = some p.1
      · have hlt := (fpT_eq_some_iff.mp hf).1
        rw [B_congr fun k hk => h k (by omega)]
      · simp only [hf, false_and, if_false]
  -- step 4: each black point gives `∫ H ≤ c`
  have hstep4 : ∀ a, 1 * P {ω | blackD θ ε n x ω = some a} * ∫⁻ ω, H a ω ∂P ≤ P {ω | blackD θ ε n x ω = some a} * c := by
    intro a
    rw [one_mul]
    by_cases hP : P {ω | blackD θ ε n x ω = some a} = 0
    · rw [hP, zero_mul, zero_mul]
    · obtain ⟨ω0, hω0⟩ := nonempty_of_measure_ne_zero hP
      obtain ⟨h1, h2⟩ := blackD_eq_some.mp hω0
      have hblack := (firstBlackT_eq_some_iff.mp h1).2.1.2
      rw [h2] at hblack
      gcongr
      refine lintegral_exit_moment θ ε (x.1 + a.1, x.2 + a.2) _ _ hlam
        (hhalf (x.1 + a.1, x.2 + a.2) (by simp only; omega) hblack)
  -- step 5: the black-point events are disjoint
  have hstep5 : ∑' a, P {ω | blackD θ ε n x ω = some a} ≤ 1 := by
    rw [← measure_iUnion (fun a a' haa' => Set.disjoint_left.mpr fun ω h1 h2 => haa' ?_) hmB]
    · refine prob_le_one
    · simp only [Set.mem_ofPred_eq] at h1 h2
      rw [h1] at h2; refine Option.some.inj h2
  calc ∑' d, F d * P {ω | trialD θ ε tri n x ω = some d}
      = ∑' a, 1 * P {ω | blackD θ ε n x ω = some a} * ∫⁻ ω, H a ω ∂P := by
        rw [hstep1, ← hstep3]; refine lintegral_congr fun ω => hstep2 ω
    _ ≤ ∑' a, P {ω | blackD θ ε n x ω = some a} * c := ENNReal.tsum_le_tsum hstep4
    _ = (∑' a, P {ω | blackD θ ε n x ω = some a}) * c := ENNReal.tsum_mul_right
    _ ≤ 1 * c := by gcongr
    _ = c := one_mul c

open Classical in
/-- **Lemma 7.9's moment bound.** If first passage from each black point `y` (`1 ≤ y.1`) over the top of `tri y` lands black with mass
`≤ 1/2`, then `R` trials from `x` (`1 ≤ x.1`), finished within `n` steps, satisfy `E[λ^{#white landings}; finished] ≤ (λ + (1−λ)/2)^R`. -/
theorem lintegral_gL_chainS (θ : ℤ → ℤ → ℝ) (ε : ℝ) (tri : ℤ × ℤ → ℤ × ℤ × ℝ) {lam : ENNReal} (hlam : lam ≤ 1)
    (hhalf : ∀ y : ℤ × ℤ, 1 ≤ y.1 → |θ y.1 y.2| ≤ ε →
      ∑' p : ℕ × ℕ, (if |θ (y.1 + p.1) (y.2 + p.2)| ≤ ε then P (FP ((tri y).2.1 - y.2).toNat p.1 p.2) else 0) ≤ 1 / 2) :
    ∀ (R n : ℕ) (x : ℤ × ℤ), 1 ≤ x.1 →
      ∫⁻ ω, gL lam (chainS θ ε tri R n x ω) ∂P ≤ (lam + (1 - lam) * (1 / 2)) ^ R := by
  intro R
  induction R with
  | zero => intro n x _; simp [chainS, gL]
  | succ R ih =>
    intro n x hx
    calc ∫⁻ ω, gL lam (chainS θ ε tri (R + 1) n x ω) ∂P
        = ∑' d : (ℕ × ℕ) × (ℕ × ℕ), (if |θ (x.1 + d.1.1 + d.2.1) (x.2 + d.1.2 + d.2.2)| ≤ ε then 1 else lam) *
            P {ω | trialD θ ε tri n x ω = some d} *
            ∫⁻ ω, gL lam (chainS θ ε tri R (n - d.1.1 - d.2.1) (x.1 + d.1.1 + d.2.1, x.2 + d.1.2 + d.2.2) ω) ∂P := by
          rw [lintegral_congr fun ω => gL_chainS_succ θ ε tri lam R n x ω]
          refine lintegral_local_markov (trialD θ ε tri n x) (fun d => d.1.1 + d.2.1) (fun d => n - d.1.1 - d.2.1)
            (fun d => if |θ (x.1 + d.1.1 + d.2.1) (x.2 + d.1.2 + d.2.2)| ≤ ε then 1 else lam)
            (fun d ω => gL lam (chainS θ ε tri R (n - d.1.1 - d.2.1) (x.1 + d.1.1 + d.2.1, x.2 + d.1.2 + d.2.2) ω))
            (fun d ω ω' h hω => trialD_local d ω ω' h hω) fun d ω ω' h => ?_
          rw [chainS_congr θ ε tri R _ _ h]
      _ ≤ ∑' d : (ℕ × ℕ) × (ℕ × ℕ), (if |θ (x.1 + d.1.1 + d.2.1) (x.2 + d.1.2 + d.2.2)| ≤ ε then 1 else lam) *
            P {ω | trialD θ ε tri n x ω = some d} * (lam + (1 - lam) * (1 / 2)) ^ R :=
          ENNReal.tsum_le_tsum fun d => by gcongr; refine ih _ _ (by simp only; omega)
      _ = (∑' d : (ℕ × ℕ) × (ℕ × ℕ), (if |θ (x.1 + d.1.1 + d.2.1) (x.2 + d.1.2 + d.2.2)| ≤ ε then 1 else lam) *
            P {ω | trialD θ ε tri n x ω = some d}) * (lam + (1 - lam) * (1 / 2)) ^ R := ENNReal.tsum_mul_right
      _ ≤ (lam + (1 - lam) * (1 / 2)) * (lam + (1 - lam) * (1 / 2)) ^ R := by
          gcongr; refine tsum_trialD_weight_le θ ε tri hlam hhalf n x hx
      _ = (lam + (1 - lam) * (1 / 2)) ^ (R + 1) := (pow_succ' _ _).symm

/-! ## Lemma 7.9, tail form (`SESSION 522`) -/

theorem half_add_half_mul_half : ((1 : ENNReal) / 2 + (1 - 1 / 2) * (1 / 2)) = ENNReal.ofReal (3 / 4) := by
  rw [one_div, ENNReal.one_sub_inv_two, ← ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.mul_ne_top (by simp) (by simp)⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (by simp) (ENNReal.mul_ne_top (by simp) (by simp)), ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- `hhalf` from Tao's triangle family: if each black `y` (`1 ≤ y.1`) gets a member `tri y ∈ BlackTris θ ε R` containing it, with `R ≥ R₀`,
first passage over the top of `tri y` lands black with mass `≤ 1/2`. -/
theorem hhalf_of_blackTris : ∃ R0 : ℕ, ∀ R, R0 ≤ R → ∀ (θ : ℤ → ℤ → ℝ) (ε : ℝ) (tri : ℤ × ℤ → ℤ × ℤ × ℝ),
    (∀ y : ℤ × ℤ, 1 ≤ y.1 → |θ y.1 y.2| ≤ ε → tri y ∈ BlackTris θ ε R ∧ InTri (tri y).1 (tri y).2.1 (tri y).2.2 ε y) →
    ∀ y : ℤ × ℤ, 1 ≤ y.1 → |θ y.1 y.2| ≤ ε →
      ∑' p : ℕ × ℕ, (if |θ (y.1 + p.1) (y.2 + p.2)| ≤ ε then P (FP ((tri y).2.1 - y.2).toNat p.1 p.2) else 0) ≤ 1 / 2 := by
  obtain ⟨R0, hR0⟩ := exit_black_le_half
  refine ⟨R0, fun R hR θ ε tri htri y hy hb => ?_⟩
  obtain ⟨hmem, hin⟩ := htri y hy hb
  have hls : y.2 ≤ (tri y).2.1 := hin.2.1
  refine hR0 R hR θ ε (tri y) hmem y.1 y.2 hin hy _ (by omega)

/-- **Lemma 7.9, tail form.** Under `hhalf`, `P(R trials finish within n steps with ≤ K₀ white landings) ≤ 2^{K₀}·(3/4)^R`. -/
theorem P_chainS_few_white (θ : ℤ → ℤ → ℝ) (ε : ℝ) (tri : ℤ × ℤ → ℤ × ℤ × ℝ)
    (hhalf : ∀ y : ℤ × ℤ, 1 ≤ y.1 → |θ y.1 y.2| ≤ ε →
      ∑' p : ℕ × ℕ, (if |θ (y.1 + p.1) (y.2 + p.2)| ≤ ε then P (FP ((tri y).2.1 - y.2).toNat p.1 p.2) else 0) ≤ 1 / 2)
    (R n : ℕ) (x : ℤ × ℤ) (hx : 1 ≤ x.1) (K0 : ℕ) :
    P {ω | ∃ k ≤ K0, chainS θ ε tri R n x ω = some k} ≤ 2 ^ K0 * ENNReal.ofReal (3 / 4) ^ R := by
  have hE : MeasurableSet {ω | ∃ k ≤ K0, chainS θ ε tri R n x ω = some k} :=
    measurableSet_of_local (k := n) fun ω ω' h hω => by
      obtain ⟨k, hk, hc⟩ := hω
      refine ⟨k, hk, ?_⟩
      rw [← chainS_congr θ ε tri R n x h]; refine hc
  have hpt : ∀ ω, {ω | ∃ k ≤ K0, chainS θ ε tri R n x ω = some k}.indicator 1 ω ≤
      2 ^ K0 * gL (1 / 2) (chainS θ ε tri R n x ω) := by
    intro ω
    by_cases h : ω ∈ {ω | ∃ k ≤ K0, chainS θ ε tri R n x ω = some k}
    · rw [Set.indicator_of_mem h]
      obtain ⟨k, hk, hc⟩ := h
      rw [hc]
      simp only [Pi.one_apply, gL, one_div]
      calc (1 : ENNReal) = 2 ^ k * 2⁻¹ ^ k := by
            rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
        _ ≤ 2 ^ K0 * 2⁻¹ ^ k := by gcongr; refine one_le_two
    · rw [Set.indicator_of_notMem h]; refine zero_le
  calc P {ω | ∃ k ≤ K0, chainS θ ε tri R n x ω = some k}
      = ∫⁻ ω, {ω | ∃ k ≤ K0, chainS θ ε tri R n x ω = some k}.indicator 1 ω ∂P := (lintegral_indicator_one hE).symm
    _ ≤ ∫⁻ ω, 2 ^ K0 * gL (1 / 2) (chainS θ ε tri R n x ω) ∂P := lintegral_mono hpt
    _ = 2 ^ K0 * ∫⁻ ω, gL (1 / 2) (chainS θ ε tri R n x ω) ∂P := lintegral_const_mul' _ _ (by simp)
    _ ≤ 2 ^ K0 * ENNReal.ofReal (3 / 4) ^ R := by
        gcongr
        rw [← half_add_half_mul_half]
        refine lintegral_gL_chainS θ ε tri (by norm_num) hhalf R n x hx

/-! ## White landings are white renewal steps (`SESSION 523`) -/

theorem B_shift (a t : ℕ) (ω : ℕ → ℕ) : B (a + t) ω = B a ω + B t (shiftω a ω) := by
  simp only [B, shiftω]; rw [Finset.sum_range_add]

open Classical in
/-- White renewal points of `θ` visited in the first `n` steps from `x`: steps `i < n` with `b_i = 3` landing on `(x.1 + i + 1, x.2 + B_{i+1})`
with `ε < |θ|`. -/
noncomputable def cntW (θ : ℤ → ℤ → ℝ) (ε : ℝ) (n : ℕ) (x : ℤ × ℤ) (ω : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, if ω i = 3 ∧ ε < |θ (x.1 + (i + 1 : ℕ)) (x.2 + B (i + 1) ω)| then 1 else 0

theorem cntW_add (θ : ℤ → ℤ → ℝ) (ε : ℝ) (a n : ℕ) (x : ℤ × ℤ) (ω : ℕ → ℕ) :
    cntW θ ε (a + n) x ω = cntW θ ε a x ω + cntW θ ε n (x.1 + a, x.2 + B a ω) (shiftω a ω) := by
  unfold cntW
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hB : B (a + i + 1) ω = B a ω + B (i + 1) (shiftω a ω) := by rw [add_assoc, B_shift]
  have hω : ω (a + i) = shiftω a ω i := rfl
  rw [hω, show a + i + 1 = a + (i + 1) by ring, ← add_assoc, hB]
  push_cast
  ring_nf

theorem cntW_last (θ : ℤ → ℤ → ℝ) (ε : ℝ) {τ : ℕ} (x : ℤ × ℤ) (ω : ℕ → ℕ) (hτ : 1 ≤ τ) (h3 : ω (τ - 1) = 3)
    (hw : ε < |θ (x.1 + τ) (x.2 + B τ ω)|) : 1 ≤ cntW θ ε τ x ω := by
  unfold cntW
  have hmem : τ - 1 ∈ range τ := Finset.mem_range.mpr (by omega)
  have hτ' : τ - 1 + 1 = τ := by omega
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => if ω i = 3 ∧ ε < |θ (x.1 + (i + 1 : ℕ)) (x.2 + B (i + 1) ω)|
    then 1 else 0) (fun i _ => Nat.zero_le _) hmem)
  simp only [hτ']
  rw [if_pos ⟨h3, hw⟩]

/-- **White landings are white renewal points.** A finished chain's count is at most `cntW` over its horizon. -/
theorem chainS_le_cntW (θ : ℤ → ℤ → ℝ) (ε : ℝ) (tri : ℤ × ℤ → ℤ × ℤ × ℝ) :
    ∀ (R n : ℕ) (x : ℤ × ℤ) (ω : ℕ → ℕ) (k : ℕ), chainS θ ε tri R n x ω = some k → k ≤ cntW θ ε n x ω
  | 0, _, _, _, k, h => by simp only [chainS, Option.some.injEq] at h; omega
  | R + 1, n, x, ω, k, h => by
    classical
    rcases hD : trialD θ ε tri n x ω with _ | ⟨⟨t1, b1⟩, ⟨e, b2⟩⟩
    · have := gL_chainS_succ θ ε tri 1 R n x ω
      rw [h] at this
      simp only [gL, one_pow, hD, reduceCtorEq, if_false, tsum_zero] at this
      refine absurd this one_ne_zero
    · obtain ⟨h1, h2, h3, h4⟩ := trialD_eq_some.mp hD
      have ht1 := (firstBlackT_eq_some_iff.mp h1).1
      obtain ⟨he, hFP⟩ := fpT_eq_some_iff.mp h3
      have he1 : 1 ≤ e := hFP.1
      have he3 : shiftω t1 ω (e - 1) = 3 := hFP.2.1
      simp only [chainS, h1] at h
      simp only [show ((tri (x.1 + t1, x.2 + B t1 ω)).2.1 - (x.2 + B t1 ω)).toNat = trialS tri x t1 (B t1 ω) by rw [h2]; rfl,
        h2 ▸ h3] at h
      rcases hrest : chainS θ ε tri R (n - t1 - e) (x.1 + t1 + e, x.2 + B t1 ω + B e (shiftω t1 ω)) (shiftω (t1 + e) ω)
        with _ | k'
      · rw [hrest] at h; cases h
      · rw [hrest] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have ih := chainS_le_cntW θ ε tri R _ _ _ k' hrest
        have hBτ : B (t1 + e) ω = B t1 ω + B e (shiftω t1 ω) := B_shift t1 e ω
        have hsplit := cntW_add θ ε (t1 + e) (n - t1 - e) x ω
        rw [show t1 + e + (n - t1 - e) = n by omega, hBτ] at hsplit
        have hz : ((x.1 + ((t1 + e : ℕ) : ℤ), x.2 + ((B t1 ω + B e (shiftω t1 ω) : ℕ) : ℤ)) : ℤ × ℤ) =
            (x.1 + t1 + e, x.2 + B t1 ω + B e (shiftω t1 ω)) := by push_cast; ring_nf
        rw [hz] at hsplit
        rw [← h, hsplit]
        split_ifs with hb
        · omega
        · have hl := cntW_last θ ε x ω (τ := t1 + e) (by omega)
            (by rw [show t1 + e - 1 = t1 + (e - 1) by omega]; refine he3)
            (by rw [hBτ]; push_cast; push Not at hb; simpa only [add_assoc] using hb)
          omega

/-- `wcount` in θ-coordinates: with `φ(a, b) = θ(a + 1, b + 3)`, `wcount` counts the white renewal points `cntW`. -/
theorem wcount_eq_cntW (θ φ : ℤ → ℤ → ℝ) (hφ : ∀ a b, φ a b = θ (a + 1) (b + 3)) (ε : ℝ) :
    ∀ (K : ℕ) (j l : ℤ) (ω : ℕ → ℕ), wcount ε φ K j l (R K ω) = cntW θ ε K (j, l) ω
  | 0, _, _, _ => by simp [wcount, cntW]
  | K + 1, j, l, ω => by
    have hR0 : R (K + 1) ω 0 = ω 0 := rfl
    have hRt : Fin.tail (R (K + 1) ω) = R K (shiftω 1 ω) := by
      funext t; simp [Fin.tail, R, shiftω, add_comm]
    rw [wcount, hR0, hRt, wcount_eq_cntW θ φ hφ ε K,
      show cntW θ ε (K + 1) (j, l) ω = cntW θ ε (1 + K) (j, l) ω by rw [add_comm], cntW_add θ ε 1 K]
    congr 1
    · simp only [cntW, Finset.sum_range_one, B, Finset.sum_range_one, zero_add, hφ]
      by_cases h : ω 0 = 3
      · simp only [h, true_and]; push_cast; ring_nf
      · simp [h]

/-- **Few white renewal steps force an unfinished chain or a rare event.** With `φ(a, b) = θ(a+1, b+3)` and `hhalf`,
`P(wcount_n ≤ K₀) ≤ P(chainS R n (j,l) = none) + 2^{K₀}·(3/4)^R` for `1 ≤ j`. -/
theorem P_wcount_le_chain (θ φ : ℤ → ℤ → ℝ) (hφ : ∀ a b, φ a b = θ (a + 1) (b + 3)) (ε : ℝ) (tri : ℤ × ℤ → ℤ × ℤ × ℝ)
    (hhalf : ∀ y : ℤ × ℤ, 1 ≤ y.1 → |θ y.1 y.2| ≤ ε →
      ∑' p : ℕ × ℕ, (if |θ (y.1 + p.1) (y.2 + p.2)| ≤ ε then P (FP ((tri y).2.1 - y.2).toNat p.1 p.2) else 0) ≤ 1 / 2)
    (Rt n : ℕ) (j l : ℤ) (hj : 1 ≤ j) (K0 : ℕ) :
    P {ω | wcount ε φ n j l (R n ω) ≤ K0} ≤
      P {ω | chainS θ ε tri Rt n (j, l) ω = none} + 2 ^ K0 * ENNReal.ofReal (3 / 4) ^ Rt := by
  have hsub : {ω | wcount ε φ n j l (R n ω) ≤ K0} ⊆
      {ω | chainS θ ε tri Rt n (j, l) ω = none} ∪ {ω | ∃ k ≤ K0, chainS θ ε tri Rt n (j, l) ω = some k} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rcases hc : chainS θ ε tri Rt n (j, l) ω with _ | k
    · left; refine hc
    · right; refine ⟨k, le_trans (chainS_le_cntW θ ε tri Rt n (j, l) ω k hc) (by rw [← wcount_eq_cntW θ φ hφ ε]; refine hω), hc⟩
  calc P {ω | wcount ε φ n j l (R n ω) ≤ K0}
      ≤ P ({ω | chainS θ ε tri Rt n (j, l) ω = none} ∪ {ω | ∃ k ≤ K0, chainS θ ε tri Rt n (j, l) ω = some k}) :=
        measure_mono hsub
    _ ≤ P {ω | chainS θ ε tri Rt n (j, l) ω = none} + P {ω | ∃ k ≤ K0, chainS θ ε tri Rt n (j, l) ω = some k} :=
        measure_union_le _ _
    _ ≤ _ := by gcongr; refine P_chainS_few_white θ ε tri hhalf Rt n (j, l) hj K0

/-! ## Deterministic trial speed (`SESSION 524`) -/

/-- Renewals arrive at least every `G` steps before time `W`. -/
def Gaps (G W : ℕ) (ω : ℕ → ℕ) : Prop := ∀ u, u + G ≤ W → ∃ t, u ≤ t ∧ t < u + G ∧ ω t = 3

theorem B_ge_two_mul {ω : ℕ → ℕ} (hω : ω ∈ G2) (c : ℕ) : 2 * c ≤ B c ω := by
  have := B_add_le hω 0 c; simpa [B] using this

/-- **Exit is fast.** On `G2`, with renewals every `G` steps, first passage over `L` happens at a time `e ≤ L/2 + 1 + G`. -/
theorem fpT_fast {L G n : ℕ} {ω : ℕ → ℕ} (hω : ω ∈ G2) (hgap : Gaps G n ω) (hn : L / 2 + 1 + G < n) :
    ∃ e, e ≤ L / 2 + 1 + G ∧ fpT L n ω = some e := by
  classical
  obtain ⟨t, ht1, ht2, ht3⟩ := hgap (L / 2 + 1) (by omega)
  have hex : ∃ i, 1 ≤ i ∧ ω (i - 1) = 3 ∧ L < B i ω := ⟨t + 1, by omega, by simpa using ht3, by
    have := B_ge_two_mul hω (t + 1); omega⟩
  set i0 := Nat.find hex with hi0
  obtain ⟨hi1, hi3, hiL⟩ := Nat.find_spec hex
  have hle : i0 ≤ t + 1 := Nat.find_min' hex ⟨by omega, by simpa using ht3, by have := B_ge_two_mul hω (t + 1); omega⟩
  have hFP : ω ∈ FP L i0 (B i0 ω) := ⟨hi1, hi3, rfl, hiL, fun i h1 h2 h3 => by
    by_contra hc; push Not at hc
    refine Nat.find_min hex h2 ⟨h1, h3, hc⟩⟩
  refine ⟨i0, by omega, fpT_eq_some_iff.mpr ⟨by omega, hFP⟩⟩

theorem cntW_mono (θ : ℤ → ℤ → ℝ) (ε : ℝ) {a b : ℕ} (hab : a ≤ b) (x : ℤ × ℤ) (ω : ℕ → ℕ) :
    cntW θ ε a x ω ≤ cntW θ ε b x ω := by
  unfold cntW
  refine Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hab)

open Classical in
/-- If renewal times `1 ≤ t ≤ W` are all white, `cntW W` counts each of them. -/
theorem cntW_ge_card (θ : ℤ → ℤ → ℝ) (ε : ℝ) (W : ℕ) (x : ℤ × ℤ) (ω : ℕ → ℕ)
    (hw : ∀ t, 1 ≤ t → t ≤ W → ω (t - 1) = 3 → ε < |θ (x.1 + t) (x.2 + B t ω)|) :
    ((range W).filter fun i => ω i = 3).card ≤ cntW θ ε W x ω := by
  unfold cntW
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  by_cases h : ω i = 3
  · rw [if_pos h, if_pos ⟨h, hw (i + 1) (by omega) (by omega) (by simpa using h)⟩]
  · rw [if_neg h]; refine Nat.zero_le _

open Classical in
/-- With renewals every `G` steps, `[0, kG)` holds at least `k` renewal steps. -/
theorem card_renewals_ge (G : ℕ) (ω : ℕ → ℕ) : ∀ k W, k * G ≤ W → Gaps G W ω →
    k ≤ ((range (k * G)).filter fun i => ω i = 3).card
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, W, hW, hgap => by
    have ih := card_renewals_ge G ω k W (by nlinarith) hgap
    obtain ⟨t, ht1, ht2, ht3⟩ := hgap (k * G) (by nlinarith)
    have hsub : insert t ((range (k * G)).filter fun i => ω i = 3) ⊆ (range ((k + 1) * G)).filter fun i => ω i = 3 := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), ht3⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp h1; nlinarith), h2⟩
    have hnot : t ∉ (range (k * G)).filter fun i => ω i = 3 := fun h => by
      have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at this
    omega

/-- **A black renewal point comes soon.** With at most `K₀` white renewal points in `[1, (K₀+1)G]` and renewals every `G` steps,
the first black renewal time is `≤ (K₀+1)G`. -/
theorem firstBlackT_fast (θ : ℤ → ℤ → ℝ) (ε : ℝ) {K0 G n : ℕ} (x : ℤ × ℤ) {ω : ℕ → ℕ}
    (hgap : Gaps G ((K0 + 1) * G) ω) (hw : cntW θ ε ((K0 + 1) * G) x ω ≤ K0) (hn : (K0 + 1) * G < n) :
    ∃ t1, t1 ≤ (K0 + 1) * G ∧ firstBlackT θ ε n x ω = some t1 := by
  classical
  have hex : ∃ t, t < n ∧ (t = 0 ∨ ω (t - 1) = 3) ∧ |θ (x.1 + t) (x.2 + B t ω)| ≤ ε := by
    by_contra hno
    push Not at hno
    have hall : ∀ t, 1 ≤ t → t ≤ (K0 + 1) * G → ω (t - 1) = 3 → ε < |θ (x.1 + t) (x.2 + B t ω)| :=
      fun t h1 h2 h3 => hno t (by omega) (Or.inr h3)
    have h1 := cntW_ge_card θ ε _ x ω hall
    have h2 := card_renewals_ge G ω (K0 + 1) _ le_rfl hgap
    omega
  have hmin : Nat.find hex ≤ (K0 + 1) * G := by
    by_contra hc
    push Not at hc
    have hall : ∀ t, 1 ≤ t → t ≤ (K0 + 1) * G → ω (t - 1) = 3 → ε < |θ (x.1 + t) (x.2 + B t ω)| := by
      intro t h1 h2 h3
      by_contra hb; push Not at hb
      refine Nat.find_min hex (show t < Nat.find hex by omega) ⟨by omega, Or.inr h3, hb⟩
    have h1 := cntW_ge_card θ ε _ x ω hall
    have h2 := card_renewals_ge G ω (K0 + 1) _ le_rfl hgap
    omega
  refine ⟨Nat.find hex, hmin, ?_⟩
  unfold firstBlackT
  rw [dif_pos hex]

/-! ## The trial chain finishes: deterministic (7.68) (`SESSION 525`) -/

theorem shiftω_shiftω (a b : ℕ) (ω : ℕ → ℕ) : shiftω b (shiftω a ω) = shiftω (a + b) ω := by
  funext k; simp only [shiftω, add_assoc]

theorem G2_shift {ω : ℕ → ℕ} (hω : ω ∈ G2) (a : ℕ) : shiftω a ω ∈ G2 := fun j => hω (a + j)

theorem Gaps_shift {G W a : ℕ} {ω : ℕ → ℕ} (h : Gaps G W ω) : Gaps G (W - a) (shiftω a ω) := by
  intro u hu
  rcases Nat.eq_zero_or_pos G with hG | hG
  · obtain ⟨t, h1, h2, -⟩ := h 0 (by omega); omega
  obtain ⟨t, h1, h2, h3⟩ := h (a + u) (by omega)
  refine ⟨t - a, by omega, by omega, ?_⟩
  simp only [shiftω]; rw [show a + (t - a) = t by omega]; refine h3

theorem Gaps_mono {G W W' : ℕ} {ω : ℕ → ℕ} (h : Gaps G W ω) (hW : W' ≤ W) : Gaps G W' ω :=
  fun u hu => h u (by omega)

/-- **The trial chain finishes (deterministic (7.68)).** Fix block budgets `τ`, `s'` with `σ q = τ q + (K₀+1)G` and
`τ (q+1) = σ q + s' q / 2 + 1 + G`. Suppose `ω₀ ∈ G2`, renewals come every `G` steps before `n₀`, at most `K₀` white renewal points occur
before `n₀`, and every black point `x₀ + (t, B_t)` with `t ≤ σ q` has triangle level `< s' q`. Then a chain started at offset `u ≤ τ p`
finishes its `Rr` trials whenever `p + Rr ≤ Q` (the size bound is assumed for blocks `q < Q`) and `τ (p + Rr) < n₀`. -/
theorem chainS_finishes (θ : ℤ → ℤ → ℝ) (ε : ℝ) (tri : ℤ × ℤ → ℤ × ℤ × ℝ) {K0 G M n0 : ℕ} (hM : M = (K0 + 1) * G)
    (τ s' : ℕ → ℕ) (hτ : ∀ q, τ (q + 1) = τ q + M + s' q / 2 + 1 + G) (x0 : ℤ × ℤ) {ω0 : ℕ → ℕ} (hG2 : ω0 ∈ G2)
    (hgap : Gaps G n0 ω0) (hw : cntW θ ε n0 x0 ω0 ≤ K0)
    (Q : ℕ) (hsize : ∀ q t, q < Q → t ≤ τ q + M → |θ (x0.1 + t) (x0.2 + B t ω0)| ≤ ε →
      ((tri (x0.1 + t, x0.2 + B t ω0)).2.1 - (x0.2 + B t ω0)).toNat < s' q) :
    ∀ Rr p u, u ≤ τ p → p + Rr ≤ Q → τ (p + Rr) < n0 →
      chainS θ ε tri Rr (n0 - u) (x0.1 + u, x0.2 + B u ω0) (shiftω u ω0) ≠ none := by
  have hτmono : ∀ q k, τ q ≤ τ (q + k) := by
    intro q k; induction k with
    | zero => rfl
    | succ k ih => rw [← add_assoc, hτ]; omega
  intro Rr
  induction Rr with
  | zero => intro p u _ _ _; simp [chainS]
  | succ Rr ih =>
    intro p u hu hQ hn
    have hτp1 : τ (p + 1) ≤ τ (p + (Rr + 1)) := by
      have := hτmono (p + 1) Rr; rwa [show p + 1 + Rr = p + (Rr + 1) by ring] at this
    have hstep := hτ p
    set ω := shiftω u ω0 with hω
    set x : ℤ × ℤ := (x0.1 + u, x0.2 + B u ω0) with hx
    -- the black point
    have hgap1 : Gaps G ((K0 + 1) * G) ω := Gaps_mono (Gaps_shift (a := u) hgap) (by rw [← hM]; omega)
    have hw1 : cntW θ ε ((K0 + 1) * G) x ω ≤ K0 := by
      have hs := cntW_add θ ε u ((K0 + 1) * G) x0 ω0
      have hm := cntW_mono θ ε (show u + (K0 + 1) * G ≤ n0 by rw [← hM]; omega) x0 ω0
      rw [← hx, ← hω] at hs
      omega
    obtain ⟨t1, ht1, hfb⟩ := firstBlackT_fast θ ε (n := n0 - u) x hgap1 hw1 (by rw [← hM]; omega)
    rw [← hM] at ht1
    have hblack := (firstBlackT_eq_some_iff.mp hfb).2.1.2
    have hB1 : B (u + t1) ω0 = B u ω0 + B t1 ω := B_shift u t1 ω0
    have hy : ((x.1 + t1, x.2 + B t1 ω) : ℤ × ℤ) = (x0.1 + ((u + t1 : ℕ) : ℤ), x0.2 + B (u + t1) ω0) := by
      rw [hB1, hx]; push_cast; ring_nf
    have hL : ((tri (x.1 + t1, x.2 + B t1 ω)).2.1 - (x.2 + B t1 ω)).toNat < s' p := by
      have hy2 : x.2 + (B t1 ω : ℤ) = x0.2 + (B (u + t1) ω0 : ℤ) := (Prod.mk.inj hy).2
      have hy1 : x.1 + (t1 : ℤ) = x0.1 + ((u + t1 : ℕ) : ℤ) := (Prod.mk.inj hy).1
      rw [hy1, hy2]
      refine hsize p (u + t1) (by omega) (by omega) (by rw [← hy1, ← hy2]; refine hblack)
    -- the exit
    set L := ((tri (x.1 + t1, x.2 + B t1 ω)).2.1 - (x.2 + B t1 ω)).toNat with hLdef
    have hgap2 : Gaps G (n0 - u - t1) (shiftω t1 ω) := by
      rw [hω, shiftω_shiftω]
      have := Gaps_shift (a := u + t1) hgap
      rwa [show n0 - (u + t1) = n0 - u - t1 by omega] at this
    obtain ⟨e, he, hfp⟩ := fpT_fast (L := L) (G2_shift (G2_shift hG2 u) t1) hgap2 (by omega)
    -- the rest of the chain
    have hrest := ih (p + 1) (u + t1 + e) (by omega) (by omega)
      (by rw [show p + 1 + Rr = p + (Rr + 1) by ring]; refine hn)
    have hB2 : B (u + t1 + e) ω0 = B u ω0 + B t1 ω + B e (shiftω t1 ω) := by
      rw [B_shift (u + t1) e ω0, hB1, hω, shiftω_shiftω]
    have hz : ((x0.1 + ((u + t1 + e : ℕ) : ℤ), x0.2 + B (u + t1 + e) ω0) : ℤ × ℤ) =
        (x.1 + t1 + e, x.2 + B t1 ω + B e (shiftω t1 ω)) := by
      rw [hB2, hx]; push_cast; ring_nf
    rw [hz, show n0 - (u + t1 + e) = n0 - u - t1 - e by omega,
      show shiftω (u + t1 + e) ω0 = shiftω (t1 + e) ω by rw [hω, shiftω_shiftω, add_assoc]] at hrest
    simp only [chainS]
    rw [hfb]
    simp only
    rw [← hLdef, hfp]
    simp only [ne_eq, Option.map_eq_none_iff]
    refine hrest

/-! ## Renewal gaps are short (`SESSION 526`) -/

/-- **Renewal gaps are short.** For `1 ≤ G`, `P(some G consecutive steps before W have no renewal) ≤ W·(3/4)^G`. -/
theorem P_not_Gaps {G : ℕ} (hG : 1 ≤ G) (W : ℕ) : P {ω | ¬ Gaps G W ω} ≤ W * ENNReal.ofReal ((3 / 4) ^ G) := by
  have hsub : {ω | ¬ Gaps G W ω} ⊆ ⋃ u ∈ range W, {ω | ∀ t < G, ω (u + t) ≠ 3} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Gaps] at hω
    push Not at hω
    obtain ⟨u, hu, hno⟩ := hω
    refine Set.mem_biUnion (x := u) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) fun t ht h3 => ?_
    refine hno (u + t) (by omega) (by omega) h3
  calc P {ω | ¬ Gaps G W ω} ≤ P (⋃ u ∈ range W, {ω | ∀ t < G, ω (u + t) ≠ 3}) := measure_mono hsub
    _ ≤ ∑ u ∈ range W, P {ω | ∀ t < G, ω (u + t) ≠ 3} := measure_biUnion_finset_le _ _
    _ = ∑ u ∈ range W, ENNReal.ofReal ((3 / 4) ^ G) := Finset.sum_congr rfl fun u _ => P_no_three u G
    _ = W * ENNReal.ofReal ((3 / 4) ^ G) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- `Gaps` is determined by the first `W` steps. -/
theorem measurableSet_Gaps (G W : ℕ) : MeasurableSet {ω | Gaps G W ω} := by
  refine measurableSet_of_local (k := W) fun ω ω' h hω u hu => ?_
  obtain ⟨t, h1, h2, h3⟩ := hω u hu
  refine ⟨t, h1, h2, ?_⟩
  rw [← h t (by omega)]; refine h3

/-! ## After first passage: gap, few-white chain, or big triangle (`SESSION 527`) -/

/-- **Strong Markov at first passage.** For `A` determined by the first `n` steps,
`P(FP s j' l' ∩ {shiftω j' ω ∈ A}) = P(FP s j' l') · P(A)`. -/
theorem P_FP_inter_shift (s j' l' n : ℕ) (A : Set (ℕ → ℕ))
    (hA : ∀ ω ω', (∀ t < n, ω t = ω' t) → ω ∈ A → ω' ∈ A) :
    P (FP s j' l' ∩ {ω | shiftω j' ω ∈ A}) = P (FP s j' l') * P A := by
  have h1 : {ω | shiftω j' ω ∈ A} = Rb j' n ⁻¹' {v | extP v ∈ A} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro h; refine hA _ _ (fun t ht => (extP_Rb j' n ω t ht).symm) h
    · intro h; refine hA _ _ (fun t ht => extP_Rb j' n ω t ht) h
  have h2 : A = Rb 0 n ⁻¹' {v | extP v ∈ A} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have he : ∀ t < n, extP (Rb 0 n ω) t = ω t := fun t ht => by rw [extP_Rb 0 n ω t ht]; simp [shiftω]
    constructor
    · intro h; refine hA _ _ (fun t ht => (he t ht).symm) h
    · intro h; refine hA _ _ he h
  rw [h1, P_FP_inter_Rb, ← h2]

open Classical in
/-- Lemma 7.10's window event for block size `s'` and window length `w` after first passage time `j'`. -/
def Win (𝒯 : Set (ℤ × ℤ × ℝ)) (ε : ℝ) (j l : ℤ) (j' w : ℕ) (s' : ℤ) : Set (ℕ → ℕ) :=
  {ω | ∃ i, j' ≤ i ∧ i ≤ j' + w ∧ ∃ Δ' ∈ 𝒯, (2 : ℝ) ^ s' * Δ'.2.2 ≤ ε ∧ InTri Δ'.1 Δ'.2.1 Δ'.2.2 ε (j + i, l + B i ω)}

/-- **After first passage, few whites force a gap, a few-white finished chain, or a big triangle.** -/
theorem fp_few_white_cases (θ : ℤ → ℤ → ℝ) (ε : ℝ) (tri : ℤ × ℤ → ℤ × ℤ × ℝ) (𝒯 : Set (ℤ × ℤ × ℝ))
    (htri : ∀ y : ℤ × ℤ, 1 ≤ y.1 → |θ y.1 y.2| ≤ ε →
      tri y ∈ 𝒯 ∧ InTri (tri y).1 (tri y).2.1 (tri y).2.2 ε y ∧ 0 ≤ (tri y).2.2)
    {K0 G M n0 Rr : ℕ} (hM : M = (K0 + 1) * G) (τ s' : ℕ → ℕ) (hτ : ∀ q, τ (q + 1) = τ q + M + s' q / 2 + 1 + G)
    (hτ0 : τ 0 = 0) (hn0 : τ Rr < n0) {j l : ℤ} (hj : 1 ≤ j) {s K j' l' : ℕ} {ω : ℕ → ℕ}
    (hFP : ω ∈ FP s j' l') (hG2 : ω ∈ G2) (hw : cntW θ ε K (j, l) ω ≤ K0) (hK : j' + n0 ≤ K) :
    ¬ Gaps G n0 (shiftω j' ω) ∨
      (∃ k ≤ K0, chainS θ ε tri Rr n0 (j + j', l + l') (shiftω j' ω) = some k) ∨
      ∃ q < Rr, ω ∈ Win 𝒯 ε j l j' (τ q + M) (s' q) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hgap, hfew, hwin⟩ := hcon
  have hl' : B j' ω = l' := hFP.2.2.1
  set ω0 := shiftω j' ω with hω0
  set x0 : ℤ × ℤ := (j + j', l + l') with hx0
  -- whites after first passage
  have hw0 : cntW θ ε n0 x0 ω0 ≤ K0 := by
    have hs := cntW_add θ ε j' n0 (j, l) ω
    have hm := cntW_mono θ ε hK (j, l) ω
    rw [hl'] at hs
    simp only at hs
    rw [← hx0, ← hω0] at hs
    omega
  -- the size bound from the window complement
  have hsize : ∀ q t, q < Rr → t ≤ τ q + M → |θ (x0.1 + t) (x0.2 + B t ω0)| ≤ ε →
      ((tri (x0.1 + t, x0.2 + B t ω0)).2.1 - (x0.2 + B t ω0)).toNat < s' q := by
    intro q t hq ht hb
    by_contra hge
    push Not at hge
    set y : ℤ × ℤ := (x0.1 + t, x0.2 + B t ω0) with hy
    obtain ⟨hmem, hin, ht0⟩ := htri y (by simp only [hy, hx0]; omega) hb
    refine hwin q hq ⟨j' + t, by omega, by omega, tri y, hmem, ?_, ?_⟩
    · have hlev : ((s' q : ℕ) : ℤ) ≤ (tri y).2.1 - y.2 := by
        have := hin.2.1; have hy2 : y.2 = x0.2 + B t ω0 := rfl; omega
      calc (2 : ℝ) ^ ((s' q : ℕ) : ℤ) * (tri y).2.2 ≤ (2 : ℝ) ^ ((tri y).2.1 - y.2) * (tri y).2.2 := by
            gcongr; norm_num
        _ ≤ (9 : ℝ) ^ (y.1 - (tri y).1) * (2 : ℝ) ^ ((tri y).2.1 - y.2) * (tri y).2.2 := by
            have h9 : (1 : ℝ) ≤ (9 : ℝ) ^ (y.1 - (tri y).1) := one_le_zpow₀ (by norm_num) (by have := hin.1; omega)
            have h2 : 0 ≤ (2 : ℝ) ^ ((tri y).2.1 - y.2) * (tri y).2.2 := by positivity
            nlinarith
        _ ≤ ε := hin.2.2
    · have hB : B (j' + t) ω = l' + B t ω0 := by rw [B_shift, hl']
      have hpt : ((j + ((j' + t : ℕ) : ℤ), l + B (j' + t) ω) : ℤ × ℤ) = y := by
        rw [hB, hy, hx0]; push_cast; ring_nf
      rw [hpt]; refine hin
  -- the chain finishes
  have hfin := chainS_finishes θ ε tri hM τ s' hτ x0 (G2_shift hG2 j') hgap hw0 Rr hsize Rr 0 0 (by omega) (by omega)
    (by simpa using hn0)
  simp only [Nat.sub_zero, CharP.cast_eq_zero, add_zero, B, Finset.range_zero, Finset.sum_empty] at hfin
  rw [show shiftω 0 ω0 = ω0 by funext t; simp [shiftω]] at hfin
  rcases hc : chainS θ ε tri Rr n0 x0 ω0 with _ | k
  · refine hfin hc
  · refine hfew k (le_trans (chainS_le_cntW θ ε tri Rr n0 x0 ω0 k hc) hw0) hc

/-! ## P4 in explicit form (`SESSION 528`) -/

/-- First passage over `s` happens almost surely. -/
theorem P_no_FP (s : ℕ) : P (⋃ p : ℕ × ℕ, FP s p.1 p.2)ᶜ = 0 := by
  have hU : MeasurableSet (⋃ p : ℕ × ℕ, FP s p.1 p.2) := MeasurableSet.iUnion fun p => measurableSet_FP s p.1 p.2
  rw [prob_compl_eq_zero_iff hU, measure_iUnion (FP_disjoint s) fun p => measurableSet_FP s p.1 p.2, tsum_FP_eq_one]

open Classical in
/-- **P4 in explicit form.** Few white renewal points from `(j, l)` within `K` steps cost at most: a late first passage, a renewal gap,
a few-white finished chain, or Lemma 7.10's window event in some block. -/
theorem P_cntW_few (θ : ℤ → ℤ → ℝ) (ε : ℝ) (tri : ℤ × ℤ → ℤ × ℤ × ℝ) (𝒯 : Set (ℤ × ℤ × ℝ))
    (htri : ∀ y : ℤ × ℤ, 1 ≤ y.1 → |θ y.1 y.2| ≤ ε →
      tri y ∈ 𝒯 ∧ InTri (tri y).1 (tri y).2.1 (tri y).2.2 ε y ∧ 0 ≤ (tri y).2.2)
    (hhalf : ∀ y : ℤ × ℤ, 1 ≤ y.1 → |θ y.1 y.2| ≤ ε →
      ∑' p : ℕ × ℕ, (if |θ (y.1 + p.1) (y.2 + p.2)| ≤ ε then P (FP ((tri y).2.1 - y.2).toNat p.1 p.2) else 0) ≤ 1 / 2)
    {K0 G M n0 Rr : ℕ} (hG : 1 ≤ G) (hM : M = (K0 + 1) * G) (τ s' : ℕ → ℕ)
    (hτ : ∀ q, τ (q + 1) = τ q + M + s' q / 2 + 1 + G) (hτ0 : τ 0 = 0) (hn0 : τ Rr < n0)
    {j l : ℤ} (hj : 1 ≤ j) (s K : ℕ) :
    P {ω | cntW θ ε K (j, l) ω ≤ K0} ≤
      (∑' p : ℕ × ℕ, if K < p.1 + n0 then P (FP s p.1 p.2) else 0) +
        (n0 * ENNReal.ofReal ((3 / 4) ^ G) + 2 ^ K0 * ENNReal.ofReal (3 / 4) ^ Rr) +
        ∑ q ∈ range Rr, ∑' p : ℕ × ℕ, P (FP s p.1 p.2 ∩ Win 𝒯 ε j l p.1 (τ q + M) (s' q)) := by
  set E := {ω | cntW θ ε K (j, l) ω ≤ K0}
  set c := n0 * ENNReal.ofReal ((3 / 4) ^ G) + 2 ^ K0 * ENNReal.ofReal (3 / 4) ^ Rr
  set U := ⋃ p : ℕ × ℕ, FP s p.1 p.2
  have hsub : E ⊆ G2ᶜ ∪ Uᶜ ∪ ⋃ p : ℕ × ℕ, (FP s p.1 p.2 ∩ E ∩ G2) := by
    intro ω hω
    by_cases hg : ω ∈ G2
    · by_cases hu : ω ∈ U
      · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hu
        refine Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨hp, hω⟩, hg⟩)
      · refine Or.inl (Or.inr hu)
    · refine Or.inl (Or.inl hg)
  have hper : ∀ p : ℕ × ℕ, P (FP s p.1 p.2 ∩ E ∩ G2) ≤
      (if K < p.1 + n0 then P (FP s p.1 p.2) else 0) + P (FP s p.1 p.2) * c +
        ∑ q ∈ range Rr, P (FP s p.1 p.2 ∩ Win 𝒯 ε j l p.1 (τ q + M) (s' q)) := by
    intro p
    obtain ⟨j', l'⟩ := p
    simp only
    by_cases hlate : K < j' + n0
    · rw [if_pos hlate]
      calc P (FP s j' l' ∩ E ∩ G2) ≤ P (FP s j' l') := measure_mono fun ω h => h.1.1
        _ ≤ _ := by rw [add_assoc]; refine le_self_add
    · rw [if_neg hlate, zero_add]
      set A1 := {ω0 : ℕ → ℕ | ¬ Gaps G n0 ω0}
      set A2 := {ω0 : ℕ → ℕ | ∃ k ≤ K0, chainS θ ε tri Rr n0 (j + j', l + l') ω0 = some k}
      have hinc : FP s j' l' ∩ E ∩ G2 ⊆ (FP s j' l' ∩ {ω | shiftω j' ω ∈ A1}) ∪ (FP s j' l' ∩ {ω | shiftω j' ω ∈ A2}) ∪
          ⋃ q ∈ range Rr, (FP s j' l' ∩ Win 𝒯 ε j l j' (τ q + M) (s' q)) := by
        rintro ω ⟨⟨hF, hE⟩, hg⟩
        rcases fp_few_white_cases θ ε tri 𝒯 htri hM τ s' hτ hτ0 hn0 hj hF hg hE (by omega) with h | h | ⟨q, hq, hW⟩
        · refine Or.inl (Or.inl ⟨hF, h⟩)
        · refine Or.inl (Or.inr ⟨hF, h⟩)
        · refine Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hq)) ⟨hF, hW⟩)
      have hA1 : P (FP s j' l' ∩ {ω | shiftω j' ω ∈ A1}) ≤ P (FP s j' l') * (n0 * ENNReal.ofReal ((3 / 4) ^ G)) := by
        rw [P_FP_inter_shift s j' l' n0 A1 fun ω ω' h hω hg' => hω fun u hu => by
          obtain ⟨t, h1, h2, h3⟩ := hg' u hu
          refine ⟨t, h1, h2, ?_⟩; rw [h t (by omega)]; refine h3]
        gcongr; refine P_not_Gaps hG n0
      have hA2 : P (FP s j' l' ∩ {ω | shiftω j' ω ∈ A2}) ≤ P (FP s j' l') * (2 ^ K0 * ENNReal.ofReal (3 / 4) ^ Rr) := by
        rw [P_FP_inter_shift s j' l' n0 A2 fun ω ω' h hω => by
          obtain ⟨k, hk, hc⟩ := hω
          refine ⟨k, hk, ?_⟩; rw [← chainS_congr θ ε tri Rr n0 _ h]; refine hc]
        gcongr
        refine P_chainS_few_white θ ε tri hhalf Rr n0 (j + j', l + l') (by simp only; omega) K0
      calc P (FP s j' l' ∩ E ∩ G2)
          ≤ P ((FP s j' l' ∩ {ω | shiftω j' ω ∈ A1}) ∪ (FP s j' l' ∩ {ω | shiftω j' ω ∈ A2}) ∪
              ⋃ q ∈ range Rr, (FP s j' l' ∩ Win 𝒯 ε j l j' (τ q + M) (s' q))) := measure_mono hinc
        _ ≤ P (FP s j' l' ∩ {ω | shiftω j' ω ∈ A1}) + P (FP s j' l' ∩ {ω | shiftω j' ω ∈ A2}) +
              ∑ q ∈ range Rr, P (FP s j' l' ∩ Win 𝒯 ε j l j' (τ q + M) (s' q)) := by
            refine (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_biUnion_finset_le _ _))
        _ ≤ P (FP s j' l') * (n0 * ENNReal.ofReal ((3 / 4) ^ G)) + P (FP s j' l') * (2 ^ K0 * ENNReal.ofReal (3 / 4) ^ Rr) +
              ∑ q ∈ range Rr, P (FP s j' l' ∩ Win 𝒯 ε j l j' (τ q + M) (s' q)) := by gcongr
        _ = P (FP s j' l') * c + ∑ q ∈ range Rr, P (FP s j' l' ∩ Win 𝒯 ε j l j' (τ q + M) (s' q)) := by
            rw [← mul_add]
  calc P E ≤ P (G2ᶜ ∪ Uᶜ ∪ ⋃ p : ℕ × ℕ, (FP s p.1 p.2 ∩ E ∩ G2)) := measure_mono hsub
    _ ≤ P G2ᶜ + P Uᶜ + ∑' p : ℕ × ℕ, P (FP s p.1 p.2 ∩ E ∩ G2) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_iUnion_le _))
    _ = ∑' p : ℕ × ℕ, P (FP s p.1 p.2 ∩ E ∩ G2) := by rw [P_G2_compl, P_no_FP, zero_add, zero_add]
    _ ≤ ∑' p : ℕ × ℕ, ((if K < p.1 + n0 then P (FP s p.1 p.2) else 0) + P (FP s p.1 p.2) * c +
          ∑ q ∈ range Rr, P (FP s p.1 p.2 ∩ Win 𝒯 ε j l p.1 (τ q + M) (s' q))) := ENNReal.tsum_le_tsum hper
    _ = (∑' p : ℕ × ℕ, if K < p.1 + n0 then P (FP s p.1 p.2) else 0) + (∑' p : ℕ × ℕ, P (FP s p.1 p.2)) * c +
          ∑ q ∈ range Rr, ∑' p : ℕ × ℕ, P (FP s p.1 p.2 ∩ Win 𝒯 ε j l p.1 (τ q + M) (s' q)) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    _ = _ := by rw [tsum_FP_eq_one, one_mul]

/-! ## Lemma 7.10 per block, uniformly (`SESSION 529`) -/

theorem Chold_nonneg : 0 ≤ Chold := tsum_nonneg fun p => mul_nonneg (hold_nonneg _ _) (by positivity)

theorem nine_pow_div_le (w c0 : ℕ) : (9 : ℝ) ^ w / (3 / 2) ^ (6 * w + c0) ≤ (2 / 3) ^ c0 := by
  rw [div_le_iff₀ (by positivity), pow_add, pow_mul]
  have h6 : (9 : ℝ) ^ w ≤ ((3 / 2) ^ 6) ^ w := pow_le_pow_left₀ (by norm_num) (by norm_num) w
  have hc : (2 / 3 : ℝ) ^ c0 * (3 / 2) ^ c0 = 1 := by rw [← mul_pow]; norm_num
  calc (9 : ℝ) ^ w ≤ ((3 / 2) ^ 6) ^ w := h6
    _ = (2 / 3) ^ c0 * (((3 / 2) ^ 6) ^ w * (3 / 2) ^ c0) := by
        rw [mul_left_comm, hc, mul_one]

theorem two_exp_le (T : ℕ) (hT : 1 ≤ T) : 2 * Real.exp (-(2 * (T : ℝ) ^ 2)) ≤ 1 / T := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have he : 2 * (T : ℝ) ^ 2 + 1 ≤ Real.exp (2 * (T : ℝ) ^ 2) := by
    have := Real.add_one_le_exp (2 * (T : ℝ) ^ 2); linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith

/-- **Lemma 7.10 per block, uniformly.** For every `η > 0` there is a multiplier `L` such that for every window length `w`, eventually in
`s`, Lemma 7.10's window event with size `s' ≥ L·(w+1)` has probability `≤ η`. -/
theorem win_block_small {η : ℝ} (hη : 0 < η) : ∃ L : ℕ, ∀ w : ℕ, ∃ s0 : ℕ, ∀ s, s0 ≤ s →
    ∀ {ε : ℝ} {𝒯 : Set (ℤ × ℤ × ℝ)}, SameCorner ε 𝒯 → ∀ {Δ : ℤ × ℤ × ℝ}, Δ ∈ 𝒯 → ∀ {j l : ℤ},
      InTri Δ.1 Δ.2.1 Δ.2.2 ε (j, l) → (s : ℤ) = Δ.2.1 - l → ∀ s' : ℤ, ((L * (w + 1) : ℕ) : ℤ) ≤ s' →
      ∑' p : ℕ × ℕ, P (FP s p.1 p.2 ∩ Win 𝒯 ε j l p.1 w s') ≤ ENNReal.ofReal η := by
  have hC := Chold_nonneg
  set C1 : ℝ := 185220 * Real.sqrt 2 * Chold with hC1def
  have hC1 : 0 ≤ C1 := by positivity
  have hη5 : 0 < η / 5 := by positivity
  -- `T`
  obtain ⟨T0, hT0⟩ := exists_nat_gt (5 / η)
  set T := max T0 1 with hTdef
  have hT1 : 1 ≤ T := le_max_right _ _
  have hTη : 2 * Real.exp (-(2 * (T : ℝ) ^ 2)) ≤ η / 5 := by
    refine (two_exp_le T hT1).trans ?_
    have hTge : 5 / η < T := lt_of_lt_of_le hT0 (by exact_mod_cast le_max_left _ _)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_lt_iff₀ hη] at hTge
    linarith
  -- `b`
  obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one (show 0 < η / 5 / (441 * Chold + 1) by positivity)
    (show (20 / 21 : ℝ) < 1 by norm_num)
  have hbη : 441 * Chold * (20 / 21) ^ (b + 1) ≤ η / 5 := by
    have h1 : (20 / 21 : ℝ) ^ (b + 1) ≤ (20 / 21) ^ b := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : 441 * Chold * (20 / 21 : ℝ) ^ b ≤ (441 * Chold + 1) * (η / 5 / (441 * Chold + 1)) := by
      have : 441 * Chold ≤ 441 * Chold + 1 := by linarith
      calc 441 * Chold * (20 / 21 : ℝ) ^ b ≤ (441 * Chold + 1) * (20 / 21) ^ b := by gcongr
        _ ≤ _ := by gcongr
    rw [mul_div_cancel₀ _ (by positivity)] at h2
    calc 441 * Chold * (20 / 21 : ℝ) ^ (b + 1) ≤ 441 * Chold * (20 / 21) ^ b := by gcongr
      _ ≤ η / 5 := h2
  -- `c0`
  obtain ⟨c0, hc0⟩ := exists_pow_lt_of_lt_one hη5 (show (2 / 3 : ℝ) < 1 by norm_num)
  -- `L'`
  obtain ⟨L', hL'⟩ := exists_nat_gt (12 * (2 * T + 1) * C1 / (η / 5))
  have hL'pos : (0 : ℝ) < L' := lt_of_le_of_lt (by positivity) hL'
  have hL'1 : 1 ≤ L' := by exact_mod_cast hL'pos
  refine ⟨(1 + 4 * L') * (b + c0 + 7), fun w => ?_⟩
  set c := 6 * w + c0 with hc
  set a := b + c with ha
  set D := a + w + 1 with hD
  set h : ℤ := a + 4 * (L' * D) with hh
  set x : ℤ := L' * D with hx
  have hx0 : 0 ≤ x := by positivity
  have hxh : (9 : ℝ) ^ x ≤ (2 : ℝ) ^ (h - a) := by
    rw [show h - a = 4 * x by rw [hh, hx]; ring, zpow_mul (2 : ℝ) 4 x]
    have : (9 : ℝ) ≤ (2 : ℝ) ^ (4 : ℤ) := by norm_num
    refine zpow_le_zpow_left₀ hx0 (by norm_num) this
  obtain ⟨s0, hs0⟩ := lemma710_large (a := a) (b := b) (c := c) (τ := w) T hT1 (by omega) (h := h) (x := x)
    (by rw [hh]; nlinarith) hx0 hxh (y := 3 / 2) (by norm_num) (by norm_num) (δ := η / 5) hη5
  refine ⟨s0, fun s hs ε 𝒯 h𝒯 Δ hΔ j l hin hsl s' hs' => ?_⟩
  have hhs' : h ≤ s' := by
    refine le_trans ?_ hs'
    have hN : a + 4 * (L' * D) ≤ (1 + 4 * L') * (b + c0 + 7) * (w + 1) := by
      simp only [hD, ha, hc]
      nlinarith [Nat.zero_le ((b + c0) * w), Nat.zero_le (L' * ((b + c0) * w)), Nat.zero_le (L' * w)]
    rw [hh, hx]; exact_mod_cast hN
  have key := hs0 s hs h𝒯 hΔ hin hsl s' hhs'
  rw [ENNReal.tsum_prod (f := fun a b => P (FP s a b ∩ Win 𝒯 ε j l a w s'))]
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hxn : (x.toNat : ℝ) = (L' : ℝ) * D := by
    rw [hx, show ((L' : ℤ) * (D : ℤ)) = ((L' * D : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; push_cast; ring
  have hnear : 6 * (2 * T + 1) * (2 * (a + w) + 1) * C1 / (x.toNat + 1) ≤ η / 5 := by
    rw [hxn, div_le_iff₀ (by positivity)]
    have hDw : (2 * ((a : ℝ) + w) + 1) ≤ 2 * D := by rw [hD]; push_cast; linarith
    have hL2 : 12 * (2 * T + 1) * C1 < (η / 5) * L' := by have := (div_lt_iff₀ hη5).mp hL'; linarith
    have hD1 : (1 : ℝ) ≤ D := by rw [hD]; push_cast; linarith
    calc 6 * (2 * (T : ℝ) + 1) * (2 * (a + w) + 1) * C1 ≤ 6 * (2 * T + 1) * (2 * D) * C1 := by gcongr
      _ = 12 * (2 * T + 1) * C1 * D := by ring
      _ ≤ (η / 5) * L' * D := by gcongr
      _ ≤ η / 5 * (L' * D + 1) := by nlinarith
  have hinc : ((3 / 2 : ℝ) ^ 2 / (2 - 3 / 2) ^ 2) ^ w / (3 / 2) ^ c ≤ η / 5 := by
    rw [show ((3 / 2 : ℝ) ^ 2 / (2 - 3 / 2) ^ 2) = 9 by norm_num, hc]
    refine (nine_pow_div_le w c0).trans hc0.le
  linarith

/-! ## P4, asymptotic form (`SESSION 530`) -/

/-- Linear block budgets: `τ (q+1) = τ q + M + s'_q/2 + 1 + G` with `s'_q = L·(τ q + M + 1)` and `M = (K₀+1)G`. -/
def blockτ (K0 G L : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => blockτ K0 G L q + (K0 + 1) * G + L * (blockτ K0 G L q + (K0 + 1) * G + 1) / 2 + 1 + G

/-- Block budgets are linear in `G`. -/
def blockC (K0 L : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => (1 + L) * (blockC K0 L q + K0 + 2) + 2

theorem blockτ_le (K0 G L : ℕ) (hG : 1 ≤ G) : ∀ q, blockτ K0 G L q ≤ blockC K0 L q * G
  | 0 => by simp [blockτ, blockC]
  | q + 1 => by
    have ih := blockτ_le K0 G L hG q
    simp only [blockτ, blockC]
    have h1 : L * (blockτ K0 G L q + (K0 + 1) * G + 1) / 2 ≤ L * (blockτ K0 G L q + (K0 + 1) * G + 1) := Nat.div_le_self _ _
    have h2 : L * (blockτ K0 G L q + (K0 + 1) * G + 1) ≤ L * ((blockC K0 L q + K0 + 2) * G) := by
      gcongr; nlinarith
    nlinarith

/-- `(C G + 2)(3/4)^G → 0`. -/
theorem exists_G_small (C : ℕ) {ζ : ℝ} (hζ : 0 < ζ) : ∃ G : ℕ, 1 ≤ G ∧ ((C * G + 2 : ℕ) : ℝ) * (3 / 4) ^ G ≤ ζ := by
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := (3 / 4 : ℝ)) (by norm_num [abs_of_pos])
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 3 / 4 by norm_num) (show (3 / 4 : ℝ) < 1 by norm_num)
  have h := (h1.const_mul (C : ℝ)).add (h2.const_mul 2)
  simp only [mul_zero, add_zero] at h
  obtain ⟨G0, hG0⟩ := Filter.eventually_atTop.mp (h.eventually (ge_mem_nhds hζ))
  obtain ⟨G, hG⟩ : ∃ G, G = max G0 1 := ⟨_, rfl⟩
  refine ⟨G, by omega, ?_⟩
  have := hG0 G (by omega)
  simp only [pow_one] at this
  have he : ((C * G + 2 : ℕ) : ℝ) * (3 / 4) ^ G = (C : ℝ) * ((G : ℝ) * (3 / 4) ^ G) + 2 * (3 / 4) ^ G := by
    push_cast; ring
  rw [he]; refine this

/-- **P4, asymptotic form.** For every `K₀` and `ζ > 0` there are a horizon `n₀` and a threshold `s₀` such that, from any point of a
`SameCorner` family member at depth `s ≥ s₀` (under `htri`, `hhalf`), few white renewal points within `K` steps cost at most a late first
passage plus `ζ`. -/
theorem P4_small (K0 : ℕ) {ζ : ℝ} (hζ : 0 < ζ) : ∃ n0 s0 : ℕ, ∀ s, s0 ≤ s →
    ∀ (θ : ℤ → ℤ → ℝ) (ε : ℝ) (tri : ℤ × ℤ → ℤ × ℤ × ℝ) (𝒯 : Set (ℤ × ℤ × ℝ)), SameCorner ε 𝒯 →
    (∀ y : ℤ × ℤ, 1 ≤ y.1 → |θ y.1 y.2| ≤ ε → tri y ∈ 𝒯 ∧ InTri (tri y).1 (tri y).2.1 (tri y).2.2 ε y ∧ 0 ≤ (tri y).2.2) →
    (∀ y : ℤ × ℤ, 1 ≤ y.1 → |θ y.1 y.2| ≤ ε →
      ∑' p : ℕ × ℕ, (if |θ (y.1 + p.1) (y.2 + p.2)| ≤ ε then P (FP ((tri y).2.1 - y.2).toNat p.1 p.2) else 0) ≤ 1 / 2) →
    ∀ Δ ∈ 𝒯, ∀ j l : ℤ, 1 ≤ j → InTri Δ.1 Δ.2.1 Δ.2.2 ε (j, l) → (s : ℤ) = Δ.2.1 - l → ∀ K : ℕ,
      P {ω | cntW θ ε K (j, l) ω ≤ K0} ≤ (∑' p : ℕ × ℕ, if K < p.1 + n0 then P (FP s p.1 p.2) else 0) + ENNReal.ofReal ζ := by
  have hζ3 : 0 < ζ / 3 := by positivity
  -- `Rr`
  obtain ⟨Rr, hRr⟩ := exists_pow_lt_of_lt_one (show 0 < ζ / 3 / 2 ^ K0 by positivity) (show (3 / 4 : ℝ) < 1 by norm_num)
  have hRr' : (2 : ℝ) ^ K0 * (3 / 4) ^ Rr ≤ ζ / 3 := by
    rw [lt_div_iff₀ (by positivity)] at hRr; linarith
  -- per-block budget
  set η : ℝ := ζ / 3 / (Rr + 1) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨L, hL⟩ := win_block_small hη
  choose S hS using hL
  -- `G`
  obtain ⟨G, hG1, hG⟩ := exists_G_small (blockC K0 L Rr) hζ3
  set M := (K0 + 1) * G with hM
  set τ := blockτ K0 G L with hτdef
  set s' : ℕ → ℕ := fun q => L * (τ q + M + 1) with hs'
  refine ⟨τ Rr + 1, (range Rr).sup fun q => S (τ q + M), fun s hs θ ε tri 𝒯 h𝒯 htri hhalf Δ hΔ j l hj hin hsl K => ?_⟩
  have hmain := P_cntW_few θ ε tri 𝒯 htri hhalf (Rr := Rr) (n0 := τ Rr + 1) (l := l) hG1 hM τ s' (fun q => rfl) rfl
    (Nat.lt_succ_self _) hj s K
  refine hmain.trans ?_
  rw [add_assoc]
  gcongr
  -- the three small terms
  have hblock : ∀ q ∈ range Rr, ∑' p : ℕ × ℕ, P (FP s p.1 p.2 ∩ Win 𝒯 ε j l p.1 (τ q + M) (s' q)) ≤ ENNReal.ofReal η := by
    intro q hq
    refine hS (τ q + M) s (le_trans (Finset.le_sup (f := fun q => S (τ q + M)) hq) hs) h𝒯 hΔ hin hsl (s' q) ?_
    simp only [hs']; push_cast; ring_nf; rfl
  have h1 : ((τ Rr + 1 : ℕ) : ENNReal) * ENNReal.ofReal ((3 / 4) ^ G) ≤ ENNReal.ofReal (ζ / 3) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hG)
    have hb := blockτ_le K0 G L hG1 Rr
    rw [← hτdef] at hb
    have : ((τ Rr + 1 : ℕ) : ℝ) ≤ ((blockC K0 L Rr * G + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    gcongr
  have h2 : (2 : ENNReal) ^ K0 * ENNReal.ofReal (3 / 4) ^ Rr ≤ ENNReal.ofReal (ζ / 3) := by
    rw [← ENNReal.ofReal_pow (by norm_num), show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal hRr'
  have h3 : ∑ q ∈ range Rr, ∑' p : ℕ × ℕ, P (FP s p.1 p.2 ∩ Win 𝒯 ε j l p.1 (τ q + M) (s' q)) ≤ ENNReal.ofReal (ζ / 3) := by
    refine (Finset.sum_le_sum hblock).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hηdef, mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc ((τ Rr + 1 : ℕ) : ENNReal) * ENNReal.ofReal ((3 / 4) ^ G) + (2 : ENNReal) ^ K0 * ENNReal.ofReal (3 / 4) ^ Rr +
        ∑ q ∈ range Rr, ∑' p : ℕ × ℕ, P (FP s p.1 p.2 ∩ Win 𝒯 ε j l p.1 (τ q + M) (s' q))
      ≤ ENNReal.ofReal (ζ / 3) + ENNReal.ofReal (ζ / 3) + ENNReal.ofReal (ζ / 3) := by gcongr
    _ = ENNReal.ofReal ζ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ## P4 for Tao's phase (`SESSION 531`) -/

open Classical in
/-- The phase cut to the strip `a ≤ J`: unchanged there, white (`ε + 1`) beyond. -/
noncomputable def stripθ (θ : ℤ → ℤ → ℝ) (ε : ℝ) (J : ℤ) : ℤ → ℤ → ℝ := fun a b => if a ≤ J then θ a b else ε + 1

theorem stripθ_black {θ : ℤ → ℤ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {J a b : ℤ} (h : |stripθ θ ε J a b| ≤ ε) :
    a ≤ J ∧ |θ a b| ≤ ε := by
  unfold stripθ at h
  split_ifs at h with ha
  · refine ⟨ha, h⟩
  · rw [abs_of_pos (by linarith)] at h; linarith

theorem cntW_stripθ (θ : ℤ → ℤ → ℝ) (ε : ℝ) {J : ℤ} (K : ℕ) (j l : ℤ) (hK : j + K ≤ J) (ω : ℕ → ℕ) :
    cntW (stripθ θ ε J) ε K (j, l) ω = cntW θ ε K (j, l) ω := by
  unfold cntW
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hle : j + ((i + 1 : ℕ) : ℤ) ≤ J := by push_cast; omega
  simp only [stripθ, if_pos hle]

open Classical in
/-- **P4 for Tao's phase.** There is `R₀` such that for `R ≥ R₀`, every `K₀` and `ζ > 0` have `n₀`, `s₀` such that, with Tao's smallness
conditions, from any point of Tao's triangle family at depth `s ≥ s₀` inside the strip (`j + K ≤ J`, `2(J − 1) < n`), few white renewal
points within `K` steps cost at most a late first passage plus `ζ`. -/
theorem P4_tao : ∃ R0 : ℕ, ∀ R, R0 ≤ R → ∀ (K0 : ℕ) {ζ : ℝ}, 0 < ζ → ∃ n0 s0 : ℕ, ∀ s, s0 ≤ s →
    ∀ {n : ℕ} {ξ : ZMod (3 ^ n)}, ¬ 3 ∣ ξ.val → ∀ {ε : ℝ}, 0 < ε → (18 : ℝ) ^ R * ε ≤ 1 / 100 → 1 ≤ R →
    ∀ {J : ℤ}, 2 * (J - 1) < n → ∀ Δ ∈ BlackTris (taoθ n ξ) ε R, ∀ j l : ℤ, 1 ≤ j →
    InTri Δ.1 Δ.2.1 Δ.2.2 ε (j, l) → (s : ℤ) = Δ.2.1 - l → ∀ K : ℕ, j + K ≤ J →
      P {ω | cntW (taoθ n ξ) ε K (j, l) ω ≤ K0} ≤
        (∑' p : ℕ × ℕ, if K < p.1 + n0 then P (FP s p.1 p.2) else 0) + ENNReal.ofReal ζ := by
  obtain ⟨R0, hR0⟩ := exit_black_le_half
  refine ⟨R0, fun R hR K0 ζ hζ => ?_⟩
  obtain ⟨n0, s0, hP4⟩ := P4_small K0 hζ
  refine ⟨n0, s0, fun s hs n ξ hξ ε hε hRε hR1 J hJ Δ hΔ j l hj hin hsl K hK => ?_⟩
  set θ := taoθ n ξ
  set θJ := stripθ θ ε J
  -- the triangle assignment
  have hex : ∀ y : ℤ × ℤ, 1 ≤ y.1 → y.1 ≤ J → |θ y.1 y.2| ≤ ε →
      ∃ js ls : ℤ, 1 ≤ js ∧ js ≤ y.1 ∧ y.2 ≤ ls ∧ InTri js ls |θ js ls| ε y ∧
        (∀ q, InTri js ls |θ js ls| ε q → |θ q.1 q.2| ≤ ε) ∧
        (∀ q : ℤ × ℤ, 1 ≤ q.1 → ¬ InTri js ls |θ js ls| ε q →
          (∃ q0, InTri js ls |θ js ls| ε q0 ∧ |q.1 - q0.1| ≤ R ∧ |q.2 - q0.2| ≤ R) → ε < |θ q.1 q.2|) :=
    fun y h1 h2 hb => tao_black_triangle hξ hε hRε hR1 hJ h1 h2 hb
  let tri : ℤ × ℤ → ℤ × ℤ × ℝ := fun y =>
    if h : 1 ≤ y.1 ∧ y.1 ≤ J ∧ |θ y.1 y.2| ≤ ε then
      ((hex y h.1 h.2.1 h.2.2).choose, (hex y h.1 h.2.1 h.2.2).choose_spec.choose,
        |θ (hex y h.1 h.2.1 h.2.2).choose (hex y h.1 h.2.1 h.2.2).choose_spec.choose|)
    else (0, 0, 0)
  have htriθ : ∀ y : ℤ × ℤ, 1 ≤ y.1 → y.1 ≤ J → |θ y.1 y.2| ≤ ε →
      tri y ∈ BlackTris θ ε R ∧ InTri (tri y).1 (tri y).2.1 (tri y).2.2 ε y ∧ 0 ≤ (tri y).2.2 := by
    intro y h1 h2 hb
    have h : 1 ≤ y.1 ∧ y.1 ≤ J ∧ |θ y.1 y.2| ≤ ε := ⟨h1, h2, hb⟩
    obtain ⟨hjs, -, -, hinT, hbl, hwh⟩ := (hex y h1 h2 hb).choose_spec.choose_spec
    simp only [tri, dif_pos h]
    refine ⟨⟨hjs, rfl, hbl, hwh⟩, hinT, abs_nonneg _⟩
  have htri : ∀ y : ℤ × ℤ, 1 ≤ y.1 → |θJ y.1 y.2| ≤ ε →
      tri y ∈ BlackTris θ ε R ∧ InTri (tri y).1 (tri y).2.1 (tri y).2.2 ε y ∧ 0 ≤ (tri y).2.2 := by
    intro y h1 hb
    obtain ⟨h2, hb'⟩ := stripθ_black hε.le hb
    refine htriθ y h1 h2 hb'
  have hhalf : ∀ y : ℤ × ℤ, 1 ≤ y.1 → |θJ y.1 y.2| ≤ ε →
      ∑' p : ℕ × ℕ, (if |θJ (y.1 + p.1) (y.2 + p.2)| ≤ ε then P (FP ((tri y).2.1 - y.2).toNat p.1 p.2) else 0) ≤ 1 / 2 := by
    intro y h1 hb
    obtain ⟨hmem, hinT, -⟩ := htri y h1 hb
    have hls : y.2 ≤ (tri y).2.1 := hinT.2.1
    refine le_trans (ENNReal.tsum_le_tsum fun p => ?_)
      (hR0 R hR θ ε (tri y) hmem y.1 y.2 hinT h1 ((tri y).2.1 - y.2).toNat (by omega))
    by_cases hp : |θJ (y.1 + p.1) (y.2 + p.2)| ≤ ε
    · rw [if_pos hp, if_pos (stripθ_black hε.le hp).2]
    · rw [if_neg hp]; refine zero_le
  have key := hP4 s hs θJ ε tri (BlackTris θ ε R) (sameCorner_blackTris θ ε hR1) htri hhalf Δ hΔ j l hj hin hsl K
  rw [show {ω | cntW θ ε K (j, l) ω ≤ K0} = {ω | cntW θJ ε K (j, l) ω ≤ K0} by
    ext ω; simp only [Set.mem_ofPred_eq, θJ, cntW_stripθ θ ε K j l hK]]
  refine key

/-! ## Case 3, first factor (`SESSION 532`) -/

/-- `m / log² m → ∞`. -/
theorem exists_div_log_sq_ge (B : ℝ) : ∃ m1 : ℕ, ∀ m : ℕ, m1 ≤ m → B ≤ (m : ℝ) / Real.log m ^ 2 := by
  have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  simp only [one_mul, add_zero] at ht
  have hB : 0 < 1 / (|B| + 1) := by positivity
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hB))
  obtain ⟨m1, hm1⟩ := exists_nat_ge (max x0 3)
  refine ⟨m1, fun m hm => ?_⟩
  have hmx : max x0 3 ≤ (m : ℝ) := le_trans hm1 (by exact_mod_cast hm)
  have hm3 : (3 : ℝ) ≤ m := le_trans (le_max_right _ _) hmx
  have hlog : 0 < Real.log m := Real.log_pos (by linarith)
  have h := hx0 m (le_trans (le_max_left _ _) hmx)
  have hl2 : 0 < Real.log m ^ 2 := by positivity
  rw [div_lt_div_iff₀ (by linarith) (by positivity), one_mul] at h
  rw [le_div_iff₀ hl2]
  have : B ≤ |B| := le_abs_self B
  nlinarith [abs_nonneg B]

/-- **Case 3, first factor.** At a point of Tao's triangle family at depth `> m/log² m`, the weighted walk over the first
`m − ⌊m/10⌋` steps has `QG ≤ β`, for any `β > 0` and all large `m`. -/
theorem case3_first : ∃ R0 : ℕ, ∀ R, R0 ≤ R → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → (18 : ℝ) ^ R * ε ≤ 1 / 100 → 1 ≤ R →
    ∀ {β : ℝ}, 0 < β → ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∀ {n : ℕ} {ξ : ZMod (3 ^ n)}, ¬ 3 ∣ ξ.val → ∀ N : ℕ, m ≤ N →
      2 * ((N : ℤ) - 1) < n → (n + 1) / 2 ≤ N → ∀ Δ ∈ BlackTris (taoθ n ξ) ε R, ∀ l : ℤ,
      InTri Δ.1 Δ.2.1 Δ.2.2 ε (((N - m : ℕ) : ℤ), l) → 1 ≤ N - m → (m : ℝ) / Real.log m ^ 2 < Δ.2.1 - l →
      QG ε (fun a b => taoθ n ξ (a + 1) (b + 3)) (m - m / 10) ((N - m : ℕ) : ℤ) l ≤ β := by
  obtain ⟨R0, hP⟩ := P4_tao
  refine ⟨R0, fun Rp hR ε hε hε1 hRε hR1 β hβ => ?_⟩
  have hy0 : 0 ≤ 1 - 2 * ε ^ 2 := by nlinarith
  have hy1 : 1 - 2 * ε ^ 2 < 1 := by nlinarith
  obtain ⟨K0, hK0⟩ := exists_pow_lt_of_lt_one (show 0 < β / 3 by positivity) hy1
  have hK0' : (1 - 2 * ε ^ 2) ^ (K0 + 1) ≤ β / 3 :=
    le_trans (pow_le_pow_of_le_one hy0 hy1.le (by omega)) hK0.le
  obtain ⟨n0, s0, hP4⟩ := hP Rp hR K0 (ζ := β / 3) (by positivity)
  obtain ⟨m1, hm1⟩ := late_08_small 0 (c := β / 3) (by positivity)
  obtain ⟨m2, hm2⟩ := exists_div_log_sq_ge (s0 : ℝ)
  refine ⟨max m1 (max m2 (10 * (n0 + 2) + 20)), fun m hm n ξ hξ N hmN hJ hnN Δ hΔ l hin hj hdeep => ?_⟩
  have hm1' : m1 ≤ m := le_trans (le_max_left _ _) hm
  have hm2' : m2 ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
  have hm3' : 10 * (n0 + 2) + 20 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
  set θ := taoθ n ξ with hθ
  set φ : ℤ → ℤ → ℝ := fun a b => taoθ n ξ (a + 1) (b + 3) with hφ
  set τ := m - m / 10 with hτ
  set j : ℤ := ((N - m : ℕ) : ℤ) with hjdef
  have hls : l ≤ Δ.2.1 := hin.2.1
  set s := (Δ.2.1 - l).toNat with hsdef
  have hsl : (s : ℤ) = Δ.2.1 - l := by omega
  have hs0 : s0 ≤ s := by
    have h1 := hm2 m hm2'
    have h2 : (s0 : ℝ) < s := by
      have : ((s : ℤ) : ℝ) = Δ.2.1 - l := by exact_mod_cast hsl
      push_cast at this; linarith
    exact_mod_cast h2.le
  -- the depth bound
  have hjs : 1 ≤ Δ.1 := hΔ.1
  have hjsj : Δ.1 ≤ j := hin.1
  have hjsn : 2 * (Δ.1 - 1) < n := by
    have : j ≤ N := by rw [hjdef]; omega
    omega
  have hin' : InTri Δ.1 Δ.2.1 |taoθ n ξ Δ.1 Δ.2.1| ε (j, l) := by rw [← hΔ.2.1]; refine hin
  have hdepth := tao_tri_depth hξ (by linarith) hjs hjsn hin'
  have hsd : 100 * s ≤ 317 * (m + 1) := by
    have : ((n + 1 : ℕ) / 2 : ℕ) ≤ N := hnN
    have hj' : j = (N : ℤ) - m := by rw [hjdef]; omega
    rw [hj'] at hdepth
    have : (100 * (s : ℤ)) ≤ 317 * ((m : ℤ) + 1) := by
      rw [hsl]; push_cast at hdepth ⊢
      have h2 : (((n + 1) / 2 : ℕ) : ℤ) ≤ N := by exact_mod_cast this
      omega
    omega
  -- P4
  have hjK : j + τ ≤ N := by
    have : N - m + (m - m / 10) ≤ N := by omega
    rw [hjdef]; exact_mod_cast this
  have hP4' := hP4 s hs0 hξ hε hRε hR1 (J := N) hJ Δ hΔ j l (by rw [hjdef]; exact_mod_cast hj) hin hsl τ hjK
  have hlate : (∑' p : ℕ × ℕ, if τ < p.1 + n0 then P (FP s p.1 p.2) else 0) ≤ ENNReal.ofReal (β / 3) := by
    have h := hm1 m hm1' s hsd
    simp only [pow_zero, mul_one] at h
    refine le_trans ?_ h
    rw [ENNReal.tsum_prod (f := fun a b => if τ < a + n0 then P (FP s a b) else 0)]
    refine ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun b => ?_
    by_cases ha : τ < a + n0
    · rw [if_pos ha, if_pos (by omega)]
    · rw [if_neg ha]; refine zero_le
  have hset : {ω | wcount ε φ τ j l (R τ ω) ≤ K0} = {ω | cntW θ ε τ (j, l) ω ≤ K0} := by
    ext ω; simp only [Set.mem_ofPred_eq, wcount_eq_cntW θ φ (fun a b => rfl) ε τ j l ω]
  have hPr : (P {ω | wcount ε φ τ j l (R τ ω) ≤ K0}).toReal ≤ 2 * (β / 3) := by
    rw [hset]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine hP4'.trans ?_
    rw [show 2 * (β / 3) = β / 3 + β / 3 by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
  have hQ := QG_le_few_white hε.le hε1 φ τ j l K0
  linarith

/-! ## Case 3 of Proposition 7.8 (`SESSION 533`) -/

/-- `(3/4)^{⌊m/10⌋/2} + 2(3/4)^{⌊m/10⌋} ≤ m^{−A}` for large `m`. -/
theorem exists_exp_tail_le (A : ℕ) : ∃ m3 : ℕ, ∀ m, m3 ≤ m →
    (3 / 4 : ℝ) ^ ((m / 10) / 2) + 2 * (3 / 4) ^ (m / 10) ≤ (1 / (m : ℝ)) ^ A := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one A (r := (3 / 4 : ℝ)) (by norm_num [abs_of_pos])
  have hc : 0 < 1 / (3 * (40 : ℝ) ^ A) := by positivity
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp (ht.eventually (ge_mem_nhds hc))
  refine ⟨40 * (k0 + 1), fun m hm => ?_⟩
  set k := (m / 10) / 2 with hk
  have hk1 : k0 + 1 ≤ k := by omega
  have hkpos : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hmk : (m : ℝ) ≤ 40 * k := by
    have : m ≤ 40 * k := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have h1 : (3 / 4 : ℝ) ^ (m / 10) ≤ (3 / 4) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : (k : ℝ) ^ A * (3 / 4) ^ k ≤ 1 / (3 * 40 ^ A) := hk0 k (by omega)
  have h3 : (1 / (40 * (k : ℝ))) ^ A ≤ (1 / (m : ℝ)) ^ A := by
    gcongr
  have h4 : 3 * (3 / 4 : ℝ) ^ k ≤ (1 / (40 * (k : ℝ))) ^ A := by
    rw [one_div_pow, mul_pow, le_div_iff₀ (by positivity)]
    have : (3 : ℝ) * (3 / 4) ^ k * (40 ^ A * k ^ A) = 3 * 40 ^ A * (k ^ A * (3 / 4) ^ k) := by ring
    rw [this]
    calc 3 * 40 ^ A * ((k : ℝ) ^ A * (3 / 4) ^ k) ≤ 3 * 40 ^ A * (1 / (3 * 40 ^ A)) := by gcongr
      _ = 1 := by field_simp
  linarith

/-- **Case 3 of Proposition 7.8.** At a point `(N − m, l)` of Tao's triangle family with depth `> m/log² m`, the induction hypothesis
`hM` on `(N − m, N]` gives `Qt ε φ N (N − m) l ≤ m^{−A} M` for all large `m`, where `φ a b = taoθ(a+1, b+3)`. -/
theorem Qt_case3 : ∃ R0 : ℕ, ∀ R, R0 ≤ R → ∀ (A : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → (18 : ℝ) ^ R * ε ≤ 1 / 100 → 1 ≤ R →
    ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∀ {n : ℕ} {ξ : ZMod (3 ^ n)}, ¬ 3 ∣ ξ.val → ∀ N : ℕ, m ≤ N →
      2 * ((N : ℤ) - 1) < n → (n + 1) / 2 ≤ N → ∀ {M : ℝ},
      (∀ (j' : ℕ) (l' : ℤ), N - m < j' → j' ≤ N →
        (max ((N : ℝ) - j') 1) ^ A * Qt ε (fun a b => taoθ n ξ (a + 1) (b + 3)) N j' l' ≤ M) →
      ∀ Δ ∈ BlackTris (taoθ n ξ) ε R, ∀ l : ℤ, InTri Δ.1 Δ.2.1 Δ.2.2 ε (((N - m : ℕ) : ℤ), l) → 1 ≤ N - m →
      (m : ℝ) / Real.log m ^ 2 < Δ.2.1 - l →
      Qt ε (fun a b => taoθ n ξ (a + 1) (b + 3)) N (N - m) l ≤ (1 / m) ^ A * M := by
  obtain ⟨R0, hC3⟩ := case3_first
  refine ⟨R0, fun Rp hR A ε hε hε1 hRε hR1 => ?_⟩
  set β : ℝ := (1 / 22 : ℝ) ^ A / 2 with hβdef
  have hβ : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 2 := by
    have : (1 / 22 : ℝ) ^ A ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [hβdef]; linarith
  obtain ⟨m1, hm1⟩ := hC3 Rp hR hε hε1 hRε hR1 hβ
  obtain ⟨m3, hm3⟩ := exists_exp_tail_le A
  refine ⟨max m1 (max m3 200), fun m hm n ξ hξ N hmN hJ hnN M hM Δ hΔ l hin hj hdeep => ?_⟩
  have hm1' : m1 ≤ m := le_trans (le_max_left _ _) hm
  have hm3' : m3 ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
  have hm200 : 200 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
  set φ : ℤ → ℤ → ℝ := fun a b => taoθ n ξ (a + 1) (b + 3) with hφ
  set τ := m - m / 10 with hτ
  have hMhalf : 1 / 2 ≤ M := half_le_of_hM hε.le hε1 (by omega) hM hmN
  have hM0 : 0 ≤ M := by linarith
  -- the first factor
  have hfirst := hm1 m hm1' hξ N hmN hJ hnN Δ hΔ l hin hj hdeep
  -- the rest
  set K2 := m / 10 with hK2
  set Bnd : ℝ := M * (2 / (K2 : ℝ)) ^ A + M * (3 / 4) ^ (K2 / 2) + (3 / 4) ^ K2 with hBnd
  have hrest : ∀ l'' : ℤ, QG ε φ (m - τ) (((N - m : ℕ) : ℤ) + τ) l'' ≤ Bnd := by
    intro l''
    have h := QG_rest_le hε.le hε1 φ hM0 hM (j'' := N - m + τ) (by omega) (by omega) l''
    have e1 : N - (N - m + τ) = K2 := by omega
    have e2 : (((N - m + τ : ℕ)) : ℤ) = ((N - m : ℕ) : ℤ) + τ := by push_cast; ring
    have e3 : m - τ = K2 := by omega
    rw [e1, e2] at h
    rw [e3]; refine h
  have hsplit := QG_le_mul_sup hε.le hε1 φ τ m (((N - m : ℕ) : ℤ)) l (by omega) hrest
  -- `Qt ≤ QG`
  have hQt : Qt ε φ N (N - m) l ≤ QG ε φ m (((N - m : ℕ) : ℤ)) l := by
    unfold Qt
    rw [show N - (N - m) = m by omega]
    have hcw := cw_bounds hε.le hε1 φ ((((N - m : ℕ) : ℤ)) - 1) (l - 3)
    have hQ0 := (QG_bounds hε.le hε1 φ m (((N - m : ℕ) : ℤ)) l).1
    nlinarith
  have hQτ0 := (QG_bounds hε.le hε1 φ τ (((N - m : ℕ) : ℤ)) l).1
  -- arithmetic
  have hK2 : (m : ℝ) ≤ 11 * K2 := by
    have : m ≤ 11 * K2 := by omega
    exact_mod_cast this
  have hK2pos : (0 : ℝ) < K2 := by
    have : 0 < K2 := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hpow : (1 / 22 : ℝ) ^ A * (2 / (K2 : ℝ)) ^ A ≤ (1 / m) ^ A := by
    rw [← mul_pow]
    gcongr
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) hmpos]
    linarith
  have htail := hm3 m hm3'
  have hB0 : 0 ≤ Bnd := by positivity
  have hfirst' : QG ε φ τ (((N - m : ℕ) : ℤ)) l * Bnd ≤ β * Bnd := mul_le_mul_of_nonneg_right hfirst hB0
  have hb1 : β * (M * (2 / (K2 : ℝ)) ^ A) ≤ (1 / 2) * ((1 / m) ^ A * M) := by
    rw [hβdef]
    have : (1 / 22 : ℝ) ^ A / 2 * (M * (2 / ↑K2) ^ A) = (1 / 2) * (((1 / 22) ^ A * (2 / ↑K2) ^ A) * M) := by ring
    rw [this]; gcongr
  have hb2 : β * (M * (3 / 4) ^ (K2 / 2) + (3 / 4) ^ K2) ≤ (1 / 2) * ((1 / m) ^ A * M) := by
    have h34 : (0 : ℝ) ≤ (3 / 4) ^ K2 := by positivity
    have h34' : (0 : ℝ) ≤ (3 / 4) ^ (K2 / 2) := by positivity
    have hlt : M * (3 / 4) ^ (K2 / 2) + (3 / 4) ^ K2 ≤ M * ((3 / 4) ^ (K2 / 2) + 2 * (3 / 4) ^ K2) := by nlinarith
    calc β * (M * (3 / 4) ^ (K2 / 2) + (3 / 4) ^ K2) ≤ (1 / 2) * (M * ((3 / 4) ^ (K2 / 2) + 2 * (3 / 4) ^ K2)) := by
          gcongr
      _ ≤ (1 / 2) * (M * (1 / m) ^ A) := by gcongr
      _ = (1 / 2) * ((1 / m) ^ A * M) := by ring
  calc Qt ε φ N (N - m) l ≤ QG ε φ m (((N - m : ℕ) : ℤ)) l := hQt
    _ ≤ QG ε φ τ (((N - m : ℕ) : ℤ)) l * Bnd := hsplit
    _ ≤ β * Bnd := hfirst'
    _ = β * (M * (2 / (K2 : ℝ)) ^ A) + β * (M * (3 / 4) ^ (K2 / 2) + (3 / 4) ^ K2) := by rw [hBnd]; ring
    _ ≤ (1 / 2) * ((1 / m) ^ A * M) + (1 / 2) * ((1 / m) ^ A * M) := add_le_add hb1 hb2
    _ = (1 / m) ^ A * M := by ring

/-! ## Case 3 with `φ = taoθ`, matching Case 2's convention (`SESSION 534`) -/

/-- `wcount` with `φ = θ` itself counts `θ`'s white renewal points from `(j − 1, l − 3)`. -/
theorem wcount_eq_cntW_self (θ : ℤ → ℤ → ℝ) (ε : ℝ) (K : ℕ) (j l : ℤ) (ω : ℕ → ℕ) :
    wcount ε θ K j l (R K ω) = cntW θ ε K (j - 1, l - 3) ω := by
  rw [wcount_eq_cntW (fun a b => θ (a - 1) (b - 3)) θ (fun a b => by simp) ε K j l ω]
  unfold cntW
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [show j + ((i + 1 : ℕ) : ℤ) - 1 = j - 1 + ((i + 1 : ℕ) : ℤ) by ring,
    show l + (B (i + 1) ω : ℤ) - 3 = l - 3 + (B (i + 1) ω : ℤ) by ring]

/-- **Case 3, first factor, with `φ = taoθ`.** At the θ-point `(N − m − 1, l − 3)` of Tao's family with depth `> m/log² m`,
`QG ε (taoθ n ξ) (m − ⌊m/10⌋) (N − m) l ≤ β` for all large `m`. -/
theorem case3_first_tao : ∃ R0 : ℕ, ∀ R, R0 ≤ R → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → (18 : ℝ) ^ R * ε ≤ 1 / 100 → 1 ≤ R →
    ∀ {β : ℝ}, 0 < β → ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∀ {n : ℕ} {ξ : ZMod (3 ^ n)}, ¬ 3 ∣ ξ.val → ∀ N : ℕ, m ≤ N →
      2 * ((N : ℤ) - 1) < n → (n + 1) / 2 ≤ N → ∀ Δ ∈ BlackTris (taoθ n ξ) ε R, ∀ l : ℤ,
      InTri Δ.1 Δ.2.1 Δ.2.2 ε (((N - m : ℕ) : ℤ) - 1, l - 3) → 1 ≤ ((N - m : ℕ) : ℤ) - 1 →
      (m : ℝ) / Real.log m ^ 2 < Δ.2.1 - (l - 3) →
      QG ε (taoθ n ξ) (m - m / 10) ((N - m : ℕ) : ℤ) l ≤ β := by
  obtain ⟨R0, hP⟩ := P4_tao
  refine ⟨R0, fun Rp hR ε hε hε1 hRε hR1 β hβ => ?_⟩
  have hy0 : 0 ≤ 1 - 2 * ε ^ 2 := by nlinarith
  have hy1 : 1 - 2 * ε ^ 2 < 1 := by nlinarith
  obtain ⟨K0, hK0⟩ := exists_pow_lt_of_lt_one (show 0 < β / 3 by positivity) hy1
  have hK0' : (1 - 2 * ε ^ 2) ^ (K0 + 1) ≤ β / 3 :=
    le_trans (pow_le_pow_of_le_one hy0 hy1.le (by omega)) hK0.le
  obtain ⟨n0, s0, hP4⟩ := hP Rp hR K0 (ζ := β / 3) (by positivity)
  obtain ⟨m1, hm1⟩ := late_08_small 0 (c := β / 3) (by positivity)
  obtain ⟨m2, hm2⟩ := exists_div_log_sq_ge (s0 : ℝ)
  refine ⟨max m1 (max m2 (10 * (n0 + 3) + 30)), fun m hm n ξ hξ N hmN hJ hnN Δ hΔ l hin hj hdeep => ?_⟩
  have hm1' : m1 ≤ m := le_trans (le_max_left _ _) hm
  have hm2' : m2 ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
  have hm3' : 10 * (n0 + 3) + 30 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
  set θ := taoθ n ξ with hθ
  set τ := m - m / 10 with hτ
  set j0 : ℤ := ((N - m : ℕ) : ℤ) - 1 with hj0
  set l0 : ℤ := l - 3 with hl0
  have hls : l0 ≤ Δ.2.1 := hin.2.1
  set s := (Δ.2.1 - l0).toNat with hsdef
  have hsl : (s : ℤ) = Δ.2.1 - l0 := by omega
  have hs0 : s0 ≤ s := by
    have h1 := hm2 m hm2'
    have h2 : (s0 : ℝ) < s := by
      have : ((s : ℤ) : ℝ) = Δ.2.1 - l0 := by exact_mod_cast hsl
      have hl0r : ((l0 : ℤ) : ℝ) = (l : ℝ) - 3 := by rw [hl0]; push_cast; ring
      push_cast at this; linarith
    exact_mod_cast h2.le
  have hjs : 1 ≤ Δ.1 := hΔ.1
  have hjsj : Δ.1 ≤ j0 := hin.1
  have hjsn : 2 * (Δ.1 - 1) < n := by
    have : j0 ≤ N := by rw [hj0]; omega
    omega
  have hin' : InTri Δ.1 Δ.2.1 |taoθ n ξ Δ.1 Δ.2.1| ε (j0, l0) := by rw [← hΔ.2.1]; refine hin
  have hdepth := tao_tri_depth hξ (by linarith) hjs hjsn hin'
  have hsd : 100 * s ≤ 317 * ((m + 1) + 1) := by
    have h2 : (((n + 1) / 2 : ℕ) : ℤ) ≤ N := by exact_mod_cast hnN
    have hj' : j0 = (N : ℤ) - m - 1 := by rw [hj0]; omega
    rw [hj'] at hdepth
    have : (100 * (s : ℤ)) ≤ 317 * (((m : ℤ) + 1) + 1) := by
      rw [hsl]; push_cast at hdepth ⊢; omega
    omega
  have hjK : j0 + τ ≤ N := by
    have : N - m + (m - m / 10) ≤ N := by omega
    rw [hj0]; omega
  have hP4' := hP4 s hs0 hξ hε hRε hR1 (J := N) hJ Δ hΔ j0 l0 hj hin hsl τ hjK
  have hlate : (∑' p : ℕ × ℕ, if τ < p.1 + n0 then P (FP s p.1 p.2) else 0) ≤ ENNReal.ofReal (β / 3) := by
    have h := hm1 (m + 1) (by omega) s hsd
    simp only [pow_zero, mul_one] at h
    refine le_trans ?_ h
    rw [ENNReal.tsum_prod (f := fun a b => if τ < a + n0 then P (FP s a b) else 0)]
    refine ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun b => ?_
    by_cases ha : τ < a + n0
    · rw [if_pos ha, if_pos (by omega)]
    · rw [if_neg ha]; refine zero_le
  have hset : {ω | wcount ε θ τ ((N - m : ℕ) : ℤ) l (R τ ω) ≤ K0} = {ω | cntW θ ε τ (j0, l0) ω ≤ K0} := by
    ext ω; simp only [Set.mem_ofPred_eq, wcount_eq_cntW_self θ ε τ _ l ω, hj0, hl0]
  have hPr : (P {ω | wcount ε θ τ ((N - m : ℕ) : ℤ) l (R τ ω) ≤ K0}).toReal ≤ 2 * (β / 3) := by
    rw [hset]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine hP4'.trans ?_
    rw [show 2 * (β / 3) = β / 3 + β / 3 by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
  have hQ := QG_le_few_white hε.le hε1 θ τ ((N - m : ℕ) : ℤ) l K0
  linarith

/-- **Case 3 of Proposition 7.8, with `φ = taoθ`.** At a black point whose θ-point `(N − m − 1, l − 3)` lies in Tao's triangle family
with depth `> m/log² m`, the induction hypothesis `hM` on `(N − m, N]` gives `Qt ε (taoθ n ξ) N (N − m) l ≤ m^{−A} M` for all large `m`. -/
theorem Qt_case3_tao : ∃ R0 : ℕ, ∀ R, R0 ≤ R → ∀ (A : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → (18 : ℝ) ^ R * ε ≤ 1 / 100 → 1 ≤ R →
    ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∀ {n : ℕ} {ξ : ZMod (3 ^ n)}, ¬ 3 ∣ ξ.val → ∀ N : ℕ, m ≤ N →
      2 * ((N : ℤ) - 1) < n → (n + 1) / 2 ≤ N → ∀ {M : ℝ},
      (∀ (j' : ℕ) (l' : ℤ), N - m < j' → j' ≤ N →
        (max ((N : ℝ) - j') 1) ^ A * Qt ε (taoθ n ξ) N j' l' ≤ M) →
      ∀ Δ ∈ BlackTris (taoθ n ξ) ε R, ∀ l : ℤ, InTri Δ.1 Δ.2.1 Δ.2.2 ε (((N - m : ℕ) : ℤ) - 1, l - 3) →
      1 ≤ ((N - m : ℕ) : ℤ) - 1 → (m : ℝ) / Real.log m ^ 2 < Δ.2.1 - (l - 3) →
      Qt ε (taoθ n ξ) N (N - m) l ≤ (1 / m) ^ A * M := by
  obtain ⟨R0, hC3⟩ := case3_first_tao
  refine ⟨R0, fun Rp hR A ε hε hε1 hRε hR1 => ?_⟩
  set β : ℝ := (1 / 22 : ℝ) ^ A / 2 with hβdef
  have hβ : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 2 := by
    have : (1 / 22 : ℝ) ^ A ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [hβdef]; linarith
  obtain ⟨m1, hm1⟩ := hC3 Rp hR hε hε1 hRε hR1 hβ
  obtain ⟨m3, hm3⟩ := exists_exp_tail_le A
  refine ⟨max m1 (max m3 200), fun m hm n ξ hξ N hmN hJ hnN M hM Δ hΔ l hin hj hdeep => ?_⟩
  have hm1' : m1 ≤ m := le_trans (le_max_left _ _) hm
  have hm3' : m3 ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
  have hm200 : 200 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
  set φ : ℤ → ℤ → ℝ := taoθ n ξ with hφ
  set τ := m - m / 10 with hτ
  have hMhalf : 1 / 2 ≤ M := half_le_of_hM hε.le hε1 (by omega) hM hmN
  have hM0 : 0 ≤ M := by linarith
  -- the first factor
  have hfirst := hm1 m hm1' hξ N hmN hJ hnN Δ hΔ l hin hj hdeep
  -- the rest
  set K2 := m / 10 with hK2
  set Bnd : ℝ := M * (2 / (K2 : ℝ)) ^ A + M * (3 / 4) ^ (K2 / 2) + (3 / 4) ^ K2 with hBnd
  have hrest : ∀ l'' : ℤ, QG ε φ (m - τ) (((N - m : ℕ) : ℤ) + τ) l'' ≤ Bnd := by
    intro l''
    have h := QG_rest_le hε.le hε1 φ hM0 hM (j'' := N - m + τ) (by omega) (by omega) l''
    have e1 : N - (N - m + τ) = K2 := by omega
    have e2 : (((N - m + τ : ℕ)) : ℤ) = ((N - m : ℕ) : ℤ) + τ := by push_cast; ring
    have e3 : m - τ = K2 := by omega
    rw [e1, e2] at h
    rw [e3]; refine h
  have hsplit := QG_le_mul_sup hε.le hε1 φ τ m (((N - m : ℕ) : ℤ)) l (by omega) hrest
  -- `Qt ≤ QG`
  have hQt : Qt ε φ N (N - m) l ≤ QG ε φ m (((N - m : ℕ) : ℤ)) l := by
    unfold Qt
    rw [show N - (N - m) = m by omega]
    have hcw := cw_bounds hε.le hε1 φ ((((N - m : ℕ) : ℤ)) - 1) (l - 3)
    have hQ0 := (QG_bounds hε.le hε1 φ m (((N - m : ℕ) : ℤ)) l).1
    nlinarith
  have hQτ0 := (QG_bounds hε.le hε1 φ τ (((N - m : ℕ) : ℤ)) l).1
  -- arithmetic
  have hK2 : (m : ℝ) ≤ 11 * K2 := by
    have : m ≤ 11 * K2 := by omega
    exact_mod_cast this
  have hK2pos : (0 : ℝ) < K2 := by
    have : 0 < K2 := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hpow : (1 / 22 : ℝ) ^ A * (2 / (K2 : ℝ)) ^ A ≤ (1 / m) ^ A := by
    rw [← mul_pow]
    gcongr
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) hmpos]
    linarith
  have htail := hm3 m hm3'
  have hB0 : 0 ≤ Bnd := by positivity
  have hfirst' : QG ε φ τ (((N - m : ℕ) : ℤ)) l * Bnd ≤ β * Bnd := mul_le_mul_of_nonneg_right hfirst hB0
  have hb1 : β * (M * (2 / (K2 : ℝ)) ^ A) ≤ (1 / 2) * ((1 / m) ^ A * M) := by
    rw [hβdef]
    have : (1 / 22 : ℝ) ^ A / 2 * (M * (2 / ↑K2) ^ A) = (1 / 2) * (((1 / 22) ^ A * (2 / ↑K2) ^ A) * M) := by ring
    rw [this]; gcongr
  have hb2 : β * (M * (3 / 4) ^ (K2 / 2) + (3 / 4) ^ K2) ≤ (1 / 2) * ((1 / m) ^ A * M) := by
    have h34 : (0 : ℝ) ≤ (3 / 4) ^ K2 := by positivity
    have h34' : (0 : ℝ) ≤ (3 / 4) ^ (K2 / 2) := by positivity
    have hlt : M * (3 / 4) ^ (K2 / 2) + (3 / 4) ^ K2 ≤ M * ((3 / 4) ^ (K2 / 2) + 2 * (3 / 4) ^ K2) := by nlinarith
    calc β * (M * (3 / 4) ^ (K2 / 2) + (3 / 4) ^ K2) ≤ (1 / 2) * (M * ((3 / 4) ^ (K2 / 2) + 2 * (3 / 4) ^ K2)) := by
          gcongr
      _ ≤ (1 / 2) * (M * (1 / m) ^ A) := by gcongr
      _ = (1 / 2) * ((1 / m) ^ A * M) := by ring
  calc Qt ε φ N (N - m) l ≤ QG ε φ m (((N - m : ℕ) : ℤ)) l := hQt
    _ ≤ QG ε φ τ (((N - m : ℕ) : ℤ)) l * Bnd := hsplit
    _ ≤ β * Bnd := hfirst'
    _ = β * (M * (2 / (K2 : ℝ)) ^ A) + β * (M * (3 / 4) ^ (K2 / 2) + (3 / 4) ^ K2) := by rw [hBnd]; ring
    _ ≤ (1 / 2) * ((1 / m) ^ A * M) + (1 / 2) * ((1 / m) ^ A * M) := add_le_add hb1 hb2
    _ = (1 / m) ^ A * M := by ring

/-! ## The step of Proposition 7.8 (`SESSION 535`) -/

/-- The white window of Case 2 holds for any `BlackTris` member containing the point. -/
theorem blackTris_window_white {θ : ℤ → ℤ → ℝ} {ε : ℝ} {R : ℕ} {Δ : ℤ × ℤ × ℝ} (hΔ : Δ ∈ BlackTris θ ε R) {j l : ℤ}
    (hin : InTri Δ.1 Δ.2.1 Δ.2.2 ε (j, l)) (hj : 1 ≤ j) :
    ∀ j' l' : ℕ, j' ≤ 3 * (Δ.2.1 - l).toNat / 10 + R → Δ.2.1 < l + l' → l + l' ≤ Δ.2.1 + R →
      ε < |θ (j + j') (l + l')| := by
  intro j' l' hj' hl1 hl2
  have ht : 0 ≤ Δ.2.2 := by rw [hΔ.2.1]; refine abs_nonneg _
  obtain ⟨hnot, hnear⟩ := window_near_tri (R := R) ht hin hj' hl1 hl2
  have := hΔ.2.2.2 (j + j', l + l') (by simp only; omega) hnot hnear
  simpa using this

/-- **The step of Proposition 7.8.** For Tao's phase, at every point `(N − m, l)` with `N − m ≥ 2`, the induction hypothesis on
`(N − m, N]` gives `Qt ≤ m^{−A} M` for all large `m`: Case 1 at white points, and Case 2 or 3 at black points by triangle depth. -/
theorem Qt_step_tao : ∃ R0 : ℕ, ∀ R, R0 ≤ R → 1 ≤ R → ∀ (A : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → (18 : ℝ) ^ R * ε ≤ 1 / 100 →
    ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∀ {n : ℕ} {ξ : ZMod (3 ^ n)}, ¬ 3 ∣ ξ.val → ∀ N : ℕ, m ≤ N →
      2 * ((N : ℤ) - 1) < n → (n + 1) / 2 ≤ N → ∀ {M : ℝ},
      (∀ (j' : ℕ) (l' : ℤ), N - m < j' → j' ≤ N → (max ((N : ℝ) - j') 1) ^ A * Qt ε (taoθ n ξ) N j' l' ≤ M) →
      ∀ l : ℤ, 2 ≤ N - m → Qt ε (taoθ n ξ) N (N - m) l ≤ (1 / m) ^ A * M := by
  obtain ⟨R2, hC2⟩ := Qt_case2_large
  obtain ⟨R3, hC3⟩ := Qt_case3_tao
  refine ⟨max R2 R3, fun Rp hR hR1 A ε hε hε1 hRε => ?_⟩
  obtain ⟨m1, hm1⟩ := case1_params A hε
  obtain ⟨m2, hm2⟩ := hC2 Rp (le_trans (le_max_left _ _) hR) A hε hε1
  obtain ⟨m3, hm3⟩ := hC3 Rp (le_trans (le_max_right _ _) hR) A hε hε1 hRε hR1
  refine ⟨max m1 (max m2 m3), fun m hm n ξ hξ N hmN hJ hnN M hM l hj2 => ?_⟩
  have hm1' : m1 ≤ m := le_trans (le_max_left _ _) hm
  have hm2' : m2 ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
  have hm3' : m3 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
  obtain ⟨hm2le, ht, hm2b⟩ := hm1 m hm1'
  have hMhalf : 1 / 2 ≤ M := half_le_of_hM hε.le hε1 (by omega) hM hmN
  set θ := taoθ n ξ with hθ
  set j0 : ℤ := ((N - m : ℕ) : ℤ) - 1 with hj0
  have hj01 : 1 ≤ j0 := by rw [hj0]; omega
  have hj0N : j0 ≤ N := by rw [hj0]; omega
  by_cases hw : ε < |θ j0 (l - 3)|
  · -- Case 1
    have h := Qt_case1_white hε.le hε1 θ hm2le hmN A ht hm2b hM l hw
    have hpos : 0 ≤ (1 / (m : ℝ)) ^ A * M := by positivity
    have : (1 - ε ^ 2 / 2) * (1 / (m : ℝ)) ^ A * M ≤ (1 / m) ^ A * M := by nlinarith [sq_nonneg ε]
    linarith
  · push Not at hw
    obtain ⟨js, ls, hjs, -, -, hinT, hbl, hwh⟩ := tao_black_triangle hξ hε hRε hR1 hJ hj01 hj0N hw
    set Δ : ℤ × ℤ × ℝ := (js, ls, |θ js ls|) with hΔdef
    have hΔ : Δ ∈ BlackTris θ ε Rp := ⟨hjs, rfl, hbl, hwh⟩
    have hin : InTri Δ.1 Δ.2.1 Δ.2.2 ε (j0, l - 3) := hinT
    have hls : l - 3 ≤ ls := hinT.2.1
    by_cases hd : (((ls - (l - 3)).toNat : ℕ) : ℝ) ≤ m / Real.log m ^ 2
    · -- Case 2
      refine hm2 m hm2' θ N hmN hM l ls hls hd ?_
      intro j' l' hj' hl1 hl2
      refine blackTris_window_white hΔ hin hj01 j' l' hj' hl1 hl2
    · -- Case 3
      push Not at hd
      have hd' : (m : ℝ) / Real.log m ^ 2 < Δ.2.1 - (l - 3) := by
        have e : (((ls - (l - 3)).toNat : ℕ) : ℝ) = ((ls - (l - 3) : ℤ) : ℝ) := by
          rw [show (((ls - (l - 3)).toNat : ℕ) : ℝ) = (((ls - (l - 3)).toNat : ℤ) : ℝ) by norm_cast,
            Int.toNat_of_nonneg (by omega)]
        rw [e] at hd; push_cast at hd; simpa [hΔdef] using hd
      refine hm3 m hm3' hξ N hmN hJ hnN hM Δ hΔ l hin hj01 hd'

/-! ## Tao's Proposition 7.8, (7.41), for Tao's phase (`SESSION 536`) -/

theorem Qt_bounds {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) (N j : ℕ) (l : ℤ) :
    0 ≤ Qt ε φ N j l ∧ Qt ε φ N j l ≤ 1 := by
  unfold Qt
  have h1 := cw_bounds hε hε1 φ ((j : ℤ) - 1) (l - 3)
  have h2 := QG_bounds hε hε1 φ (N - j) j l
  refine ⟨mul_nonneg h1.1 h2.1, ?_⟩
  nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- **Tao's Proposition 7.8, (7.41), for Tao's phase.** There is `R₀` such that for `R ≥ R₀`, every `A`, and `ε` small
(`18^R ε ≤ 1/100`), a constant `C` bounds `max(N − j, 1)^A · Qt ε (taoθ n ξ) N j l` uniformly over `n, ξ` with `3 ∤ ξ`,
`N` with `2(N−1) < n ≤ 2N`, `2 ≤ j ≤ N`, and `l`. -/
theorem prop78_tao : ∃ R0 : ℕ, ∀ R, R0 ≤ R → 1 ≤ R → ∀ (A : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → (18 : ℝ) ^ R * ε ≤ 1 / 100 →
    ∃ C : ℝ, ∀ {n : ℕ} {ξ : ZMod (3 ^ n)}, ¬ 3 ∣ ξ.val → ∀ N : ℕ, 2 * ((N : ℤ) - 1) < n → (n + 1) / 2 ≤ N →
      ∀ j : ℕ, 2 ≤ j → j ≤ N → ∀ l : ℤ, (max ((N : ℝ) - j) 1) ^ A * Qt ε (taoθ n ξ) N j l ≤ C := by
  obtain ⟨R0, hS⟩ := Qt_step_tao
  refine ⟨R0, fun Rp hR hR1 A ε hε hε1 hRε => ?_⟩
  obtain ⟨m0, hm0⟩ := hS Rp hR hR1 A hε hε1 hRε
  set C : ℝ := ((m0 : ℝ) + 1) ^ A with hC
  have hC1 : 1 ≤ C := one_le_pow₀ (by linarith [(Nat.cast_nonneg m0 : (0 : ℝ) ≤ m0)])
  refine ⟨C, ?_⟩
  intro n ξ hξ N hJ hnN
  -- the bound on `(N − m, N]`, by induction on `m`
  have key : ∀ m, m ≤ N - 1 → ∀ (j' : ℕ) (l' : ℤ), N - m < j' → j' ≤ N →
      (max ((N : ℝ) - j') 1) ^ A * Qt ε (taoθ n ξ) N j' l' ≤ C := by
    intro m
    induction m with
    | zero => intro _ j' l' h1 h2; omega
    | succ m ih =>
      intro hm j' l' h1 h2
      by_cases hj' : N - m < j'
      · refine ih (by omega) j' l' hj' h2
      have hjeq : j' = N - m := by omega
      subst hjeq
      have hQ := Qt_bounds hε.le hε1 (taoθ n ξ) N (N - m) l'
      have hcast : ((N : ℝ) - ((N - m : ℕ) : ℝ)) = m := by
        rw [Nat.cast_sub (by omega)]; ring
      rw [hcast]
      by_cases hsmall : m < max m0 1
      · -- small `m`: `Qt ≤ 1`
        have hmax : max (m : ℝ) 1 ≤ (m0 : ℝ) + 1 := by
          refine max_le ?_ (by linarith [(Nat.cast_nonneg m0 : (0 : ℝ) ≤ m0)])
          have : m ≤ m0 := by omega
          have : (m : ℝ) ≤ m0 := by exact_mod_cast this
          linarith
        calc (max (m : ℝ) 1) ^ A * Qt ε (taoθ n ξ) N (N - m) l' ≤ (max (m : ℝ) 1) ^ A * 1 := by
              gcongr; refine hQ.2
          _ ≤ C := by rw [mul_one, hC]; gcongr
      · -- large `m`: the step
        push Not at hsmall
        have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hsmall
        have hm0' : m0 ≤ m := le_trans (le_max_left _ _) hsmall
        have hstep := hm0 m hm0' hξ N (by omega) hJ hnN (M := C) (fun j'' l'' h1 h2 => ih (by omega) j'' l'' h1 h2) l'
          (by omega)
        have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        rw [max_eq_left hmr]
        calc (m : ℝ) ^ A * Qt ε (taoθ n ξ) N (N - m) l' ≤ (m : ℝ) ^ A * ((1 / m) ^ A * C) := by gcongr
          _ = C := by
            rw [← mul_assoc, ← mul_pow, mul_one_div_cancel (by positivity), one_pow, one_mul]
  intro j hj2 hjN l
  refine key (N - j + 1) (by omega) j l (by omega) hjN

/-! ## Tao's (7.37) on the full strip, row `1` included (`SESSION 537`) -/

/-- Row `1` from row `2`: `Qt(N, 1, l) ≤ 2·sup_{l'} Qt(N, 2, l')`, one step of Tao's (7.35). -/
theorem Qt_row_one {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) {N : ℕ} (hN : 2 ≤ N) {c : ℝ}
    (hc : ∀ l' : ℤ, Qt ε φ N 2 l' ≤ c) (l : ℤ) : Qt ε φ N 1 l ≤ 2 * c := by
  have hcw := cw_bounds hε hε1 φ (((1 : ℕ) : ℤ) - 1) (l - 3)
  have hQG1 := QG_bounds hε hε1 φ (N - 1) ((1 : ℕ) : ℤ) l
  have hc0 : 0 ≤ c := le_trans (Qt_bounds hε hε1 φ N 2 0).1 (hc 0)
  have h1 : Qt ε φ N 1 l ≤ QG ε φ (N - 1) ((1 : ℕ) : ℤ) l := by
    unfold Qt; nlinarith
  refine h1.trans ?_
  have hK : N - 1 = (N - 2) + 1 := by omega
  rw [hK, QG_succ_pascal hε hε1]
  -- each `QG` on row 2 is at most `2·Qt`, since `cw ≥ 1 − 2ε² ≥ 1/2`
  have hrow : ∀ b : ℕ, QG ε φ (N - 2) (((1 : ℕ) : ℤ) + 1) (l + b) ≤ 2 * c := by
    intro b
    have e : (((1 : ℕ) : ℤ) + 1) = ((2 : ℕ) : ℤ) := by norm_num
    have hQ := QG_bounds hε hε1 φ (N - 2) ((2 : ℕ) : ℤ) (l + b)
    have hq := hc (l + b)
    have hcw2 : 1 / 2 ≤ cw ε φ (((2 : ℕ) : ℤ) - 1) (l + b - 3) := by
      unfold cw; split_ifs <;> nlinarith
    unfold Qt at hq
    rw [e]
    have key : cw ε φ (((2 : ℕ) : ℤ) - 1) (l + b - 3) * QG ε φ (N - 2) ((2 : ℕ) : ℤ) (l + b) ≤ c := hq
    have hm := mul_le_mul_of_nonneg_right hcw2 hQ.1
    show QG ε φ (N - 2) ((2 : ℕ) : ℤ) (l + b) ≤ 2 * c
    calc QG ε φ (N - 2) ((2 : ℕ) : ℤ) (l + b) = 2 * (1 / 2 * QG ε φ (N - 2) ((2 : ℕ) : ℤ) (l + b)) := by ring
      _ ≤ 2 * (cw ε φ (((2 : ℕ) : ℤ) - 1) (l + b - 3) * QG ε φ (N - 2) ((2 : ℕ) : ℤ) (l + b)) := by gcongr
      _ ≤ 2 * c := by gcongr
  have hterm : ∀ b : ℕ, pascal b * cwb ε φ ((1 : ℕ) : ℤ) l b * QG ε φ (N - 2) (((1 : ℕ) : ℤ) + 1) (l + b) ≤
      pascal b * (2 * c) := by
    intro b
    have hw := cwb_bounds hε hε1 φ ((1 : ℕ) : ℤ) l b
    have hQ := QG_bounds hε hε1 φ (N - 2) (((1 : ℕ) : ℤ) + 1) (l + b)
    have hr := hrow b
    have hp := pascal_nonneg b
    have : cwb ε φ ((1 : ℕ) : ℤ) l b * QG ε φ (N - 2) (((1 : ℕ) : ℤ) + 1) (l + b) ≤ 2 * c := by nlinarith
    calc pascal b * cwb ε φ ((1 : ℕ) : ℤ) l b * QG ε φ (N - 2) (((1 : ℕ) : ℤ) + 1) (l + b)
        = pascal b * (cwb ε φ ((1 : ℕ) : ℤ) l b * QG ε φ (N - 2) (((1 : ℕ) : ℤ) + 1) (l + b)) := by ring
      _ ≤ pascal b * (2 * c) := by gcongr
  have hg := Riemann.Collatz.Tao.Hold.hasSum_pascal.mul_right (2 * c)
  have hnn : ∀ b : ℕ, 0 ≤ pascal b * cwb ε φ ((1 : ℕ) : ℤ) l b * QG ε φ (N - 2) (((1 : ℕ) : ℤ) + 1) (l + b) := by
    intro b
    have hw := cwb_bounds hε hε1 φ ((1 : ℕ) : ℤ) l b
    have hQ := QG_bounds hε hε1 φ (N - 2) (((1 : ℕ) : ℤ) + 1) (l + b)
    have hp := pascal_nonneg b
    refine mul_nonneg (mul_nonneg hp hw.1) hQ.1
  have hS := Summable.of_nonneg_of_le hnn hterm hg.summable
  refine (Summable.tsum_le_tsum hterm hS hg.summable).trans (le_of_eq ?_)
  rw [hg.tsum_eq, one_mul]

/-- **Tao's (7.37) on the full strip** for his phase: `max(N − j, 1)^A·Qt ε (taoθ n ξ) N j l ≤ C` for `1 ≤ j ≤ N`. Row `1` comes
from row `2` by `Qt_row_one`, at the cost of `2^{A+1}`. -/
theorem prop78_tao_all : ∃ R0 : ℕ, ∀ R, R0 ≤ R → 1 ≤ R → ∀ (A : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → (18 : ℝ) ^ R * ε ≤ 1 / 100 →
    ∃ C : ℝ, ∀ {n : ℕ} {ξ : ZMod (3 ^ n)}, ¬ 3 ∣ ξ.val → ∀ N : ℕ, 2 * ((N : ℤ) - 1) < n → (n + 1) / 2 ≤ N →
      ∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ l : ℤ, (max ((N : ℝ) - j) 1) ^ A * Qt ε (taoθ n ξ) N j l ≤ C := by
  obtain ⟨R0, hP⟩ := prop78_tao
  refine ⟨R0, fun Rp hR hR1 A ε hε hε1 hRε => ?_⟩
  obtain ⟨C, hC⟩ := hP Rp hR hR1 A hε hε1 hRε
  have hC0 : 0 ≤ C := by
    have h := hC (n := 3) (ξ := 1) (by decide) 2 (by norm_num) (by norm_num) 2 le_rfl le_rfl 0
    have hQ := Qt_bounds hε.le hε1 (taoθ 3 1) 2 2 0
    have : 0 ≤ (max ((2 : ℕ) - ((2 : ℕ) : ℝ)) 1) ^ A := by positivity
    nlinarith
  refine ⟨2 ^ (A + 1) * C + 1, ?_⟩
  intro n ξ hξ N hJ hnN j hj1 hjN l
  have hQ := Qt_bounds hε.le hε1 (taoθ n ξ) N j l
  by_cases hj2 : 2 ≤ j
  · have := hC hξ N hJ hnN j hj2 hjN l
    have : 0 ≤ 2 ^ (A + 1) * C := by positivity
    have h2C : C ≤ 2 ^ (A + 1) * C := le_mul_of_one_le_left hC0 (one_le_pow₀ (by norm_num))
    linarith
  have hj : j = 1 := by omega
  subst hj
  by_cases hN : N ≤ 1
  · have hN1 : N = 1 := by omega
    subst hN1
    simp only [Nat.cast_one, sub_self, zero_lt_one, max_eq_right_of_lt, one_pow, one_mul]
    have : 0 ≤ 2 ^ (A + 1) * C := by positivity
    linarith [hQ.2]
  push Not at hN
  set D : ℝ := (max ((N : ℝ) - 2) 1) ^ A with hD
  have hDpos : 0 < D := by positivity
  have hrow2 : ∀ l' : ℤ, Qt ε (taoθ n ξ) N 2 l' ≤ C / D := by
    intro l'
    have h := hC hξ N hJ hnN 2 le_rfl (by omega) l'
    push_cast at h
    rw [le_div_iff₀ hDpos, mul_comm]; refine h
  have h1 := Qt_row_one hε.le hε1 (taoθ n ξ) (by omega) hrow2 l
  have hmax : max ((N : ℝ) - ((1 : ℕ) : ℝ)) 1 ≤ 2 * max ((N : ℝ) - 2) 1 := by
    push_cast
    refine max_le ?_ ?_
    · have := le_max_left ((N : ℝ) - 2) 1
      have := le_max_right ((N : ℝ) - 2) 1
      linarith
    · have := le_max_right ((N : ℝ) - 2) 1
      linarith
  have hpow : (max ((N : ℝ) - ((1 : ℕ) : ℝ)) 1) ^ A ≤ 2 ^ A * D := by
    rw [hD, ← mul_pow]; gcongr
  calc (max ((N : ℝ) - ((1 : ℕ) : ℝ)) 1) ^ A * Qt ε (taoθ n ξ) N 1 l ≤ (2 ^ A * D) * (2 * (C / D)) := by
        gcongr
        · refine hQ.1
    _ = 2 ^ (A + 1) * C := by field_simp; ring
    _ ≤ 2 ^ (A + 1) * C + 1 := by linarith

/-! ## Tao's Proposition 1.17: Fourier decay of the Syracuse random variable (`SESSION 538`) -/

theorem summable_pascal_mul {g : ℕ → ℝ} (h0 : ∀ b, 0 ≤ g b) (h1 : ∀ b, g b ≤ 1) :
    Summable fun b => pascal b * g b :=
  Summable.of_nonneg_of_le (fun b => mul_nonneg (pascal_nonneg b) (h0 b))
    (fun b => by have := pascal_nonneg b; nlinarith [h1 b]) Riemann.Collatz.Tao.Hold.hasSum_pascal.summable

/-- One more step of the walk only lowers `QG`: `QG (K+1) ≤ QG K`, since the weights `cwb` are at most `1`. -/
theorem QG_succ_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) :
    ∀ (K : ℕ) (j l : ℤ), QG ε φ (K + 1) j l ≤ QG ε φ K j l
  | 0, j, l => by
    rw [QG_succ_pascal hε hε1]
    show _ ≤ (1 : ℝ)
    have hS : Summable fun b : ℕ => pascal b * (cwb ε φ j l b * QG ε φ 0 (j + 1) (l + b)) :=
      summable_pascal_mul (fun b => mul_nonneg (cwb_bounds hε hε1 φ j l b).1 (QG_bounds hε hε1 φ 0 _ _).1)
        (fun b => by
          have h1 := cwb_bounds hε hε1 φ j l b; have h2 := QG_bounds hε hε1 φ 0 (j + 1) (l + b); nlinarith)
    calc ∑' b : ℕ, pascal b * cwb ε φ j l b * QG ε φ 0 (j + 1) (l + b)
        = ∑' b : ℕ, pascal b * (cwb ε φ j l b * QG ε φ 0 (j + 1) (l + b)) := tsum_congr fun b => by ring
      _ ≤ ∑' b : ℕ, pascal b := by
          refine Summable.tsum_le_tsum (fun b => ?_) hS Riemann.Collatz.Tao.Hold.hasSum_pascal.summable
          have h1 := cwb_bounds hε hε1 φ j l b; have h2 := QG_bounds hε hε1 φ 0 (j + 1) (l + b)
          have hp := pascal_nonneg b
          have : cwb ε φ j l b * QG ε φ 0 (j + 1) (l + b) ≤ 1 := by nlinarith
          nlinarith
      _ = 1 := Riemann.Collatz.Tao.Hold.hasSum_pascal.tsum_eq
  | K + 1, j, l => by
    rw [QG_succ_pascal hε hε1 φ (K + 1), QG_succ_pascal hε hε1 φ K]
    have hS : ∀ K' : ℕ, Summable fun b : ℕ => pascal b * (cwb ε φ j l b * QG ε φ K' (j + 1) (l + b)) := fun K' =>
      summable_pascal_mul (fun b => mul_nonneg (cwb_bounds hε hε1 φ j l b).1 (QG_bounds hε hε1 φ K' _ _).1)
        (fun b => by
          have h1 := cwb_bounds hε hε1 φ j l b; have h2 := QG_bounds hε hε1 φ K' (j + 1) (l + b); nlinarith)
    calc ∑' b : ℕ, pascal b * cwb ε φ j l b * QG ε φ (K + 1) (j + 1) (l + b)
        = ∑' b : ℕ, pascal b * (cwb ε φ j l b * QG ε φ (K + 1) (j + 1) (l + b)) := tsum_congr fun b => by ring
      _ ≤ ∑' b : ℕ, pascal b * (cwb ε φ j l b * QG ε φ K (j + 1) (l + b)) := by
          refine Summable.tsum_le_tsum (fun b => ?_) (hS (K + 1)) (hS K)
          have h1 := cwb_bounds hε hε1 φ j l b
          have ih := QG_succ_le hε hε1 φ K (j + 1) (l + b)
          have hp := pascal_nonneg b
          gcongr
          · refine h1.1
      _ = ∑' b : ℕ, pascal b * cwb ε φ j l b * QG ε φ K (j + 1) (l + b) := tsum_congr fun b => by ring

theorem QG_anti {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (φ : ℤ → ℤ → ℝ) {K K' : ℕ} (h : K ≤ K') (j l : ℤ) :
    QG ε φ K' j l ≤ QG ε φ K j l := by
  induction K', h using Nat.le_induction with
  | base => rfl
  | succ K' _ ih => refine (QG_succ_le hε hε1 φ K' j l).trans ih

/-- **Fourier decay for Tao's value** (Tao's Prop 7.1/7.3 in our setting): for every `A`, a constant `C` bounds
`(n + 1)^A·‖χ_n(ζ)‖` over all `n` and all `ζ ∈ ℤ/3^n` with `3 ∤ ζ`. -/
theorem chiT_decay (A : ℕ) : ∃ C : ℝ, ∀ (n : ℕ) (ζ : ZMod (3 ^ n)), ¬ 3 ∣ ζ.val →
    ((n : ℝ) + 1) ^ A * ‖Riemann.Collatz.Tao.chiT n ζ‖ ≤ C := by
  obtain ⟨R0, hP⟩ := prop78_tao_all
  set Rr : ℕ := R0 + 1 with hRr
  have h18 : (1 : ℝ) ≤ 18 ^ Rr := one_le_pow₀ (by norm_num)
  set ε : ℝ := 1 / (100 * 18 ^ Rr) with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by
    rw [hεdef, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hRε : (18 : ℝ) ^ Rr * ε ≤ 1 / 100 := by
    rw [hεdef]; field_simp; norm_num
  obtain ⟨C, hC⟩ := hP Rr (by omega) (by omega) A hε hε1 hRε
  have hC0 : 0 ≤ C := by
    have h := hC (n := 1) (ξ := 1) (by decide) 1 (by norm_num) (by norm_num) 1 le_rfl le_rfl 0
    have hQ := Qt_bounds hε.le hε1 (taoθ 1 1) 1 1 0
    have : 0 ≤ (max ((1 : ℕ) - ((1 : ℕ) : ℝ)) 1) ^ A := by positivity
    nlinarith
  refine ⟨max (8 ^ A * (2 * C)) 1, fun n ζ hζ => ?_⟩
  have h1 := Riemann.Collatz.Tao.Black.norm_chiT_le_QG hε.le hε1 n ζ
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hQ := QG_bounds hε.le hε1 (taoθ 0 ζ) (0 / 2) 1 3
    simp only [Nat.cast_zero, zero_add, one_pow, one_mul]
    refine le_trans (h1.trans hQ.2) (le_max_right _ _)
  set N : ℕ := (n + 1) / 2 with hN
  have hN1 : 1 ≤ N := by omega
  have h2 : QG ε (taoθ n ζ) (n / 2) 1 3 ≤ QG ε (taoθ n ζ) (N - 1) 1 3 := QG_anti hε.le hε1 _ (by omega) 1 3
  have hcw : 1 / 2 ≤ cw ε (taoθ n ζ) (((1 : ℕ) : ℤ) - 1) (3 - 3) := by
    unfold cw; split_ifs <;> nlinarith
  have hQ := QG_bounds hε.le hε1 (taoθ n ζ) (N - 1) 1 3
  have h3 : QG ε (taoθ n ζ) (N - 1) 1 3 ≤ 2 * Qt ε (taoθ n ζ) N 1 3 := by
    unfold Qt
    have hm := mul_le_mul_of_nonneg_right hcw hQ.1
    have e : (((1 : ℕ) : ℤ)) = 1 := by norm_num
    rw [e] at hm ⊢
    calc QG ε (taoθ n ζ) (N - 1) 1 3 = 2 * (1 / 2 * QG ε (taoθ n ζ) (N - 1) 1 3) := by ring
      _ ≤ 2 * (cw ε (taoθ n ζ) (1 - 1) (3 - 3) * QG ε (taoθ n ζ) (N - 1) 1 3) := by gcongr
  have h4 := hC hζ N (by omega) (by omega) 1 le_rfl hN1 3
  have h2N : (n : ℝ) ≤ 2 * N := by
    have : n ≤ 2 * N := by omega
    exact_mod_cast this
  have hmax : (n : ℝ) + 1 ≤ 8 * max ((N : ℝ) - ((1 : ℕ) : ℝ)) 1 := by
    have ha := le_max_left ((N : ℝ) - ((1 : ℕ) : ℝ)) 1
    have hb := le_max_right ((N : ℝ) - ((1 : ℕ) : ℝ)) 1
    push_cast at ha hb ⊢
    by_cases h7 : n ≤ 7
    · have : (n : ℝ) ≤ 7 := by exact_mod_cast h7
      linarith
    · push Not at h7
      have : (8 : ℝ) ≤ n := by exact_mod_cast h7
      linarith
  have hpow : ((n : ℝ) + 1) ^ A ≤ 8 ^ A * (max ((N : ℝ) - ((1 : ℕ) : ℝ)) 1) ^ A := by
    rw [← mul_pow]; gcongr
  have hQt := Qt_bounds hε.le hε1 (taoθ n ζ) N 1 3
  have hnorm : ‖Riemann.Collatz.Tao.chiT n ζ‖ ≤ 2 * Qt ε (taoθ n ζ) N 1 3 := (h1.trans h2).trans h3
  refine le_trans ?_ (le_max_left _ _)
  calc ((n : ℝ) + 1) ^ A * ‖Riemann.Collatz.Tao.chiT n ζ‖
      ≤ (8 ^ A * (max ((N : ℝ) - ((1 : ℕ) : ℝ)) 1) ^ A) * (2 * Qt ε (taoθ n ζ) N 1 3) := by
        gcongr
    _ = 8 ^ A * (2 * ((max ((N : ℝ) - ((1 : ℕ) : ℝ)) 1) ^ A * Qt ε (taoθ n ζ) N 1 3)) := by ring
    _ ≤ 8 ^ A * (2 * C) := by gcongr

/-- **Tao's Proposition 1.17** (Fourier decay of the Syracuse random variable). -/
theorem syracFourierDecay : Riemann.Collatz.Tao.SyracFourierDecay := by
  intro A hA
  obtain ⟨C, hC⟩ := chiT_decay ⌈A⌉₊
  refine ⟨C, fun n hn ξ hξ => ?_⟩
  rw [Riemann.Collatz.Tao.syracChar_eq_chiT]
  have hζ : ¬ 3 ∣ ((ξ : ZMod (3 ^ n))).val := by
    intro h3
    refine hξ ?_
    have hv := ZMod.val_intCast (n := 3 ^ n) ξ
    have h3' : (3 : ℤ) ∣ (((ξ : ZMod (3 ^ n))).val : ℤ) := by exact_mod_cast h3
    rw [hv] at h3'
    have hm : (3 : ℤ) ∣ ((3 ^ n : ℕ) : ℤ) := by
      push_cast; refine dvd_pow_self 3 (by omega)
    have := Int.emod_add_mul_ediv ξ ((3 ^ n : ℕ) : ℤ)
    rw [← this]
    refine dvd_add h3' (dvd_mul_of_dvd_left hm _)
  have h := hC n _ hζ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hpow : (n : ℝ) ^ A ≤ ((n : ℝ) + 1) ^ ⌈A⌉₊ := by
    calc (n : ℝ) ^ A ≤ (n : ℝ) ^ (⌈A⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil A)
      _ = (n : ℝ) ^ ⌈A⌉₊ := Real.rpow_natCast _ _
      _ ≤ ((n : ℝ) + 1) ^ ⌈A⌉₊ := by gcongr; linarith
  have hnA : 0 < (n : ℝ) ^ A := Real.rpow_pos_of_pos hnpos A
  rw [Real.rpow_neg hnpos.le, ← div_eq_mul_inv, le_div_iff₀ hnA]
  have hnn := norm_nonneg (Riemann.Collatz.Tao.chiT n (ξ : ZMod (3 ^ n)))
  nlinarith

end Riemann.Collatz.Tao.Walk
