import Riemann
#print axioms Riemann.ZeroData.prop1
#print axioms Riemann.ZeroData.two_NscStd_le
#print axioms Riemann.ZeroData.six_mul_NscStd_le
#print axioms Riemann.ZeroData.odd_mass_inhabited
#print axioms Riemann.ZeroData.Nsc_eq_ordinate_functional
#print axioms Riemann.ZeroData.ordinates_simple_iff
#print axioms Riemann.Gauge.NscStd_not_gauge_invariant
#print axioms Riemann.zetaZeroData
#print axioms Riemann.certified_std
#print axioms Riemann.certified_nsc
#print axioms Riemann.nsc_row_opens
#print axioms Riemann.certified_axiomFree
#print axioms Riemann.Blindness.no_muInvariant_theory_computes_NscStd
#print axioms Riemann.Blindness.onLine_not_muInvariant
#print axioms Riemann.Blindness.blind_at_every_crowded_mass
#print axioms Riemann.Blindness.landau_discriminates
#print axioms Riemann.Blindness.landau_discriminates₂
#print axioms Riemann.Blindness.swap_not_a_gauge_pair
#print axioms Riemann.Capacity.value_eq_pinned
#print axioms Riemann.Capacity.no_gain_past_known
#print axioms Riemann.Capacity.unbounded_below_of_neg_outside
#print axioms Riemann.Capacity.value_eq_pinned_integral
#print axioms Riemann.Capacity.no_gain_past_known_integral
#print axioms Riemann.Capacity.unbounded_below_of_neg_outside_integral
#print axioms Riemann.Optimal.prop1_LP_optimal
#print axioms Riemann.Optimal.prop1_LP_optimal_cheap
#print axioms Riemann.Blindness.NscStd_determined
#print axioms Riemann.Blindness.ledger_determined
#print axioms Riemann.Blindness.ledger_relabel_invariant
#print axioms Riemann.Blindness.ledger_visibility_split
#print axioms Riemann.Blindness.three_Nstar_le_thirdMoment_add_two_N
#print axioms Riemann.Optimal.moment_route_walled
#print axioms Riemann.certified_nsc_unconditional
#print axioms Riemann.proportion_of_proportionStd
#print axioms Riemann.Blindness.three_mul_NscStd_le_N_add_two_mul_Nsc
#print axioms Riemann.przz_of_zeta23
#print axioms Riemann.certified_offline
#print axioms Riemann.certified_nsc_via_offline
#print axioms Riemann.certified_haunted
-- 445: RiemannHypothesis as a hypothesis (Riemann/RH.lean). Each cone must stay
-- the kernel's three standard axioms; h is a binder, not an axiom.
#print axioms Riemann.re_eq_half_of_mem_zerosIn
#print axioms Riemann.zetaZeroData_Noff_eq_zero
#print axioms Riemann.noHaunted_zeta_of_RH
#print axioms Riemann.Nsc_eq_NscStd_of_RH
#print axioms Riemann.proportion_of_RH_zeta

-- 450: the three RH proofs' headline statements, side by side (Riemann/Trees.lean).
-- The bridges between them assume none of them. Each cone must be the standard three.
#print axioms Riemann.Trees.riemannZetaZerosOnLine_iff
#print axioms Riemann.Trees.primitiveDirichletLZerosOnLine_of_oaiGRH
#print axioms Riemann.Trees.extendedRiemannHypothesis_of_criticalLine
#print axioms Riemann.Trees.primitiveDirichletLZerosOnLine_of_dirichletLZerosOnLine
#print axioms Riemann.Trees.dedekindZeta_rat
#print axioms Riemann.Trees.nontrivial_zero_in_strip
#print axioms Riemann.Trees.riemannHypothesis_of_extendedRiemannHypothesis_rat
#print axioms Riemann.Trees.riemannHypothesis_of_criticalLine
#print axioms Riemann.Trees.LPrim_of_isPrimitive
#print axioms Riemann.Trees.primitiveDirichletLZerosOnLine_of_erh
#print axioms Riemann.Trees.oaiGRH_of_primitiveDirichletLZerosOnLine
#print axioms Riemann.Trees.oaiGRH_of_erh
#print axioms Riemann.Trees.quasiRiemannHypothesis_of_riemannHypothesis

-- 452: the cyclotomic factorisation, and GRH from ERH / from OpenAI's top statement
#print axioms Riemann.Trees.Cyclotomic.cyclotomicFactorization
#print axioms Riemann.Trees.Cyclotomic.oaiGRH_of_erh_cyclotomic
#print axioms Riemann.Trees.Cyclotomic.oaiGRH_of_criticalLine
#print axioms Riemann.Trees.Cyclotomic.primitiveDirichletLZerosOnLine_of_criticalLine
-- 452, T1–T2: every Dirichlet character
#print axioms Riemann.Trees.eulerFactor_ne_zero
#print axioms Riemann.Trees.LFunction_eq_zero_iff_primitive
#print axioms Riemann.Trees.dirichletLZerosOnLine_of_primitive
#print axioms Riemann.Trees.dirichletLNonvanishingRightOfHalf_of_primitive
#print axioms Riemann.Trees.no_siegel_zero
#print axioms Riemann.Trees.dirichletLZerosOnLine_iff_primitive
#print axioms Riemann.Trees.Cyclotomic.dirichletLNonvanishingRightOfHalf_of_criticalLine
-- 452: OpenAI's companion challenges from GRH
#print axioms Riemann.Trees.oaiSiegelZeros_of_primitive
#print axioms Riemann.Trees.oaiDirichletSevenEighths_of_primitive
#print axioms Riemann.Trees.oaiQuasiRH_of_primitive
-- 452, T4: Dedekind zeta nonvanishing
#print axioms Riemann.Trees.Cyclotomic.dedekindZeta_ne_zero_of_one_lt_re
#print axioms Riemann.Trees.Cyclotomic.dedekindZeta_continuation_ne_zero
#print axioms Riemann.Trees.Cyclotomic.dedekindZeta_continuation_ne_zero_of_criticalLine
#print axioms Riemann.Trees.Cyclotomic.cyclotomic_continuation_ne_zero_of_one_le_re
-- 453, T4 last part: Landau for every number field
#print axioms Riemann.Trees.Landau.re_neg_log_comb_nonneg
#print axioms Riemann.Trees.Landau.one_le_norm_euler_comb
#print axioms Riemann.Trees.Landau.one_le_norm_dedekindZeta_comb
#print axioms Riemann.Trees.Landau.continuation_ne_zero_of_re_eq_one
#print axioms Riemann.Trees.Landau.continuation_ne_zero_of_one_le_re
#print axioms Riemann.Trees.Landau.dedekindZeta_continuation_ne_zero_of_erh
#print axioms Riemann.Trees.Landau.dedekindZeta_continuation_ne_zero_of_criticalLine
-- 454: Beal's conjecture, the statement and what follows from Fermat
#print axioms Riemann.Beal.bealFor_iff_coprime
#print axioms Riemann.Beal.bealFor_iff_fermat
#print axioms Riemann.Beal.fermatLastTheorem_of_beal
#print axioms Riemann.Beal.bealFor_of_dvd
#print axioms Riemann.Beal.polynomial_beal
#print axioms Riemann.Beal.coprime_right_of_sum
#print axioms Riemann.Beal.oaiRadical_le
#print axioms Riemann.Beal.exponent_ineq
#print axioms Riemann.Beal.prod_pow_twelve_lt
#print axioms Riemann.Beal.le_pow_24_of_abc_at
#print axioms Riemann.Beal.solution_le_of_bound
#print axioms Riemann.Beal.beal_bounded_of_abc
#print axioms Riemann.Beal.beal_bounded_of_explicit_abc
#print axioms Riemann.Beal.one_lt_gcd_iff
#print axioms Riemann.Beal.bealConjecture_iff
-- 455: OpenAI's Beal route, top layer, ported
#print axioms Riemann.Beal.Route.conjecture_of_sorted_exclusions
#print axioms Riemann.Beal.Route.exclude333
#print axioms Riemann.Beal.Route.bealConjecture_of_families
-- 456: Collatz — Terras's lemma and a certified density
#print axioms Riemann.Collatz.collatzConjecture_of_drops
#print axioms Riemann.Collatz.iterate_T_two_pow_mul_add
#print axioms Riemann.Collatz.drops_of_good
#print axioms Riemann.Collatz.density_drops
#print axioms Riemann.Collatz.card_good_ten
#print axioms Riemann.Collatz.card_good_sixteen
#print axioms Riemann.Collatz.density_drops_sixteen
-- 457: Terras–Everett in full
#print axioms Riemann.Collatz.sum_pow_oddCount
#print axioms Riemann.Collatz.card_bad_le
#print axioms Riemann.Collatz.card_not_drops_le
#print axioms Riemann.Collatz.tendsto_density_drops
-- 458: a power saving
#print axioms Riemann.Collatz.card_not_drops_le_real
#print axioms Riemann.Collatz.delta_pos
#print axioms Riemann.Collatz.card_not_drops_le_rpow
-- 459: affine bound, sharper rate, orbits below n^θ
#print axioms Riemann.Collatz.iterate_T_affine
#print axioms Riemann.Collatz.card_not_drops_le_rpow'
#print axioms Riemann.Collatz.card_not_goesBelow_le
#print axioms Riemann.Collatz.tendsto_density_goesBelow
-- 460: Korec's exponent; Tao foundations
#print axioms Riemann.Collatz.tendsto_density_goesBelowAt_of_lt
#print axioms Riemann.Collatz.tendsto_density_goesBelowAt_four_fifths
#print axioms Riemann.Collatz.Tao.exists_collatz_iterate_eq_syr
#print axioms Riemann.Collatz.Tao.matches_iff
#print axioms Riemann.Collatz.Tao.card_matches
#print axioms Riemann.Collatz.Tao.syr_iterate_zmod
-- 461: Tao layer 1b
#print axioms Riemann.Collatz.Tao.syr_mod_three
#print axioms Riemann.Collatz.Tao.hasSum_weight
#print axioms Riemann.Collatz.Tao.norm_syracChar_le
#print axioms Riemann.Collatz.Tao.syracChar_zero
-- 462: the pairing trick
#print axioms Riemann.Collatz.Tao.chiT_succ
#print axioms Riemann.Collatz.Tao.chiT_pair
#print axioms Riemann.Collatz.Tao.norm_chiT_pair_le
#print axioms Riemann.Collatz.Tao.norm_pairSum_one
#print axioms Riemann.Collatz.Tao.syracChar_eq_chiT
-- 463: Lemma 7.2, majorant (7.5)
#print axioms Riemann.Collatz.Tao.norm_pairSum_one_le_of_white
#print axioms Riemann.Collatz.Tao.norm_chiT_le_pairMaj
#print axioms Riemann.Collatz.Tao.pairMaj_le_of_white
-- 464: Lemma 7.4 (black triangles)
#print axioms Riemann.Collatz.Tao.Black.claim_star
#print axioms Riemann.Collatz.Tao.Black.black_triangle
-- 465: Tao's θ is a phase field
#print axioms Riemann.Collatz.Tao.Black.taoθ_isPhase
#print axioms Riemann.Collatz.Tao.Black.tao_black_triangle
-- 466: Tao's Q, change of variables
#print axioms Riemann.Collatz.Tao.Black.pairMaj_le_pairQ
#print axioms Riemann.Collatz.Tao.Black.sfr_red_red
#print axioms Riemann.Collatz.Tao.Black.white_iff_taoθ
-- 467: grid shift, Tao (7.35)
#print axioms Riemann.Collatz.Tao.Black.taoθ_red2
#print axioms Riemann.Collatz.Tao.Black.pairQ_eq_QG
#print axioms Riemann.Collatz.Tao.Black.norm_chiT_le_QG
-- 468: Tao Lemma 7.6 (holding time)
#print axioms Riemann.Collatz.Tao.Hold.hasSum_hold_prod
#print axioms Riemann.Collatz.Tao.Hold.hasSum_hold_mean_fst
#print axioms Riemann.Collatz.Tao.Hold.hasSum_hold_mean_snd
#print axioms Riemann.Collatz.Tao.Hold.summable_hold_mul_exp
-- 469: renewal identity (7.35)
#print axioms Riemann.Collatz.Tao.Hold.QG_renewal
#print axioms Riemann.Collatz.Tao.Hold.hold_succ_eq
-- 470: negative binomial, uniform local bound
#print axioms Riemann.Collatz.Tao.Hold.pc_succ
#print axioms Riemann.Collatz.Tao.Hold.pc_succ_le
#print axioms Riemann.Collatz.Tao.Hold.choose_div_two_pow_le
-- 471: Gaussian localisation of the negative binomial
#print axioms Riemann.Collatz.Tao.Hold.nbw_le_gauss
#print axioms Riemann.Collatz.Tao.Hold.pc_succ_le_gauss
-- 472: Tao's walk as a probability space
#print axioms Riemann.Collatz.Tao.Walk.law_B
#print axioms Riemann.Collatz.Tao.Walk.green
#print axioms Riemann.Collatz.Tao.Walk.green_le
-- 473: QG as an expectation
#print axioms Riemann.Collatz.Tao.Walk.integral_wprod
#print axioms Riemann.Collatz.Tao.Walk.hasSum_pathW
-- 474: block laws
#print axioms Riemann.Collatz.Tao.Walk.P_run
#print axioms Riemann.Collatz.Tao.Walk.P_holdBlock
-- 475: first-passage union bound
#print axioms Riemann.Collatz.Tao.Walk.P_A_inter_H
#print axioms Riemann.Collatz.Tao.Walk.P_FP_le
-- 476: renewal density, overshoot
#print axioms Riemann.Collatz.Tao.Walk.tsum_P_B_le
#print axioms Riemann.Collatz.Tao.Walk.tsum_FP_le
-- 477: Chernoff lower tail
#print axioms Riemann.Collatz.Tao.Walk.P_B_le_chernoff
#print axioms Riemann.Collatz.Tao.Walk.P_B_le_three_mul
-- 478: first passage uniqueness, exponential moment
#print axioms Riemann.Collatz.Tao.Walk.tsum_FP_le_one
#print axioms Riemann.Collatz.Tao.Walk.tsum_FP_exp_le
-- 479: late first passage
#print axioms Riemann.Collatz.Tao.Walk.P_FP_le
#print axioms Riemann.Collatz.Tao.Walk.tsum_FP_late_le
-- 480: strong Markov at first passage
#print axioms Riemann.Collatz.Tao.Walk.lintegral_wpath
#print axioms Riemann.Collatz.Tao.Walk.QG_le_FP
-- 482: first passage a.s.
#print axioms Riemann.Collatz.Tao.Walk.tsum_FP_eq_one
-- 483: upper tail, early first passage
#print axioms Riemann.Collatz.Tao.Walk.P_B_ge_chernoff
#print axioms Riemann.Collatz.Tao.Walk.tsum_FP_early_le
-- 484: Tao (7.42), Case 1 average
#print axioms Riemann.Collatz.Tao.Walk.inv_max_sub_le
#print axioms Riemann.Collatz.Tao.Walk.case1_average
-- 485: Prop 7.8 Case 1 step
#print axioms Riemann.Collatz.Tao.Walk.Qt_case1
-- 486: Prop 7.8 Case 1, (7.41) form
#print axioms Riemann.Collatz.Tao.Walk.Qt_case1_white
-- 487: first-passage window
#print axioms Riemann.Collatz.Tao.Walk.tsum_FP_outside_le
-- 488: window, uniformly in the level
#print axioms Riemann.Collatz.Tao.Walk.window_half
-- 489: Case 2's white window
#print axioms Riemann.Collatz.Tao.Black.window_near_tri
#print axioms Riemann.Collatz.Tao.Black.tao_window_white
-- 491: Prop 7.8 Case 2
#print axioms Riemann.Collatz.Tao.Walk.half_le_of_hM
#print axioms Riemann.Collatz.Tao.Walk.Qt_case2_point
#print axioms Riemann.Collatz.Tao.Walk.Qt_case2
-- 492: no first passage by step m
#print axioms Riemann.Collatz.Tao.Walk.P_no_FP_by_le
-- 493: late passage beats every power
#print axioms Riemann.Collatz.Tao.Walk.P_no_FP_by_explicit
#print axioms Riemann.Collatz.Tao.Walk.P_no_FP_by_small
-- 494: large-m parameters
#print axioms Riemann.Collatz.Tao.Walk.tendsto_log_pow_div_pred
#print axioms Riemann.Collatz.Tao.Walk.case1_params
#print axioms Riemann.Collatz.Tao.Walk.case2_params
-- 495: Case 2 for large m, and for Tao's phase
#print axioms Riemann.Collatz.Tao.Walk.Qt_case2_large
#print axioms Riemann.Collatz.Tao.Walk.tao_Qt_case2
-- 496: Tao (7.52), triangle depth
#print axioms Riemann.Collatz.Tao.Black.taoθ_ge_pow
#print axioms Riemann.Collatz.Tao.Black.depth_of_pow_le
#print axioms Riemann.Collatz.Tao.Black.tao_tri_depth
-- 497: Case 3 late first passage
#print axioms Riemann.Collatz.Tao.Walk.chernoff_3989
#print axioms Riemann.Collatz.Tao.Walk.chernoff_ratio_le
#print axioms Riemann.Collatz.Tao.Walk.late_08_small
-- 498: iterated first passage (7.53)
#print axioms Riemann.Collatz.Tao.Walk.Vit_mono
#print axioms Riemann.Collatz.Tao.Walk.QG_le_Vit
-- 500: first passage is local in time
#print axioms Riemann.Collatz.Tao.Walk.P_Aset_le
#print axioms Riemann.Collatz.Tao.Walk.hold_le_Chold
#print axioms Riemann.Collatz.Tao.Walk.sum_succ_mul_pow_le
#print axioms Riemann.Collatz.Tao.Walk.tsum_FP_time_le
-- 501: triangle uniqueness
#print axioms Riemann.Collatz.Tao.Black.InTri_mono
#print axioms Riemann.Collatz.Tao.Black.seg_propagate
#print axioms Riemann.Collatz.Tao.Black.tri_subset
#print axioms Riemann.Collatz.Tao.Black.InTri_corner
#print axioms Riemann.Collatz.Tao.Black.tri_unique
-- 502: first passage in time with its Gaussian
#print axioms Riemann.Collatz.Tao.Walk.gaussT_pos
#print axioms Riemann.Collatz.Tao.Walk.P_Aset_gauss
#print axioms Riemann.Collatz.Tao.Walk.sum_succ_mul_pow_le'
#print axioms Riemann.Collatz.Tao.Walk.tsum_FP_time_gauss
-- 503: late first passage, sharp form
#print axioms Riemann.Collatz.Tao.Walk.B_mono
#print axioms Riemann.Collatz.Tao.Walk.tsum_FP_late_sharp
-- 504: first passage concentrates at scale √s
#print axioms Riemann.Collatz.Tao.Walk.two_mul_le_log_sub_log
#print axioms Riemann.Collatz.Tao.Walk.log_one_add_ge
#print axioms Riemann.Collatz.Tao.Walk.neg_log_one_sub_le
#print axioms Riemann.Collatz.Tao.Walk.chernoff_low
#print axioms Riemann.Collatz.Tao.Walk.chernoff_high
#print axioms Riemann.Collatz.Tao.Walk.fp_conc_late
#print axioms Riemann.Collatz.Tao.Walk.fp_conc_early
-- 505: first passage near a separated set
#print axioms Riemann.Collatz.Tao.Walk.card_sep_le
#print axioms Riemann.Collatz.Tao.Walk.card_near_sep
#print axioms Riemann.Collatz.Tao.Walk.sum_FP_on_le
#print axioms Riemann.Collatz.Tao.Walk.sum_FP_near_sep
-- 506: Lemma 7.10 geometry
#print axioms Riemann.Collatz.Tao.Black.two_zpow_le_nine_zpow
#print axioms Riemann.Collatz.Tao.Black.row_top_mem
#print axioms Riemann.Collatz.Tao.Black.tri_land_corner
#print axioms Riemann.Collatz.Tao.Black.tip_low
#print axioms Riemann.Collatz.Tao.Black.tip_height
#print axioms Riemann.Collatz.Tao.Black.tri_corner_sep
-- 507: fresh walk after first passage
#print axioms Riemann.Collatz.Tao.Walk.P_Rb_preimage
#print axioms Riemann.Collatz.Tao.Walk.P_FP_inter_Rb
#print axioms Riemann.Collatz.Tao.Walk.B_add
#print axioms Riemann.Collatz.Tao.Walk.B_eq_Rb
#print axioms Riemann.Collatz.Tao.Walk.P_FP_inc_ge
-- 508: few renewals is rare
#print axioms Riemann.Collatz.Tao.Walk.N3_succ
#print axioms Riemann.Collatz.Tao.Walk.P_eq_three
#print axioms Riemann.Collatz.Tao.Walk.lintegral_half_pow_N3
#print axioms Riemann.Collatz.Tao.Walk.P_N3_lt
-- 509: triangle families
#print axioms Riemann.Collatz.Tao.Black.land_near_corner
#print axioms Riemann.Collatz.Tao.Black.corner_times_sep
#print axioms Riemann.Collatz.Tao.Black.sameCorner_blackTris
-- 510: Lemma 7.10 window split
#print axioms Riemann.Collatz.Tao.Walk.window_core
#print axioms Riemann.Collatz.Tao.Walk.window_split
-- 511: Lemma 7.10 near term
#print axioms Riemann.Collatz.Tao.Walk.near_term_le
-- 512: Tao's Lemma 7.10, window form
#print axioms Riemann.Collatz.Tao.Walk.lemma710_window
-- 513: Tao's Lemma 7.10, asymptotic window form
#print axioms Riemann.Collatz.Tao.Walk.near_asymp_bound
#print axioms Riemann.Collatz.Tao.Walk.params710
#print axioms Riemann.Collatz.Tao.Walk.lemma710_large
-- 514: QG is controlled by the chance of few white steps
#print axioms Riemann.Collatz.Tao.Walk.wprod_le_pow_wcount
#print axioms Riemann.Collatz.Tao.Walk.QG_le_few_white
-- 515: QG is submultiplicative in time
#print axioms Riemann.Collatz.Tao.Walk.QG_le_mul_sup
#print axioms Riemann.Collatz.Tao.Walk.QG_le_few_white_mul
-- 516: remainder bound from the induction hypothesis
#print axioms Riemann.Collatz.Tao.Walk.FP_zero_sub
#print axioms Riemann.Collatz.Tao.Walk.no_FP_zero_sub
#print axioms Riemann.Collatz.Tao.Walk.QG_rest_le
-- 517: uniform (7.51)
#print axioms Riemann.Collatz.Tao.Walk.exit_black_le_half
-- 518: Lemma 7.9's trial chain
#print axioms Riemann.Collatz.Tao.Walk.FP_congr
#print axioms Riemann.Collatz.Tao.Walk.firstBlackT_congr
#print axioms Riemann.Collatz.Tao.Walk.fpT_congr
#print axioms Riemann.Collatz.Tao.Walk.chainS_congr
-- 519: strong Markov for local data
#print axioms Riemann.Collatz.Tao.Walk.lintegral_indicator_mul_Rb
#print axioms Riemann.Collatz.Tao.Walk.fpT_eq_some_iff
#print axioms Riemann.Collatz.Tao.Walk.firstBlackT_eq_some_iff
#print axioms Riemann.Collatz.Tao.Walk.lintegral_local_markov
-- 520: one trial's moment
#print axioms Riemann.Collatz.Tao.Walk.measurableSet_fpT_B
#print axioms Riemann.Collatz.Tao.Walk.lintegral_exit_moment
-- 521: Lemma 7.9's moment bound
#print axioms Riemann.Collatz.Tao.Walk.trialD_local
#print axioms Riemann.Collatz.Tao.Walk.gL_chainS_succ
#print axioms Riemann.Collatz.Tao.Walk.tsum_trialD_weight_le
#print axioms Riemann.Collatz.Tao.Walk.lintegral_gL_chainS
-- 522: Lemma 7.9 tail form
#print axioms Riemann.Collatz.Tao.Walk.half_add_half_mul_half
#print axioms Riemann.Collatz.Tao.Walk.hhalf_of_blackTris
#print axioms Riemann.Collatz.Tao.Walk.P_chainS_few_white
-- 523: chainS to wcount
#print axioms Riemann.Collatz.Tao.Walk.cntW_add
#print axioms Riemann.Collatz.Tao.Walk.chainS_le_cntW
#print axioms Riemann.Collatz.Tao.Walk.wcount_eq_cntW
#print axioms Riemann.Collatz.Tao.Walk.P_wcount_le_chain
-- 524: deterministic trial speed
#print axioms Riemann.Collatz.Tao.Walk.fpT_fast
#print axioms Riemann.Collatz.Tao.Walk.card_renewals_ge
#print axioms Riemann.Collatz.Tao.Walk.firstBlackT_fast
-- 525: deterministic (7.68)
#print axioms Riemann.Collatz.Tao.Walk.Gaps_shift
#print axioms Riemann.Collatz.Tao.Walk.chainS_finishes
-- 526: renewal gaps
#print axioms Riemann.Collatz.Tao.Walk.P_not_Gaps
#print axioms Riemann.Collatz.Tao.Walk.measurableSet_Gaps
-- 527: after first passage
#print axioms Riemann.Collatz.Tao.Walk.chainS_finishes
#print axioms Riemann.Collatz.Tao.Walk.P_FP_inter_shift
#print axioms Riemann.Collatz.Tao.Walk.fp_few_white_cases
-- 528: P4 explicit
#print axioms Riemann.Collatz.Tao.Walk.P_no_FP
#print axioms Riemann.Collatz.Tao.Walk.P_cntW_few
-- 529: Lemma 7.10 per block
#print axioms Riemann.Collatz.Tao.Walk.nine_pow_div_le
#print axioms Riemann.Collatz.Tao.Walk.two_exp_le
#print axioms Riemann.Collatz.Tao.Walk.win_block_small
-- 530: P4 asymptotic
#print axioms Riemann.Collatz.Tao.Walk.blockτ_le
#print axioms Riemann.Collatz.Tao.Walk.exists_G_small
#print axioms Riemann.Collatz.Tao.Walk.P4_small
-- 531: P4 for Tao's phase
#print axioms Riemann.Collatz.Tao.Walk.stripθ_black
#print axioms Riemann.Collatz.Tao.Walk.cntW_stripθ
#print axioms Riemann.Collatz.Tao.Walk.P4_tao
-- 532: Case 3 first factor
#print axioms Riemann.Collatz.Tao.Walk.P4_tao
#print axioms Riemann.Collatz.Tao.Walk.exists_div_log_sq_ge
#print axioms Riemann.Collatz.Tao.Walk.case3_first
-- 533: Case 3 of Prop 7.8
#print axioms Riemann.Collatz.Tao.Walk.exists_exp_tail_le
#print axioms Riemann.Collatz.Tao.Walk.Qt_case3
-- 534: Case 3 with φ = taoθ
#print axioms Riemann.Collatz.Tao.Walk.wcount_eq_cntW_self
#print axioms Riemann.Collatz.Tao.Walk.case3_first_tao
#print axioms Riemann.Collatz.Tao.Walk.Qt_case3_tao
-- 535: the step of Prop 7.8
#print axioms Riemann.Collatz.Tao.Walk.blackTris_window_white
#print axioms Riemann.Collatz.Tao.Walk.Qt_step_tao
-- 536: Prop 7.8 (7.41) for Tao's phase
#print axioms Riemann.Collatz.Tao.Walk.Qt_bounds
#print axioms Riemann.Collatz.Tao.Walk.prop78_tao
-- 537: (7.37) on the full strip
#print axioms Riemann.Collatz.Tao.Walk.Qt_row_one
#print axioms Riemann.Collatz.Tao.Walk.prop78_tao_all
-- 538: Tao's Prop 1.17
#print axioms Riemann.Collatz.Tao.Walk.QG_succ_le
#print axioms Riemann.Collatz.Tao.Walk.QG_anti
#print axioms Riemann.Collatz.Tao.Walk.chiT_decay
#print axioms Riemann.Collatz.Tao.Walk.syracFourierDecay
-- 539: Plancherel on ℤ/3^n
#print axioms Riemann.Collatz.Tao.Mix.sum_eChar_mul
#print axioms Riemann.Collatz.Tao.Mix.plancherel
-- 540: oscillation L² bound
#print axioms Riemann.Collatz.Tao.Mix.kap_mul
#print axioms Riemann.Collatz.Tao.Mix.fhat_avgm
#print axioms Riemann.Collatz.Tao.Mix.osc_sq_le
-- 541: Tao's offset X_n
#print axioms Riemann.Collatz.Tao.Mix.xsN_add
#print axioms Riemann.Collatz.Tao.Mix.xsN_eq_tval
#print axioms Riemann.Collatz.Tao.Mix.chiT_eq_xsN
-- 542: restricted laws and the factorization
#print axioms Riemann.Collatz.Tao.Mix.fhat_glaw
#print axioms Riemann.Collatz.Tao.Mix.eChar_pow_mul
#print axioms Riemann.Collatz.Tao.Mix.fhat_glaw_split
-- 543: Lemma 6.2 and Corollary 6.3
#print axioms Riemann.Collatz.Tao.Mix.xsN_eq_sum
#print axioms Riemann.Collatz.Tao.Mix.Fsum_inj
#print axioms Riemann.Collatz.Tao.Mix.xsN_inj
-- 544: collision bound and (6.11)
#print axioms Riemann.Collatz.Tao.Mix.glawP_le
#print axioms Riemann.Collatz.Tao.Mix.sum_norm_fhat_glawP_le
#print axioms Riemann.Collatz.Tao.Mix.high_mass_le
-- 545: χ consistency and the high-frequency bound
#print axioms Riemann.Collatz.Tao.Mix.chiT_three_pow_mul
#print axioms Riemann.Collatz.Tao.Mix.chi_high_le
-- 546: probability on Geom(2) tuples
#print axioms Riemann.Collatz.Tao.Mix.hasSum_weight_mul_prod
#print axioms Riemann.Collatz.Tao.Mix.Pr_le_moment
#print axioms Riemann.Collatz.Tao.Mix.Pr_exists_le
#print axioms Riemann.Collatz.Tao.Mix.Pr_castAdd
-- 547: tail bounds
#print axioms Riemann.Collatz.Tao.Mix.hasSum_pow_Ssum
#print axioms Riemann.Collatz.Tao.Mix.Pr_Ssum_le
#print axioms Riemann.Collatz.Tao.Mix.Pr_E1_fail
#print axioms Riemann.Collatz.Tao.Mix.Pr_gap_large
-- 548: oscillation algebra
#print axioms Riemann.Collatz.Tao.Mix.osc_sum_le
#print axioms Riemann.Collatz.Tao.Mix.osc_le_two_sum
#print axioms Riemann.Collatz.Tao.Mix.osc_decomp
-- 549: one piece of the decomposition
#print axioms Riemann.Collatz.Tao.Mix.piece_osc_le
-- 550: crossing events
#print axioms Riemann.Collatz.Tao.Mix.Fsum_lt_of_crossing
#print axioms Riemann.Collatz.Tao.Mix.Gev_disjoint
#print axioms Riemann.Collatz.Tao.Mix.Gev_Fsum_lt
#print axioms Riemann.Collatz.Tao.Mix.Gev_mass_le
#print axioms Riemann.Collatz.Tao.Mix.not_Gev_imp
-- 551: Prop 1.14 parametric assembly
#print axioms Riemann.Collatz.Tao.Mix.osc_law_le
#print axioms Riemann.Collatz.Tao.Mix.Pr_bad_le
-- 552: Prop 1.14 near the top
#print axioms Riemann.Collatz.Tao.Mix.chern_pow_le
#print axioms Riemann.Collatz.Tao.Mix.prop114_high
-- 553: chain inequality and law consistency
#print axioms Riemann.Collatz.Tao.Mix.osc_chain
#print axioms Riemann.Collatz.Tao.Mix.push_glaw
-- 554: Tao's Prop 1.14
#print axioms Riemann.Collatz.Tao.Mix.osc_telescope
#print axioms Riemann.Collatz.Tao.Mix.prop114
-- 555: Tao §4 ℓ¹ step
#print axioms Riemann.Collatz.Tao.Val.card_matches_pow
#print axioms Riemann.Collatz.Tao.Val.sum_abs_matches_le
-- 556: Tao's Prop 1.9
#print axioms Riemann.Collatz.Tao.Val.Pr_vsum_ge
#print axioms Riemann.Collatz.Tao.Val.prop19
-- 557: Tao §3 setup
#print axioms Riemann.Collatz.Tao.First.pass_low_mono
#print axioms Riemann.Collatz.Tao.First.B_step
-- 558: the §3 chain
#print axioms Riemann.Collatz.Tao.First.chain_err_le
#print axioms Riemann.Collatz.Tao.First.B_chain
-- 559: Tao Thm 3.1 per block
#print axioms Riemann.Collatz.Tao.First.thm31_block
-- 560: Tao Thm 3.1 for odd m
#print axioms Riemann.Collatz.Tao.First.oddSet_mass_le
#print axioms Riemann.Collatz.Tao.First.thm31_odd
-- 561: TaoAlmostBounded from Prop 1.11
#print axioms Riemann.Collatz.Tao.First.bad_le_two_odd
#print axioms Riemann.Collatz.Tao.First.tao_of_prop111
-- 562: §5 begun
#print axioms Riemann.Collatz.Tao.First.syr_iterate_le
#print axioms Riemann.Collatz.Tao.First.sum_PN_eq
-- 563: Chernoff tail below 1.7n
#print axioms Riemann.Collatz.Tao.First.Pr_vsum_lt_rho
-- 564: residue classes of a log block
#print axioms Riemann.Collatz.Tao.First.class_sum_bounds
-- 565: δ for N_y mod 2^k
#print axioms Riemann.Collatz.Tao.First.delta_le
-- 566: (1.19) steps
#print axioms Riemann.Collatz.Tao.First.reach_of_vsum
#print axioms Riemann.Collatz.Tao.First.plog_small_le
-- 567: Tao's (1.19)
#print axioms Riemann.Collatz.Tao.First.eq119_block
#print axioms Riemann.Collatz.Tao.First.eq119
-- 568: Tao's Lemma 2.2
#print axioms Riemann.Collatz.Tao.First.Pr_Ssum_dev
-- 569: uniform deviations and event transfer
#print axioms Riemann.Collatz.Tao.First.Pr_dev_uniform
#print axioms Riemann.Collatz.Tao.First.plog_event_le
-- 570: orbit tracking and (5.12)
#print axioms Riemann.Collatz.Tao.First.syr_track
#print axioms Riemann.Collatz.Tao.First.plog_dev_le
-- 571: affine event identity
#print axioms Riemann.Collatz.Tao.First.vvec_syr_iff
#print axioms Riemann.Collatz.Tao.First.vvec_syr_unique
-- 572: first passage and the event identity of Prop 5.2
#print axioms Riemann.Collatz.Tao.First.window_iff
#print axioms Riemann.Collatz.Tao.First.track_of_not_dev
#print axioms Riemann.Collatz.Tao.First.pass_of_firstAt
-- 573: first passage summed over passage steps
#print axioms Riemann.Collatz.Tao.First.plog_pass_window
#print axioms Riemann.Collatz.Tao.First.pass_iff_window
#print axioms Riemann.Collatz.Tao.First.Plog_eq_sum
-- 574: point masses and the split over (a, M)
#print axioms Riemann.Collatz.Tao.First.plog_point
#print axioms Riemann.Collatz.Tao.First.plog_split_aM
-- 575: Tao's (5.18)
#print axioms Riemann.Collatz.Tao.First.preimage_iff
#print axioms Riemann.Collatz.Tao.First.plog_point_le
#print axioms Riemann.Collatz.Tao.First.plog_point_eq
-- 576: the 1/M approximation and the upper half of (5.20)
#print axioms Riemann.Collatz.Tao.First.inv_affine_bounds
#print axioms Riemann.Collatz.Tao.First.plog_window_le
-- 577: lower half of (5.20) and orientation
#print axioms Riemann.Collatz.Tao.First.plog_window_ge
#print axioms Riemann.Collatz.Tao.First.tsum_weight_syrac
-- 578: Tao's (5.25) and the sup bound on cfun
#print axioms Riemann.Collatz.Tao.First.harmonic_ap_le
#print axioms Riemann.Collatz.Tao.First.cfun_le
-- 579: Tao's Z and (5.20) with explicit errors
#print axioms Riemann.Collatz.Tao.First.sum_cfun_avgm
#print axioms Riemann.Collatz.Tao.First.sum_cfun_glaw_sub_Z
#print axioms Riemann.Collatz.Tao.First.notDev_sum_sub_Z
-- 580: assembly of Prop 5.2 and (5.20)
#print axioms Riemann.Collatz.Tao.First.pass_assembly
#print axioms Riemann.Collatz.Tao.First.plog_dev_shift
-- 581: window location and preimage window
#print axioms Riemann.Collatz.Tao.First.window_location
#print axioms Riemann.Collatz.Tao.First.preimage_window
-- 582: block bound with explicit index sets; counting
#print axioms Riemann.Collatz.Tao.First.pass_block
#print axioms Riemann.Collatz.Tao.First.card_le_of_mem_Icc_real
#print axioms Riemann.Collatz.Tao.First.card_ge_of_Icc_real
#print axioms Riemann.Collatz.Tao.First.le_pow43_iff
#print axioms Riemann.Collatz.Tao.First.pow43_le_iff
-- 583: normaliser, step counts, approximation
#print axioms Riemann.Collatz.Tao.First.oddSet_mass_near
#print axioms Riemann.Collatz.Tao.First.card_inner_ge
#print axioms Riemann.Collatz.Tao.First.card_outer_le
#print axioms Riemann.Collatz.Tao.First.approx_of_sandwich
-- 584: one block of Prop 5.2
#print axioms Riemann.Collatz.Tao.First.pass_block_approx
#print axioms Riemann.Collatz.Tao.First.Zval_le
-- 586: Tao's parameters and the size hypotheses
#print axioms Riemann.Collatz.Tao.First.taoBig_facts
#print axioms Riemann.Collatz.Tao.First.sz_hm
#print axioms Riemann.Collatz.Tao.First.sz_h2m
#print axioms Riemann.Collatz.Tao.First.sz_hb
#print axioms Riemann.Collatz.Tao.First.sz_hMlo
#print axioms Riemann.Collatz.Tao.First.sz_hhi
#print axioms Riemann.Collatz.Tao.First.sz_hD2
-- 587: error terms for Tao's parameters
#print axioms Riemann.Collatz.Tao.First.tao_hB
#print axioms Riemann.Collatz.Tao.First.tao_hε
#print axioms Riemann.Collatz.Tao.First.tao_Pd
-- 588: one block for Tao's parameters
#print axioms Riemann.Collatz.Tao.First.tao_block
