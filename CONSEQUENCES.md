# CONSEQUENCES — what the claimed results of 2026 imply, and what is checked here

*Generated from `consequences.json` by `tools/consequences.py`; edit the JSON, not this file.*

**How to read.** A row marked **Lean** is a theorem on this pin with the standard three axioms: the
consequence holds *if the claim holds*, checked by the kernel. A row marked **paper** is a published
implication not formalised here, graded as in `TOOLKIT.md`. Nothing here asserts that a claim is
true: each claim is unrefereed, and its status column says what has been built.

## The claims

| claim | as a Prop here | source | status |
|---|---|---|---|
| OpenAI's `CriticalLine`: a continuation of every Dedekind zeta with its nontrivial zeros on Re s = 1/2 (ERH, all number fields) | `CriticalLine` | github.com/openai/math 0a7d702b, release 2026-12-11 | claimed; their proof built here at their pin with standard axioms (449-451); unrefereed |
| OpenAI's abc: for each eps > 0 there is K with c < K rad(abc)^(1+eps) for coprime a + b = c | `OaiABC` | openai/math 0a7d702b, ComparatorChallenges/ClassicalABC.lean, release 2026-12-11 | claimed; not built here (LEADS 454(a)); unrefereed (461: the Beal cone imports 7 of these 332 modules; both rest on OpenAI's `Transcendence` engine) |
| OpenAI's explicit abc: c <= cutoff(delta) rad(abc)^(1+delta), cutoff a tower of exponentials | `Effective.OaiExplicitABC` | openai/math 0a7d702b, ComparatorChallenges/EffectiveABC.lean | claimed; not built here; unrefereed |
| OpenAI's abc over every number field | — | openai/math lean/docs/383.md [read] | claimed; no Prop here yet |
| OpenAI's Beal: A^x + B^y = C^z with x, y, z > 2 forces a common prime factor | `oaiBealConjecture` | openai/math d8a83e95 (update 2026-12-14), ComparatorChallenges/Beal.lean | claimed; their proof built here at their pin (455): 5,242 jobs, `#print axioms` standard three, statement identical to the comparator. Two kernels (460): `leanchecker --fresh` (Lean's C++ kernel, 21 min, exit 0) and nanoda, an independent Rust kernel (`Checked 129737 declarations with no errors`, with negative controls rejected). Unrefereed; the mathematics rests on `Spectral.inequality` (audit/oai_beal_spectral_report.md) |

## If oai.erh holds

| consequence | route | status | could a formalisation fail? |
|---|---|---|---|
| ERH for every number field K (OpenAI's `ExtendedRiemannHypothesis K`) | `extendedRiemannHypothesis_of_criticalLine` (Trees) | **Lean** | — |
| GRH for every Dirichlet L-function, imprimitive included (Sernau's `New.grh` statement) | `dirichletLNonvanishingRightOfHalf_of_criticalLine` (TreesCyclotomic) | **Lean** | — |
| GRH for primitive Dirichlet L-functions (OpenAI's GRH; Alpöge/Sernau's strip form) | `oaiGRH_of_criticalLine` (TreesCyclotomic) | **Lean** | — |
| No Siegel zeros: L(σ, χ) ≠ 0 for real σ > 1/2 (OpenAI's SiegelZeros challenge with c = 1/2) | `oaiSiegelZeros_of_primitive` (Trees) | **Lean** | — |
| Quasi-RH: the zeros of ζ with Re s > 0 have Re s ≤ β for some β < 1 | `quasiRiemannHypothesis_of_riemannHypothesis` (Trees) | **Lean** | — |
| The Riemann hypothesis (Mathlib's `RiemannHypothesis`) | `riemannHypothesis_of_criticalLine` (Trees) | **Lean** | — |
| OpenAI's 7/8 challenges: Dirichlet L and ζ have no zeros with Re s > 7/8 | `oaiDirichletSevenEighths_of_primitive` (Trees) | **Lean** | — |
| ζ_K(s) ≠ 0 for Re s > 1/2, s ≠ 1, every number field | `dedekindZeta_continuation_ne_zero_of_criticalLine` (TreesLandau) | **Lean** | — |
| Artin's primitive-root conjecture (with Hooley's density) | Hooley 1967 (needs ERH for the non-abelian Kummer fields ℚ(ζ_n, a^{1/n})) [RECALL] | paper | low; the density correction factor needs care. Only OpenAI's all-K ERH covers these fields |
| Effective Chebotarev: least prime in a Frobenius class ≪ (log d_L)² | Lagarias–Odlyzko 1977; Lagarias–Montgomery–Odlyzko 1979 [RECALL] | paper | low for the O; explicit constants fragile |
| de Bruijn–Newman constant Λ = 0 | Rodgers–Tao 2020 (Λ ≥ 0) with RH (Λ ≤ 0) [RECALL] | paper | medium: long, never formalised |
| Lindelöf: ζ(1/2 + it) ≪ t^ε | Littlewood 1912 [RECALL] | paper | unlikely; the work is complex-analysis tooling (TOOLKIT T5) |
| Least quadratic non-residue ≤ 2 log² q; deterministic Miller–Rabin | Ankeny 1952; Bach 1990; Miller 1976 [RECALL] | paper | low for O(log² q); Bach's constant 2 is delicate |
| Prime gaps p_{n+1} − p_n ≪ √p_n log p_n | Cramér 1920 [RECALL] | paper | unlikely; needs the explicit formula (T6) |
| ψ(x) = x + O(√x log² x); explicit: \|ψ(x) − x\| < √x log² x / (8π) for x ≥ 73.2 | von Koch 1901; Schoenfeld 1976 for the constant [RECALL] | paper | the O-form unlikely; the explicit constant is the fragile part (T6) |
| Nyman–Beurling, Riesz, Weil, Li (λ_n ≥ 0), Speiser: each holds | 1916-1997, one paper each [RECALL] | paper | low (T7) |
| Robin: σ(n) < e^γ n log log n for n > 5040; Lagarias: σ(n) ≤ H_n + e^{H_n} log H_n | Robin 1984; Lagarias 2002 [RECALL] | paper | low; n ≤ 5040 is a finite check (T7) |
| At least 19/27 ≈ 70.37% of the zeros of ζ are simple | Bui–Heath-Brown 2013, arXiv:1302.5018 [read (abstract, 449)] | paper | medium: many explicit mollifier terms; the one with a ledger payoff (LEADS 449(b)) |
| At least 2/3 of the zeros of ζ are simple | Montgomery 1973 [RECALL] | paper | medium: the 2/3 itself is short given pair correlation, but pair correlation is heavy (T8) |
| Rings of integers with infinite unit group: Euclidean ⇔ PID | Weinberger 1973 [RECALL] | paper | medium: older argument, later refined |

## If oai.abc holds

| consequence | route | status | could a formalisation fail? |
|---|---|---|---|
| Every coprime solution of A^x + B^y = C^z (x, y, z ≥ 3) has C^z ≤ N for some N | `beal_bounded_of_abc` (Beal) | **Lean** | — |
| Brocard–Ramanujan n! + 1 = m² has finitely many solutions | Overholt 1993 (weak abc suffices) [RECALL] | paper | low |
| The Erdős–Woods conjecture | Langevin 1990s [RECALL] | paper | low |
| Fermat–Catalan: finitely many coprime solutions of x^p + y^q = z^r with 1/p + 1/q + 1/r < 1 (as distinct powers) | folklore / Darmon–Granville 1995 discussion [RECALL] | paper | low; beal.bounded is the exponents-≥3 corner, in Lean |
| Weak Hall: \|y² − x³\| ≫ x^{1/2 − ε} when nonzero | folklore (abc applied to y² − x³) [RECALL] | paper | low; a few lines |
| Infinitely many non-Wieferich primes | Silverman 1988 [RECALL] | paper | low; short |
| Szpiro's conjecture (conductor bounds the discriminant) | Oesterlé 1988 (abc ⇒ Szpiro, via Frey curves) [RECALL] | paper | medium: needs elliptic-curve conductors and discriminants |

## If oai.abcExplicit holds

| consequence | route | status | could a formalisation fail? |
|---|---|---|---|
| Every coprime solution has C^z ≤ cutoff(1/22)^24: Beal is a finite search in principle | `beal_bounded_of_explicit_abc` (Beal) | **Lean** | — |

## If oai.abcNF holds

| consequence | route | status | could a formalisation fail? |
|---|---|---|---|
| Effective Mordell: computable height bound for rational points on curves of genus ≥ 2 | Elkies 1991 (effective abc over number fields ⇒ effective Mordell) [RECALL] | paper | medium: Belyi maps; effectivity needs explicit abc over K |
| No Siegel zeros for L(s, χ_D), D < 0, via abc | Granville–Stark 2000 (needs a uniform abc over number fields) [RECALL] | paper | check uniformity: OpenAI's number-field abc may not be uniform enough |

## If oai.beal holds

| consequence | route | status | could a formalisation fail? |
|---|---|---|---|
| Beal's conjecture (this repository's `BealConjecture`) | `bealConjecture_iff` (Beal) | **Lean** | — |
| Fermat's Last Theorem, by a route avoiding modularity | `fermatLastTheorem_of_beal` (Beal) | **Lean** | — |

## Proved here unconditionally along the way

| result | theorem |
|---|---|
| ζ_{ℚ(ζ_q)}(s) = ∏_χ L(s, χ*) for Re s > 1 | `cyclotomicFactorization` (TreesCyclotomic) |
| Landau: a continuation of ζ_K has Z s ≠ 0 on Re s ≥ 1, s ≠ 1, every K | `continuation_ne_zero_of_one_le_re` (TreesLandau) |
| Beal for polynomials over a field (exponents ≥ 3, nonzero in the field) | `polynomial_beal` (Beal) |
| Beal at (n, n, n) is Fermat for n; holds outright when 3 \| n or 4 \| n | `bealFor_of_dvd` (Beal) |
| Beal follows from six signature families (OpenAI's split, ported) | `bealConjecture_of_families` (Beal) |
| Collatz holds if every n ≥ 2 has a Terras-map iterate below n (stopping-time reduction) | `collatzConjecture_of_drops` (Collatz) |
| Terras's lemma: T^i(2^i m + r) = 3^j m + T^i r; the first i steps depend only on n mod 2^i | `iterate_T_two_pow_mul_add` (Collatz) |
| A certified density: at least 63422/65536 > 96.7% of n drop below themselves within 16 Terras steps | `density_drops_sixteen` (Collatz) |
| Terras–Everett: almost all n (natural density 1) have finite stopping time | `tendsto_density_drops` (Collatz) |
| A power saving: at most 3·9^δ·X^(1−δ) of the n < X fail to drop, δ = log(1/ρ)/log 9 ≈ 0.0158 | `card_not_drops_le_rpow` (Collatz) |
| Sharper saving: at most (2+2√2)/ρ·X^(1−δ') of the n < X fail to drop, δ' = log(1/ρ)/log(2/ρ) ≈ 0.048 | `card_not_drops_le_rpow'` (Collatz) |
| Almost every n reaches some T^i n < 3·n^θ, θ = log₂(15/8) ≈ 0.907 (density 1) | `tendsto_density_goesBelow` (Collatz) |
| Korec's exponent: for every θ > log 3/log 4 ≈ 0.7925, almost every n reaches some T^i n < 3·n^θ (density 1) | `tendsto_density_goesBelowAt_of_lt` (CollatzTheta) |
| Syracuse iterates are Collatz iterates: Syr^i n = Col^k n for some k (odd n) | `exists_collatz_iterate_eq_syr` (CollatzTao) |
| Tao's Lemma 2.1: valuation vectors of the Syracuse map are i.i.d. geometric. One residue class mod 2^(\|a\|+1) per vector a; the congruence is 3^n N + F(a) ≡ 2^\|a\| | `card_matches` (CollatzTao) |
| Syr^n(N) mod 3^n depends only on N's valuation vector: it equals 2^(−\|a\|) F(a), the Syracuse random variable's value | `syr_iterate_zmod` (CollatzTao) |
| Syr n mod 3 is fixed by the parity of ν₂(3n+1): it is ≡ 1 if even and ≡ 2 if odd. So 3 ∤ Syr n, and Syrac(ℤ/3) = (0, 1/3, 2/3) | `syr_mod_three` (CollatzTao) |
| Tao's pairing (§7, (7.4)–(7.6)): χ_{n+2}(ζ) = Σ_b 2^(−b) G_b(ζ2^(−b)) χ_n(ζ2^(−b) mod 3^n). At b = 3, \|G\| = 2\|cos(π·2u/3^m)\| (the Lemma 7.2 identity) | `chiT_pair` (CollatzTao) |
| Tao (7.5) and Lemma 7.2: \|χ_n\| ≤ M_n ≤ 1 (pair majorant), and a white b = 3 point gives \|f\| ≤ 1 − 2ε² | `norm_chiT_le_pairMaj` (CollatzTao) |
| Tao Lemma 7.4: for a phase field θ (θ(j+1,l) ≡ 9θ, θ(j,l−1) ≡ 2θ mod ℤ), black points (\|θ\| ≤ ε) lie in triangles whose R-neighbourhoods are white, when 18^R ε ≤ 1/100 | `black_triangle` (CollatzTaoBlack) |
| Tao's θ(j,l) = signed frac of ξ 9^{j−1} 2^{−(l−1)}/3^n is a phase field with \|θ\| ≥ 3^{−n} for 3 ∤ ξ, 2(j−1) < n; so Lemma 7.4 holds for it | `tao_black_triangle` (CollatzTaoBlack) |
| Tao's Q as a recursion on frequencies: \|χ_n\| ≤ M_n ≤ Q_n, where Q weights a white b = 3 pair by 2(1−2ε²); reduction mod 9 keeps the phase of 9y (Tao's 3^{2j−2}) | `pairMaj_le_pairQ` (CollatzTaoBlack) |
| \|χ_n(ζ)\| ≤ QG(taoθ n ζ) on Tao's (j,l) grid (Tao (7.35)): a pair step with b moves (j,l) → (j+1, l+b); a white b = 3 pair at (j,l) costs 1 − 2ε² | `norm_chiT_le_QG` (CollatzTaoBlack) |
| Tao Lemma 7.6: the holding time Hold = (first j with b_j = 3, b_[1,j]) is a probability law on ℕ² with mean (4,16), exponential tail E(21/20)^{j+l} < ∞, and non-degenerate support | `summable_hold_mul_exp` (CollatzTaoHold) |
| Tao (7.35) at finite horizon: the grid recursion QG equals a sum over the first b = 3 step with kernel Pascal'^{*m}, which is Hold: hold(m+1, N) = ¼ Pascal'^{*m}(N−3) | `QG_renewal` (CollatzTaoHold) |
| b_[1,m+1] (Tao's l-coordinate) is negative binomial C(L−1,2m+1)/2^L, and P(b_[1,m+1] = L) ≤ 1/(2√(2m+2)) (uniform local bound; C(n,k)/2^n ≤ 1/√(k+1)) | `pc_succ_le` (CollatzTaoHold) |
| Tao's Lemma 2.2 shape for the l-coordinate: C(n,k)/2^n ≤ (2/√(k+1))(e^{−(n−2k)²/(8k)} + e^{−\|n−2k\|/8}); so P(b_[1,m+1] = L+1) ≪ m^{−1/2} G(L − 4m − 2) | `pc_succ_le_gauss` (CollatzTaoHold) |
| Tao's walk as a probability space (ℕ^ℕ, infinitePi Pascal): P(B_m = L) = Pascal^{*m}(L); the Hold-renewal Green's function P(b_{j+1} = 3, B_{j+1} = s+3) = ¼ Pascal^{*j}(s) ≪ j^{−1/2} G(s − 4j) | `green_le` (CollatzTaoWalk) |
| QG is Tao's expectation over the walk: E_P[Π_{i<K} c_{b_{i+1}}(j+i, l+b_[1,i])] = QG K j l; so \|χ_n(ζ)\| ≤ E_P[...] (Tao (7.10)/(7.28), finite horizon) | `integral_wprod` (CollatzTaoWalk) |
| Block laws of Tao's walk at any offset: a run of m non-3 pair sums with total L has probability Pascal'^{*m}(L); followed by b = 3 it is a Hold block with probability hold(m+1, L+3) | `P_holdBlock` (CollatzTaoWalk) |
| Tao Lemma 7.7 union bound: P(first renewal point above level s is (j,l)) ≤ Σ_{i<j, l''≤s} P(renewal at (i,l'')) · hold(j−i, l−l''), via independence of past and future | `P_FP_le` (CollatzTaoWalk) |
| Overshoot of first passage on Tao's walk: Σ_j P(first renewal point above s is at (j,l)) ≤ 21·C·(20/21)^{l−s}; renewal density Σ_i P(B_i = L) ≤ 1 | `tsum_FP_le` (CollatzTaoWalk) |
| Chernoff lower tail on Tao's walk: E y^{B_m} = (y²/(2−y)²)^m, so P(B_m ≤ x) ≤ (y²/(2−y)²)^m / y^x for 0 < y ≤ 1; e.g. P(B_m ≤ 3m) ≤ (27/32)^m | `P_B_le_chernoff` (CollatzTaoWalk) |
| Exponential moment of Tao's first-passage time: first passage is unique (Σ P ≤ 1), B_j ≥ 2j a.s., so E e^{η j_FP} ≤ 1 + O(η (s+1) e^{ηs/2}) — the input of Prop 7.8 Case 2, without Gaussian localization | `tsum_FP_exp_le` (CollatzTaoWalk) |
| Late first passage on Tao's walk: P(j_FP ≥ J) ≤ ρ^{i₀}/((1−ρ)y^s) + (s+1)(3/4)^{J−i₀}, ρ = y²/(2−y)² — Chernoff on B_{i₀} plus the Hold time tail (input of Prop 7.8 Case 3) | `tsum_FP_late_le` (CollatzTaoWalk) |
| Strong Markov at first passage (Tao (7.45), inequality form, penalty kept): QG K j l ≤ Σ_{j'≤K} Σ_{l'} P(FP s j' l')·c(j+j'−1, l+l'−3)·QG(K−j')(j+j', l+l') + P(no first passage by K) | `QG_le_FP` (CollatzTaoWalk) |
| First passage over any level s happens almost surely on Tao's walk: Σ_{(j,l)} P(FP s j l) = 1 (no b = 3 in n steps has probability (3/4)^n; B_j ≥ 2j) | `tsum_FP_eq_one` (CollatzTaoWalk) |
| Upper-tail Chernoff for B_m (P(B_m ≥ x) ≤ (y²/(2−y)²)^m / y^x, 1 ≤ y < 2) and early first passage P(j_FP ≤ J) ≤ (y²/(2−y)²)^J / y^{s+1} | `tsum_FP_early_le` (CollatzTaoWalk) |
| Tao (7.42) 1/max(m−r,1) ≤ (1/m)exp(r log m/(m−1)) and the Case 1 average of Prop 7.8: E_Hold[max(m−R,1)^{−A}] ≤ m^{−A}/(1 − 4A log m/(m−1)) | `case1_average` (CollatzTaoWalk) |
| Tao Prop 7.8 Case 1 step, in our convention: with Qt = cw(j−1,l−3)·QG and max(N−j',1)^A Qt ≤ M for j' > N−m, Qt(N−m,l) ≤ cw(N−m−1,l−3)(M m^{−A}/(1−4A log m/(m−1)) + (3/4)^m) | `Qt_case1` (CollatzTaoWalk) |
| Tao Prop 7.8 Case 1 in (7.41) form, with gain: at a white point (N−m, l), if 4A log m/(m−1) ≤ ε² and 4(3/4)^m m^A ≤ ε², then Qt(N−m,l) ≤ (1 − ε²/2)·m^{−A}·M where M bounds max(N−j',1)^A Qt for j' > N−m | `Qt_case1_white` (CollatzTaoWalk) |
| First-passage window: first passages with j ≥ J or overshoot > R have mass ≤ (late-passage Chernoff bound) + 441·C·(20/21)^{R+1}; with Σ P(FP) = 1 the window j < J, l ≤ s+R carries the rest | `tsum_FP_outside_le` (CollatzTaoWalk) |
| Uniform first-passage window: ∃ R₀, ∀ R ≥ R₀, ∀ s, P(j_FP ≥ ⌊3s/10⌋+R+1 or overshoot > R) ≤ 1/2 (y = 9/10, ρ² ≤ y⁷, i₀ = ⌊(2s+6)/7⌋ + ⌊R/2⌋) | `window_half` (CollatzTaoWalk) |
| Case 2's white window (Tao (7.51), geometric half): each black point (j,l) lies in a triangle with apex row ls ≥ l such that every (j+j', l+l') with j' ≤ ⌊3(ls−l)/10⌋+R and ls < l+l' ≤ ls+R is white (9^{⌊3s/10⌋} ≤ 2^s) | `tao_window_white` (CollatzTaoBlack) |
| Tao Prop 7.8 Case 2 (conditional): Qt(N−m,l) ≤ m^{−A}·M, given window whiteness and largeness of m−j', window probability ≥ 1/2, η = A log m/(m−1) small against ε²/(s+1), and first passage by step m except on mass ≤ ε² m^{−A}/16 | `Qt_case2` (CollatzTaoWalk) |
| No first passage by step m: P(⋂_{j'≤m} no FP over s at j') ≤ ρ^{i₀}/(1−ρ)/y^s + (s+1)(3/4)^{m+1−i₀}, ρ = y²/(2−y)² (the late-passage hypothesis of Case 2) | `P_no_FP_by_le` (CollatzTaoWalk) |
| Late passage beats every power: ∀ A, c > 0, ∃ m₀, ∀ m ≥ m₀, ∀ s with 10s ≤ m, P(no FP over s by step m) ≤ c·m^{−A} (explicitly ≤ 121/40·0.83^m + (m+1)·0.87^m) | `P_no_FP_by_small` (CollatzTaoWalk) |
| Large-m parameters: Case 1's thresholds (4A log m/(m−1) ≤ ε², 4(3/4)^m m^A ≤ ε²) hold for m ≥ m₁(A,ε); Case 2's 10s ≤ m, exp(η/2)·20/21 ≤ 41/42 and 882·21·C·η(s+1)e^{ηs/2} ≤ ε²/8 hold for m ≥ m₀(A,ε) uniformly in s ≤ m/log² m (Tao's Case 2 range) | `case2_params` (CollatzTaoWalk) |
| Tao Prop 7.8 Case 2 for Tao's phase, large m: ∃ R₀, for R ≥ R₀, 1 ≤ R, 18^R ε ≤ 1/100, A, there is m₀ such that for m ≥ m₀ a black (N−m−1, l−3) of taoθ has a triangle top ls with ls−(l−3) ≤ m/log² m ⇒ Qt(N−m,l) ≤ m^{−A}·M | `tao_Qt_case2` (CollatzTaoWalk) |
| Tao (7.52) for our triangles: \|θ(j,l)\| ≥ 9^{j−1}/3^n for 3∤ξ, 2(j−1)<n, so a point (j,l) in a triangle with top row ls satisfies 100(ls−l) ≤ 317(⌈n/2⌉+1−j) | `tao_tri_depth` (CollatzTaoBlack) |
| Case 3's late first passage: for m ≥ m₀(A,c) and 100s ≤ 317(m+1), Σ_{j ≥ ⌊4m/5⌋} P(FP s j ·) ≤ c·m^{−A} (Chernoff at y = 997/1000, ratio 3.989 < 4) | `late_08_small` (CollatzTaoWalk) |
| Tao (7.53) as a recursion: QG(K,j,l) ≤ Vit(ss), first passage iterated over any list of levels ss with the penalty cw kept at each landing point (Vit monotone in its terminal function) | `QG_le_Vit` (CollatzTaoWalk) |
| First passage is local in time (Tao (7.48), time half): P(renewal at step i, height l'') ≤ √2/√(i+1), hence Σ_l P(FP s j l) ≤ 185220·√2·C/√(j+1) for every level s | `tsum_FP_time_le` (CollatzTaoWalk) |
| Lemma 7.4 uniqueness: two all-black triangles of a phase with white points within box distance R ≥ 1 outside them and corners at j ≥ 1 that share a point have the same corner (triangles are unit-step connected) | `tri_unique` (CollatzTaoBlack) |
| Tao (7.48) in time with its Gaussian: Σ_l P(FP s j l) ≤ 1905120·√2·C·G(s+3−4j, j+1)/√(j+1), G(x,V) = e^{−x²/(64V)} + e^{−\|x\|/400} | `tsum_FP_time_gauss` (CollatzTaoWalk) |
| Late first passage, sharp form: P(j_FP ≥ J) ≤ P(B_{i₀} ≤ s) + i₀·(3/4)^{J−i₀} (split at the last renewal; B monotone) | `tsum_FP_late_sharp` (CollatzTaoWalk) |
| First passage concentrates at scale √s: P(j_FP ≥ J) ≤ e^{−u(4i₀−s)+2su²} + i₀(3/4)^{J−i₀} and P(j_FP ≤ J) ≤ e^{−u(s+1−4J)+2(s+1)u²} (4J ≤ s+1), for 0 < u ≤ 1/2 (Chernoff at y = 1 ∓ u; log(1+x)−log(1−x) ≥ 2x) | `fp_conc_late` (CollatzTaoWalk) |
| First passage near an s'-separated set S (radius D): P(j_FP within D of S) ≤ ((J₁+2D−J₀)/s'+1)(2D+1)·C'/√(J₀+2) + P(j_FP ≤ J₀) + P(j_FP ≥ J₁) (Lemma 7.10's counting step) | `sum_FP_near_sep` (CollatzTaoWalk) |
| Lemma 7.10 geometry: a point of Δ' just above Δ's top row, reached ≈ s/4 steps after a point of Δ (9^{j₁−j₀} ≤ 2^{ls−l₀}), is within l₁ − ls of Δ''s corner time with Δ''s lower tip above ls; corner times of such triangles with tops reaching ls + h are x-separated when 9^x ≤ 2^{h−a} | `tri_land_corner` (CollatzTaoBlack) |
| Fresh walk after first passage: P(FP s j l ∩ {b_{j+1..j+n} ∈ E}) = P(FP s j l)·P(b_{1..n} ∈ E) for any E (blocks are stationary; R_j ⟂ Rb_j); increment tail P(FP ∧ B_{j+n} − B_j ≥ x) ≤ P(FP)·(y²/(2−y)²)^n/y^x | `P_FP_inter_Rb` (CollatzTaoWalk) |
| Few renewals is rare: E(1/2)^{N₃(τ)} = (7/8)^τ for N₃(τ) the number of b = 3 steps among the first τ, hence P(N₃(τ) < p) ≤ (7/8)^τ·2^p (p renewal blocks end by time τ) | `P_N3_lt` (CollatzTaoWalk) |
| Triangle families: in a same-corner family (Tao's black triangles, via tri_unique), landing just above Δ's top in a member of size ≥ s' puts the time within a after its corner time, and corner times of such members are x-separated (9^x ≤ 2^{h−a}, a ≤ h ≤ s') | `land_near_corner` (CollatzTaoBlack) |
| Lemma 7.10 window split: for a SameCorner family, P(walk visits a member of size ≥ s' within τ steps after first passage over s) ≤ early + late + overshoot + increment terms + P(j + j_FP within a before / τ after a BigNear corner time) | `window_split` (CollatzTaoWalk) |
| Lemma 7.10 near term: P(j_FP ∈ (J₀,J₁) near a BigNear corner time) ≤ ((J₁+2D−J₀)/(x+1)+1)(2D+1)·C'/√(J₀+2), D = a + τ, 9^x ≤ 2^{h−a}, a ≤ h ≤ s' | `near_term_le` (CollatzTaoWalk) |
| Tao Lemma 7.10 (window form, explicit): for a SameCorner family, P(visit to a member of size ≥ s' within τ steps after first passage over s) ≤ e^{−u(s+1−4J₀)+2(s+1)u²} + e^{−u'(4i₀−s)+2su'²} + i₀(3/4)^{J₁−i₀} + 441C(20/21)^{b+1} + (y²/(2−y)²)^τ/y^c + ((J₁+2D−J₀)/(x+1)+1)(2D+1)C'/√(J₀+2) | `lemma710_window` (CollatzTaoWalk) |
| Tao Lemma 7.10, asymptotic window form: for fixed T ≥ 1, a, b, c, τ, h, x, y and δ > 0, for all large s, P(visit to a member of size ≥ s' within τ steps after first passage over s) ≤ 2e^{−2T²} + δ + 441C(20/21)^{b+1} + (y²/(2−y)²)^τ/y^c + 6(2T+1)(2D+1)C'/(x+1) | `lemma710_large` (CollatzTaoWalk) |
| QG is controlled by the chance of few white renewal steps: wprod ≤ (1−2ε²)^{#white renewal steps}, so QG K j l ≤ P(#white ≤ K₀) + (1−2ε²)^{K₀+1} (Tao's step (7.55) → (7.56)) | `QG_le_few_white` (CollatzTaoWalk) |
| QG is submultiplicative in time: QG(K,j,l) ≤ QG(τ,j,l)·sup_{l''} QG(K−τ, j+τ, l''); hence QG(K,j,l) ≤ (P(#white renewal steps in the first τ ≤ K₀) + (1−2ε²)^{K₀+1})·Bnd | `QG_le_few_white_mul` (CollatzTaoWalk) |
| Remainder bound from the induction hypothesis: if (max(N−j',1))^A·Qt(N,j',l') ≤ M on (N−m, N], then QG(K, j'', l'') ≤ M(2/K)^A + M(3/4)^{K/2} + (3/4)^K for N − m ≤ j'', K = N − j'' ≥ 2, uniformly in l'' | `QG_rest_le` (CollatzTaoWalk) |
| Uniform (7.51): for R ≥ R₀, any phase θ and any member of BlackTris θ ε R containing (j,l) with j ≥ 1, first passage over the triangle's top lands on a black point with probability ≤ 1/2 | `exit_black_le_half` (CollatzTaoWalk) |
| Lemma 7.9's trial chain on paths: chainS counts white landings among R trials (first black renewal point, then first passage over its triangle's top), restarting from each landing; it depends only on the first n steps | `chainS_congr` (CollatzTaoWalk) |
| Strong Markov for locally determined data: if {D = some d} depends on the first τ(d) steps and G d on the first m(d) steps, then ∫ Σ_d 1[D=some d]·F d·G d(shift by τ d) = Σ_d F d·P(D=some d)·∫ G d | `lintegral_local_markov` (CollatzTaoWalk) |
| One trial's moment: if first passage over s from y lands black with mass ≤ 1/2, then weighting white landings by λ ≤ 1 and black ones by 1 has expectation ≤ λ + (1−λ)/2 | `lintegral_exit_moment` (CollatzTaoWalk) |
| Lemma 7.9's moment bound: if first passage from each black point over its triangle's top lands black with mass ≤ 1/2, then E[λ^{#white landings among R trials}; finished] ≤ (λ + (1−λ)/2)^R | `lintegral_gL_chainS` (CollatzTaoWalk) |
| Lemma 7.9, tail form: with triangles from BlackTris θ ε R (R ≥ R₀) containing each black point, P(R trials finish within n steps with ≤ K₀ white landings) ≤ 2^{K₀}(3/4)^R | `P_chainS_few_white` (CollatzTaoWalk) |
| Few white renewal steps force an unfinished trial chain or a rare event: with φ(a,b) = θ(a+1,b+3), P(wcount_n ≤ K₀) ≤ P(chainS R n (j,l) = none) + 2^{K₀}(3/4)^R | `P_wcount_le_chain` (CollatzTaoWalk) |
| Deterministic trial speed: with renewals every G steps and b ≥ 2, first passage over L comes by L/2+1+G; with ≤ K₀ white renewals in [1,(K₀+1)G], a black renewal comes by (K₀+1)G | `firstBlackT_fast` (CollatzTaoWalk) |
| Deterministic (7.68): with block budgets τ(q+1) = τ q + (K₀+1)G + s'_q/2 + 1 + G, on G2 with renewal gaps ≤ G, ≤ K₀ white renewals, and black points before τ_q + (K₀+1)G having triangle level < s'_q, the trial chain finishes | `chainS_finishes` (CollatzTaoWalk) |
| Renewal gaps are short: for G ≥ 1, P(some G consecutive steps before W contain no renewal) ≤ W·(3/4)^G | `P_not_Gaps` (CollatzTaoWalk) |
| After first passage over s, few white renewals force a renewal gap, a finished trial chain with ≤ K₀ white landings from the landing point, or a Lemma 7.10 window event for some block | `fp_few_white_cases` (CollatzTaoWalk) |
| P4 explicit: P(≤ K₀ white renewals from (j,l) within K steps) ≤ P(late first passage) + n₀(3/4)^G + 2^{K₀}(3/4)^R + Σ over blocks of Lemma 7.10's window events after first passage | `P_cntW_few` (CollatzTaoWalk) |
| Lemma 7.10 per block, uniformly: for every η > 0 there is L such that for any window length w, eventually in s, the window event after first passage with triangle size s' ≥ L(w+1) has probability ≤ η | `win_block_small` (CollatzTaoWalk) |
| P4 asymptotic: for every K₀ and ζ > 0 there are n₀ and s₀ such that from any point at depth s ≥ s₀ of a SameCorner family member, P(≤ K₀ white renewals within K steps) ≤ P(first passage after K − n₀) + ζ | `P4_small` (CollatzTaoWalk) |
| P4 for Tao's phase: for every K₀ and ζ > 0 there are n₀, s₀, R₀ such that from any point of Tao's triangle family at depth s ≥ s₀ in the strip, P(≤ K₀ white renewals within K steps) ≤ P(first passage after K − n₀) + ζ | `P4_tao` (CollatzTaoWalk) |
| Case 3 first factor: at a point (N−m, l) of Tao's triangle family with depth > m/log² m, the weighted walk over the first m − ⌊m/10⌋ steps has QG ≤ β for any β > 0 and all large m | `case3_first` (CollatzTaoWalk) |
| Case 3 of Tao's Prop 7.8: at a point (N−m, l) of Tao's triangle family with depth > m/log² m, the induction hypothesis on (N−m, N] gives Qt(N−m, l) ≤ m^{−A}·M for all large m | `Qt_case3` (CollatzTaoWalk) |
| Case 3 of Tao's Prop 7.8 in the φ = taoθ convention of Case 2: at a black point whose θ-point (N−m−1, l−3) lies in Tao's family with depth > m/log² m, Qt ε (taoθ n ξ) N (N−m) l ≤ m^{−A}·M for all large m | `Qt_case3_tao` (CollatzTaoWalk) |
| The step of Tao's Prop 7.8: for Tao's phase, the bound max(N−j',1)^A·Qt ≤ M on (N−m, N] gives Qt(N−m, l) ≤ m^{−A}·M at every l (N−m ≥ 2) for all large m, combining Cases 1, 2, 3 | `Qt_step_tao` (CollatzTaoWalk) |
| Tao's Proposition 7.8, (7.41), for Tao's phase: for R large, every A and ε small (18^R ε ≤ 1/100), there is C with max(N−j,1)^A·Qt ε (taoθ n ξ) N j l ≤ C for all n, ξ with 3 ∤ ξ, 2(N−1) < n ≤ 2N, 2 ≤ j ≤ N, and all l | `prop78_tao` (CollatzTaoWalk) |
| Tao's (7.37) for his phase on the full strip: max(N−j,1)^A·Qt ε (taoθ n ξ) N j l ≤ C for 1 ≤ j ≤ N, 2(N−1) < n ≤ 2N, all l | `prop78_tao_all` (CollatzTaoWalk) |
| Character orthogonality and Plancherel on ℤ/3^n: Σ_Y e(ξY) = 3^n·[ξ = 0], Σ_ξ \|ĝ(ξ)\|² = 3^n Σ_Y g(Y)² | `plancherel` (CollatzTaoMix) |
| Tao's (6.10) reduction on ℤ/3^n: Osc_{m,n}(g)² ≤ Σ_{ξ·3^m ≠ 0} \|ĝ(ξ)\|² (coset averages keep the low frequencies) | `osc_sq_le` (CollatzTaoMix) |
| Tao's offset X_n = Σ_j 3^j 2^{−a_[1,j+1]} in ℤ/3^N: splitting X_{p+q} = X_p + 3^p 2^{−a_[1,p]} X_q(shifted), and χ_n(ζ) = E e(ζ X_n) | `xsN_add` (CollatzTaoMix) |
| Tao's §6 factorization: for an event on a_1..a_p with a_[1,p] = l, the transform of P(X_{p+q} = · ∧ Ev) is a p-coordinate sum times χ_q((ξ mod 3^q)·2^{−l}) | `fhat_glaw_split` (CollatzTaoMix) |
| Tao's Lemma 6.2 / Corollary 6.3: the offset map is injective on tuples with a_[1,p+1] = l; if both integer offsets F_l are below 3^N, equal residues mod 3^N force equal tuples | `xsN_inj` (CollatzTaoMix) |
| Tao's (6.11): for an event on a_1..a_{k+1} inside {a_[1,k+1] = l, F_l < 3^n}, the high-frequency mass of P(X_n = · ∧ Ev) is ≤ B²·3^n·2^{−l} when \|χ_{n−k−1}\| ≤ B at the high frequencies | `high_mass_le` (CollatzTaoMix) |
| Geom(2) tuples: E Π_i t_i^{a_i+1} = Π_i t_i/(2−t_i) for 0 ≤ t_i < 2, with Markov, union bounds and marginals for events on tuples | `hasSum_weight_mul_prod` (CollatzTaoMix) |
| Tail bounds for Geom(2) partial sums: E u^{S_j} = (u/(2−u))^{j+1}; P(S_j ≤ L) ≤ (u/(2−u))^{j+1}/u^L; P(M·2^{S_j} < 3^{j+1}) ≤ 1/M; P(M < (3/2)^{a_i+1}) ≤ 3/M | `Pr_E1_fail` (CollatzTaoMix) |
| Tao §6 decomposition: for pairwise disjoint events Ev_i, Osc_{m,n}(law of X_n) ≤ Σ_i Osc(restricted law on Ev_i) + 2·P(no Ev_i) | `osc_decomp` (CollatzTaoMix) |
| Tao §6 crossing events G_{p,l}: pairwise disjoint; on each, F_l < 3^N and 3^N 2^{−l} ≤ M; outside all of them a regularity event fails or there is no crossing | `not_Gev_imp` (CollatzTaoMix) |
| Oscillation chain inequality Osc_{m,n}(g) ≤ Osc_{n',n}(g) + Osc_{m,n'}(push g), and Tao's consistency (1.23): law of X_n mod 3^{n'} is the law of X_{n'} | `push_glaw` (CollatzTaoMix) |
| Tao §4 main step, ℓ¹ form: Σ over valuation vectors l (common length, Σl+1 ≤ k) of \|P(vec(N)=l) − 2^{−Σl}\| ≤ total-variation error of N mod 2^k against uniform odd residues | `sum_abs_matches_le` (CollatzTaoVal) |
| Tao Prop 1.9 (finite TV form): Σ_b \|P(vec_n(N)=b) − 2^{−\|b\|}\| ≤ 2δ + 2·3^n(2/3)^k, δ the TV error of N mod 2^k against uniform odd residues | `prop19` (CollatzTaoVal) |
| Tao §3 one-step inequality: under Prop 1.11, P(orbit of N_{x^{α²}} reaches x^α then N₀) ≥ P(orbit of N_{x^α} reaches x then N₀) − C(x^{−c} + log^{−c} x) | `B_step` (CollatzTaoPass) |
| Tao §3 chain: under Prop 1.11, B(z^{α^k}) ≥ B(z) − C log^{−c} z uniformly in k (geometric error sum) | `B_chain` (CollatzTaoPass) |
| Tao Thm 3.1 (first part), from Prop 1.11: P(Syr_min(N_x) > N₀) ≪ log^{−c} N₀ for N_x logarithmic on odd [x, x^α], uniformly in x | `thm31_block` (CollatzTaoPass) |
| Tao Thm 3.1 (second part, odd m), from Prop 1.11: Σ_{odd m≤X, Syr_min(m)>N₀} 1/m ≪ log^{−c} N₀ · (1 + log X) | `thm31_odd` (CollatzTaoPass) |
| Tao Thm 1.3 (TaoAlmostBounded) from Prop 1.11: for any α > 1, Prop111 α → almost all N (log density) have a Collatz iterate ≤ f(N) | `tao_of_prop111` (CollatzTaoPass) |
| Tao (1.19) deterministic step: for odd N with valuation sum \|a\| over n Syracuse steps, 2^{\|a\|} Syr^n N ≤ 3^n (N + 2^{\|a\|}) | `syr_iterate_le` (CollatzTaoPass) |
| Lower tail of the Geom(2)^n valuation sum below 1.7n: P(Σ(b_i+1) < k) ≤ ρ^n with ρ = (10^17/(13^10·7^7))^{1/10} < 1 when 10k ≤ 17n | `Pr_vsum_lt_rho` (CollatzTaoPass) |
| Residue classes of a logarithmic block: for odd c < M (M even, M ≤ a, a+M ≤ b), \|Σ_{N∈[a,b], N≡c mod M} 1/N − log(b/a)/M\| ≤ 1/a | `class_sum_bounds` (CollatzTaoPass) |
| N_y mod 2^k is close to uniform: the TV error δ of Prop 1.9 under the logarithmic weight on [a,b] is ≤ 2^k/(a·W) | `delta_le` (CollatzTaoPass) |
| (1.19) probabilistic step: under Log(odd ∩ [a,b]), P(valuation sum over n steps < κ) ≤ ρ^n + 2·2^{3n}/(aW) + 2(8/9)^n for 10κ ≤ 17n | `plog_small_le` (CollatzTaoPass) |
| Tao (1.19): for 1 < α with α³ ≤ 201/200, P(T_x(N_y) = ∞) ≤ C x^{−c} for y = x^α, x^{α²} (N_y logarithmic on odd [y, y^α]) | `eq119` (CollatzTaoPass) |
| Tao Lemma 2.2 (two-sided): for Geom(2) partial sums, P(\|S_j − 2(j+1)\| ≥ λ) ≤ 2 exp(−λ²/(32(j+1))) for 0 ≤ λ ≤ 4(j+1) | `Pr_Ssum_dev` (CollatzTaoPass) |
| Tao (5.12), model form: under Geom(2)^n, P(∃ j < n, \|S_j − 2(j+1)\| ≥ λ) ≤ 2n exp(−λ²/(32n)) for 0 ≤ λ ≤ 4n | `Pr_dev_uniform` (CollatzTaoPass) |
| Transfer to N_y: a valuation event with finite complement has Plog ≤ P_Geom + 2·2^k/(aW) + 2·3^n(2/3)^k | `plog_event_le` (CollatzTaoPass) |
| Tao (5.12) on a logarithmic block: P(some partial valuation sum of N deviates by ≥ λ) ≤ 2n e^{−λ²/(32n)} + 2·2^k/(aW) + 2·3^n(2/3)^k | `plog_dev_le` (CollatzTaoPass) |
| Orbit tracking: for odd N, (3^j/2^s) N ≤ Syr^j N ≤ (3^j/2^s) N + 3^j with s the valuation sum of the first j steps | `syr_track` (CollatzTaoPass) |
| Event identity behind Tao (5.18): for odd N, M, (vvec n N = a ∧ Syr^n N = M) ⟺ 3^n N + F(a) = 2^{\|a\|} M; at most one N per (a, M) | `vvec_syr_iff` (CollatzTaoPass) |
| Tao (5.14): off the deviation event, for odd N ≥ 4^{n0}, Syr^i N is within a factor 2^{λ+1} of (3/4)^i N for i ≤ n0 | `track_of_not_dev` (CollatzTaoPass) |
| Prop 5.2 event identity (deterministic): under tracking within Γ up to n ≥ m0 ≥ 1, with (4/3)Γ² ≤ Λ and ΛΓ² < (4/3)^{m0}, first passage at step n into E ⟺ Syr^{n−m0} N ∈ E' | `window_iff` (CollatzTaoPass) |
| Prop 5.2 before the sum over a: on a block above Γ(4/3)^{m0}x and below (4/3)^{n0}x/Γ, Σ_{m0≤n≤n0} P(Syr^{n−m0} ∈ E' ∧ ¬Dev) ≤ P(Pass_x ∈ E) ≤ that sum + P(Dev) | `plog_pass_window` (CollatzTaoPass) |
| Tao (5.19): for odd M, P(vvec k N = v ∧ Syr^k N = M) = 3^k/(2^{\|v\|}M − F(v)) / W when the block holds the affine preimage, else 0; P(Syr^k ∈ E' ∧ ¬Dev_k) is the finite sum of these | `plog_point` (CollatzTaoPass) |
| Tao (5.18): an affine preimage N with 3^k N + F(v) = 2^{\|v\|} M exists iff M ≡ syracValue k v (mod 3^k) and F(v) ≤ 2^{\|v\|}M; the point mass is ≤ [M ≡ syracValue] 3^k/(2^{\|v\|}M − F)/W, with equality when the preimage lies in the block | `preimage_iff` (CollatzTaoPass) |
| Upper half of Tao (5.20): P(Syr^k ∈ E' ∧ ¬Dev_k) ≤ (1 + 2·3^k/M₋) W^{−1} Σ_{v ∉ Dev} weight(v) c(syracValue k v), c(X) = Σ_{M∈E', M≡X (3^k)} 3^k/M | `plog_window_le` (CollatzTaoPass) |
| Lower half of Tao (5.20): if every congruent pair (v ∉ Dev, M ∈ E') has its preimage in the block, W^{−1} Σ_{v∉Dev} weight(v) c(syracValue k v) ≤ P(Syr^k ∈ E' ∧ ¬Dev_k) | `plog_window_ge` (CollatzTaoPass) |
| Orientation: Σ_v weight(v) g(syracValue k v) = Σ_X g(X) glaw_k(X) (glaw reads the tuple reversed; weight is reversal-invariant) | `tsum_weight_syrac` (CollatzTaoPass) |
| Tao (5.25): for naturals in one class mod q inside [M0, M1], q Σ 1/M ≤ q/M0 + log(M1/M0) | `harmonic_ap_le` (CollatzTaoPass) |
| Sup bound on Tao's c_n (stands in for Lemma 5.3): c(X) ≤ 3^k Λ/((4/3)^{m0} x) + 2 log Λ for x > 0, Λ ≥ 1 | `cfun_le` (CollatzTaoPass) |
| Tao (5.20)–(5.21) with explicit errors: for m0 ≤ k and c ≤ B, \|Σ_{v∉Dev} weight(v) c(syracValue k v) − Z\| ≤ B (P(Dev_k) + Osc_{m0,k}(Syrac(Z/3^k))), Z = Σ_{M∈E'} 3^{m0} P(Syrac_{m0} ≡ M)/M | `notDev_sum_sub_Z` (CollatzTaoPass) |
| Assembly of Prop 5.2 and (5.20): for R ⊆ [2m0, n0] the steps carrying mass and I ⊆ R those with preimages in the block, #I (W^{−1}(Z − ε) − P(Dev)) ≤ P(Pass_x ∈ E) ≤ #R (1 + δ) W^{−1}(Z + ε) + P(Dev) | `pass_assembly` (CollatzTaoPass) |
| Window location: off Dev_{n0} with N ≥ 4^{n0}, Syr^{n−m0}N ∈ E' forces N ≤ ΓΛ(4/3)^n x and (4/3)^n x ≤ ΓΛN; and for ΓΛa ≤ (4/3)^n x ≤ b/(ΓΛ) the affine preimages of (v ∉ Dev, M ∈ E') lie in [a, b] | `window_location` (CollatzTaoPass) |
| P(Pass_x ∈ E) on a block [a,b] between #I(W^{−1}(Z−ε) − P(Dev)) and #R(1+δ)W^{−1}(Z+ε) + P(Dev), with R, I the steps n ∈ [2m0, n0] where (4/3)^n x lies within ΓΛ of the block; only size and error hypotheses remain | `pass_block` (CollatzTaoPass) |
| Approximation from the block sandwich: with both step counts within D of κW (κ = 2/log(4/3), W ≈ log(b/a)/2 ± 1/a, counts ≈ log(b/a)/log(4/3) ± (2 log G/log(4/3) + 1)), \|P(Pass ∈ E) − κZ\| ≤ κ(ε + δ(B+ε)) + D(1+δ)(B+ε)/W + (1 + R_max)P(Dev) | `approx_of_sandwich` (CollatzTaoPass) |
| One block of Prop 5.2: under size hypotheses, \|P_[a,b](Pass_x ∈ E) − (2/log(4/3)) Z\| ≤ κ(ε + δ(B+ε)) + D(1+δ)(B+ε)/W0 + (n0+2) P(Dev), where Z = Zval x m0 Λ E does not depend on the block | `pass_block_approx` (CollatzTaoPass) |
| Tao's parameters λ = log^{3/5} x, Λ = 2Γ², n0 = ⌊log x/(10 log 2)⌋, m0 = ⌊(α−1) log x/100⌋ satisfy every size hypothesis of pass_block_approx on each block [x^β, x^{βα}] (α ≤ β, βα ≤ α³ ≤ 201/200) once (α−1) log x ≥ 1000 and λ + 1 ≤ (α−1) log x/10⁴ | `sz_hD2` (CollatzTaoPass) |
| Tao's Fourier decay: \|E e(ξ·Syrac(ℤ/3^n)/3^n)\| ≪_A n^(−A) for 3 ∤ ξ (Prop. SyracFourierDecay) | `syracFourierDecay` (CollatzTaoWalk) |
| High-frequency bound in Tao §6: ξ·3^m ≠ 0 and n−m ≤ q ≤ n give (q−(n−m)+1)^A·\|χ_q((ξ mod 3^q)·2^{−l})\| ≤ C_A, via χ_{r+j}(3^j y) = χ_r(y mod 3^r) and Prop 1.17 | `chi_high_le` (CollatzTaoMix) |
| Tao §6 per-piece bound: an event on a_0..a_p pinned to S_p = l with F_l < 3^n has Osc_{m,n} ≤ C_A·(q−(n−m)+1)^{−A}·(3^n 2^{−l})^{1/2}, n = p+1+q | `piece_osc_le` (CollatzTaoMix) |
| Tao §6 assembled (parametric): Osc_{m,n}(law of X_n) ≤ P·L·C_A·√M/(m−P+1)^A + 2·(P/D + 3P/K + (u/(2−u))^P/u^{L₀}) under explicit parameter constraints | `osc_law_le` (CollatzTaoMix) |
| Tao Prop 1.14 near the top ((1.28) for 0.99n ≤ m ≤ n): Osc_{m,n}(Syrac(ℤ/3^n)) ≪_A n^{−A} | `prop114_high` (CollatzTaoMix) |
| Tao Prop 1.14 (fine-scale mixing of Syrac): for every A, Osc_{m,n}(Syrac(ℤ/3^n)) ≪_A m^{−A} for 1 ≤ m ≤ n | `prop114` (CollatzTaoMix) |
| Error terms for Tao's parameters: c ≤ B = 1 + 2 log Λ, ε = B(2n0 e^{−λ²/(32n0)} + K/m0) with K from Prop 1.14, and P(Dev_{n0}) ≤ 2n0 e^{−λ²/(32n0)} + 2·16^{n0}/(aW) + 2(16/27)^{n0} on each block | `tao_hε` (CollatzTaoPass) |
| One block for Tao's parameters: an absolute K with \|P_[x^β, x^{βα}](Pass_x ∈ E) − (2/log(4/3)) Z\| ≤ (600 + 4800K)(λ + 2)/((α − 1) log x) in the regime TaoBig plus four smallness conditions, Z independent of the block | `tao_block` (CollatzTaoPass) |

## Proven in the literature, not formalised here

| result | source | could a formalisation fail? |
|---|---|---|
| Tao: almost all Collatz orbits attain almost bounded values. For any f with f(N) → ∞, Col_min(N) < f(N) for almost all N, in logarithmic density | Tao, arXiv:1909.03562 (2019); Forum Math. Pi 10 (2022) [RECALL] | medium: a long probabilistic argument (3-adic mixing of Syracuse random variables); a real formalisation project. Neither OpenAI's tree (d8a83e95) nor this pin's Mathlib mentions Collatz [read, grep 455] |
| Tao: almost all Collatz orbits attain almost bounded values. For any f with f(N) → ∞, Col_min(N) < f(N) for almost all N, in logarithmic density | Tao, arXiv:1909.03562, §§1.3–5: 3-adic mixing, then stabilisation and a first-passage argument [RECALL] | medium: the reduction is long but elementary probability once Fourier decay is in |

## Cheapest next to formalise

Paper edges whose premises are already in Lean from some claim, and graded "low" for failure risk.

| consequence | from | source | note |
|---|---|---|---|
| Artin's primitive-root conjecture (with Hooley's density) | oai.erh | Hooley 1967 (needs ERH for the non-abelian Kummer fields ℚ(ζ_n, a^{1/n})) [RECALL] | low; the density correction factor needs care. Only OpenAI's all-K ERH covers these fields |
| Brocard–Ramanujan n! + 1 = m² has finitely many solutions | oai.abc | Overholt 1993 (weak abc suffices) [RECALL] | low |
| Effective Chebotarev: least prime in a Frobenius class ≪ (log d_L)² | oai.erh | Lagarias–Odlyzko 1977; Lagarias–Montgomery–Odlyzko 1979 [RECALL] | low for the O; explicit constants fragile |
| Fermat–Catalan: finitely many coprime solutions of x^p + y^q = z^r with 1/p + 1/q + 1/r < 1 (as distinct powers) | oai.abc | folklore / Darmon–Granville 1995 discussion [RECALL] | low; beal.bounded is the exponents-≥3 corner, in Lean |
| Infinitely many non-Wieferich primes | oai.abc | Silverman 1988 [RECALL] | low; short |
| Least quadratic non-residue ≤ 2 log² q; deterministic Miller–Rabin | oai.erh | Ankeny 1952; Bach 1990; Miller 1976 [RECALL] | low for O(log² q); Bach's constant 2 is delicate |
| Nyman–Beurling, Riesz, Weil, Li (λ_n ≥ 0), Speiser: each holds | oai.erh | 1916-1997, one paper each [RECALL] | low (T7) |
| Robin: σ(n) < e^γ n log log n for n > 5040; Lagarias: σ(n) ≤ H_n + e^{H_n} log H_n | oai.erh | Robin 1984; Lagarias 2002 [RECALL] | low; n ≤ 5040 is a finite check (T7) |
| The Erdős–Woods conjecture | oai.abc | Langevin 1990s [RECALL] | low |
| Weak Hall: \|y² − x³\| ≫ x^{1/2 − ε} when nonzero | oai.abc | folklore (abc applied to y² − x³) [RECALL] | low; a few lines |
