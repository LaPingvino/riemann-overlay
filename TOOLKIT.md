# TOOLKIT — what can be used now, and the tools to use it with

**Written `SESSION 451`, 2026-12-16.** Part 1 is the mathematics: which results the three RH proofs supply, where
each is proved in Lean and at which pin, and how far it already reaches this repository's pin. Part 2 is the software:
every tool and guard in this repository, by job. Grades follow `COMPARISON.md`: **[built here]**, **[proved here]**,
**[secondhand]**, and **[RECALL, UNVERIFIED]** for literature quoted from memory and not yet fetched (`R11` applies
before any of it is used).

**The consequences of the claimed results, ERH, abc and Beal, are collected in [`CONSEQUENCES.md`](CONSEQUENCES.md)** (`455`), generated from
`consequences.json` by `tools/consequences.py`. §1.2, §1.3 and §1.5 remain the narrative record; new edges go into the JSON.

## Part 1 — the theorem toolkit

### 1.1 Proved in Lean, by tree

| result | Alpöge (release) | Sernau (both editions) | OpenAI ERH | on this repo's pin |
|---|---|---|---|---|
| RH, Mathlib's `RiemannHypothesis` | `riemannHypothesis` [secondhand: Lean FRO statement] | via `New.grh` | `riemannHypothesis` **[built here]**, 3 axioms | carried as `h` (`Riemann/RH.lean`); **equal as `Prop`s** across trees (`Trees.riemannZetaZerosOnLine_iff`, `Iff.rfl`) |
| L(χ, s) ≠ 0 for Re s > ½, every Dirichlet χ | `LFunction_ne_zero_of_half_lt_re` | `New.grh : DirichletLNonvanishingRightOfHalf` | via Hecke | statement in `Trees.lean`; not yet bridged (`LEADS 450`(a)) |
| GRH, primitive χ, every nontrivial zero | `critAll` (strip form) | strip form | `GRH.generalized_riemann_hypothesis` **[built here]** | `Trees.oaiGRH_of_primitiveDirichletLZerosOnLine` **[proved here]**: strip form ⇒ full form |
| **ERH**, every number field | — (announced 2026-12-07; proofs not public) | — | `ERH.extended_riemann_hypothesis` **[built here]** | `Trees.extendedRiemannHypothesis_of_criticalLine` **[proved here]** |
| finite-order Hecke L: holomorphic in the strip, zeros on the line | — | — | `exists_heckeLFunction` **[built here]** | not restated |
| Artin L: zeros **and poles** in the strip on the line (not Artin's holomorphy conjecture) | — | — | `exists_artinLFunction` **[built here]** | not restated |
| continuation of ζ_K: entire `(s−1)ζ_K`, nonzero at 1 | — | — | `dedekindZeta_criticalLine` **[built here]** | statement as `Trees.CriticalLine` |

### 1.2 Derived here, on this repository's pin (`Riemann/Trees.lean`, standard three axioms each)

| from | to | theorem | what it cost |
|---|---|---|---|
| `CriticalLine` (OpenAI's top statement) | `ExtendedRiemannHypothesis K`, every `K : Type` | `extendedRiemannHypothesis_of_criticalLine` | uniqueness of continuation on `ℂ ∖ {1}` |
| `ExtendedRiemannHypothesis ℚ` | **`RiemannHypothesis`** | `riemannHypothesis_of_extendedRiemannHypothesis_rat` | `ζ_ℚ = ζ` (`dedekindZeta_rat`: one ideal of ℤ per norm), every nontrivial zero lies in the strip (`nontrivial_zero_in_strip`: functional equation) |
| `CriticalLine` | **`RiemannHypothesis`**, the `h` of `Riemann/RH.lean` | `riemannHypothesis_of_criticalLine` | the two rows above |
| ERH for every `ℚ(ζ_q)` + `CyclotomicFactorization q` | GRH, primitive χ, strip form | `primitiveDirichletLZerosOnLine_of_erh` | `L(s, ψ*) = L(s, ψ)` for primitive `ψ` (`LPrim_of_isPrimitive`) |
| — | **`CyclotomicFactorization q`, every `q`** (`452`) | `Cyclotomic.cyclotomicFactorization` | Euler products matched prime by prime: Mathlib's cyclotomic splitting, a fibre count over characters, OpenAI's Euler product for `ζ_K` |
| ERH for every `ℚ(ζ_q)` | **OpenAI's full GRH, no other hypothesis** | `Cyclotomic.oaiGRH_of_erh_cyclotomic` | the two rows above |
| `CriticalLine` | OpenAI's GRH; Alpöge/Sernau's strip form | `Cyclotomic.oaiGRH_of_criticalLine`, `…primitiveDirichletLZerosOnLine_of_criticalLine` | textbook route, not OpenAI's Artin route |
| the same | OpenAI's full GRH | `oaiGRH_of_erh` | plus reflection through the functional equation (`gammaFactor_ne_zero`) |
| OpenAI's GRH | Alpöge/Sernau's primitive strip form | `primitiveDirichletLZerosOnLine_of_oaiGRH` | trivial zeros are ≤ 0 |

**Is GRH "trivial" from ERH?** On paper, yes: `ζ_{ℚ(ζ_q)}(s) = ∏_{χ mod q} L(s, χ*)` makes it one line. In Lean on this
pin it was not, because Mathlib lacks that factorisation. `451` carried it as the hypothesis `CyclotomicFactorization`.
**`452` proved it** (`Riemann/TreesCyclotomic.lean`, about 500 lines, standard three axioms), so GRH follows from ERH, and from
OpenAI's `CriticalLine`, with no hypothesis left. OpenAI's own tree never proves the factorisation. It gets GRH from Artin by
Brauer induction (a 36k-line cone), so this is a second, much shorter route to the same statement.

**RH, by contrast, is trivial from ERH in Lean as well.** It is about 60 lines, all on Mathlib, and done.

### 1.5 Todo, easiest first (`452`, from §1.4 and the Grand RH paragraph)

| # | item | what it takes | status |
|---|---|---|---|
| T1 | GRH for **every** Dirichlet χ, not only primitive: Alpöge's `DirichletLNonvanishingRightOfHalf` and `DirichletLZerosOnLine` (`LEADS 450`(a)) | `L(χ) = L(χ*) · ∏_{p ∣ q} (1 − χ*(p) p^{−s})`, whose factors vanish only on `Re s = 0` | **done**: `Trees.dirichletLNonvanishingRightOfHalf_of_primitive`, `…dirichletLZerosOnLine_iff_primitive`; from OpenAI: `Cyclotomic.dirichletLNonvanishingRightOfHalf_of_criticalLine` (= Sernau's `New.grh` statement) |
| T2 | no Siegel zeros: `L(σ, χ) ≠ 0` for real `σ > ½` | a corollary of T1 | **done**: `Trees.no_siegel_zero`; OpenAI's own form `OaiSiegelZeros` with `c = ½` (`oaiSiegelZeros_of_primitive`), and their 7/8 challenges (`oaiQuasiRH_of_primitive`, `oaiDirichletSevenEighths_of_primitive`) |
| T3 | Hecke (finite order) and Artin statements restated verbatim (`LEADS 451`(b), Grand RH's covered corner) | copying OpenAI's definitions onto this pin | **done**: `Riemann/TreesHeckeArtin.lean`, `HeckeStatement`/`ArtinStatement`, elaborates unchanged |
| T4 | ERH as nonvanishing: `ζ_K(s) ≠ 0` for `Re s > ½` | `Re s > 1` from the Euler product (absolute convergence); `Re s = 1` is not in `CriticalLine` | **done off `Re s = 1`**: `Cyclotomic.dedekindZeta_ne_zero_of_one_lt_re`, `…continuation_ne_zero(_of_criticalLine)`. **Done on the line for cyclotomic fields**, with no hypothesis: `cyclotomic_continuation_ne_zero_of_one_le_re`. *(2026-12-17, `453`: **done for every `K`**: Landau, unconditional, `Landau.continuation_ne_zero_of_one_le_re`; T4 in full under ERH as `Landau.dedekindZeta_continuation_ne_zero_of_erh` and `…_of_criticalLine`.)* |
| T5 | Lindelöf from RH | Borel–Carathéodory and Hadamard three-circles on `log ζ`; a real formalisation | open, hard |
| T6 | `ψ(x) = x + O(√x log² x)` and prime gaps `O(√p log p)` from RH | an explicit formula; absent from Mathlib | open, hard |
| T7 | Robin, Nyman–Beurling, Li, Weil: hold, as equivalents of RH | one paper each, the RH ⇒ criterion direction | open, hard |
| T8 | ≥ 2/3 (Montgomery) and ≥ 19/27 (BHB13) simple zeros | pair correlation, mollifiers; `LEADS 449`(b). The one with a ledger payoff | open, very hard |
| — | Grand RH beyond the finite-image corner: weight ≥ 2, Grössencharaktere, `GL(n ≥ 3)` | open mathematics; no tree claims it | out of reach |

#### Proven on paper, not formalised: what could fall during formalisation

These hold given RH/GRH/ERH, by published proofs. Formalising one is the test of that proof, and "could fall" says where
a formalisation might find a gap, an extra hypothesis, or a constant that does not hold. All are [RECALL, UNVERIFIED] until
`R11`.

| result | needs | source | could fall? |
|---|---|---|---|
| `ζ_K(s) ≠ 0` on `Re s = 1`, general `K` | nothing (unconditional) | Landau 1903 | unlikely: classical, the `3-4-1` argument for `ζ_K`. *(2026-12-17, `453`: **fell**, in Lean as `Landau.continuation_ne_zero_of_re_eq_one`, 229 lines, no surprise.)* |
| Lindelöf `ζ(½+it) ≪ t^ε` | RH | Littlewood 1912 | unlikely; the work is the complex-analysis tooling |
| `ψ(x) = x + O(√x log² x)` | RH | von Koch 1901 | unlikely for the `O`. The explicit constant (Schoenfeld 1976) is the fragile part: later work revised such constants ([RECALL]) |
| prime gaps `p_{n+1} − p_n ≪ √p_n log p_n` | RH | Cramér 1920 | unlikely; needs the explicit formula |
| Robin `σ(n) < e^γ n log log n`, `n > 5040` | RH | Robin 1984 | low. The `n ≤ 5040` side is a finite check |
| Lagarias `σ(n) ≤ H_n + e^{H_n} log H_n` | RH | Lagarias 2002 | low, via Robin |
| Nyman–Beurling, Riesz, Weil, Li `λ_n ≥ 0`, Speiser | RH (each an equivalence) | 1916–1997 | low; each an analytic argument of a few pages |
| de Bruijn–Newman `Λ = 0` | RH (`Λ ≤ 0`) + Rodgers–Tao (`Λ ≥ 0`) | Rodgers–Tao 2020 | medium: a long paper, never formalised |
| ≥ 2/3 simple zeros | RH | Montgomery 1973 | low for 2/3; the pair-correlation asymptotic is heavy |
| ≥ 19/27 simple zeros | RH | Bui–Heath-Brown 2013 | **medium**: mollifier computations with many explicit terms, where an error would sit. It is also the one with a ledger payoff (`LEADS 449`(b)) |
| least quadratic non-residue `≤ 2 log² q`; deterministic Miller–Rabin | GRH (Dirichlet) | Ankeny 1952, Bach 1990, Miller 1976 | low for `O(log² q)`; Bach's constant 2 is the delicate part |
| effective Chebotarev, `p ≪ (log d_L)²` | ERH | Lagarias–Odlyzko 1977, LMO 1979 | low for the `O`; explicit constants are fragile |
| Artin's primitive-root conjecture (density) | ERH for Kummer fields | Hooley 1967 | low; the density correction factor needs care. Only OpenAI's ERH covers these non-abelian fields |
| Euclidean ⇔ PID, unit rank ≥ 1 | ERH | Weinberger 1973 | medium: an older argument that later papers refined ([RECALL]) |

### 1.3 Consequences in the literature that these proofs would unlock

Each item becomes a theorem *modulo* the proofs above being accepted, and a Lean theorem only once formalised. Grades
are as marked. None of this is used anywhere in the repository yet.

| consequence | needs | source | grade | relevance here |
|---|---|---|---|---|
| ≥ 19/27 ≈ 70.37% of zeros of ζ simple | RH | Bui–Heath-Brown 2013, arXiv:1302.5018 | abstract read (`449`) | **direct**: an `NscStd` row above 67.25% (`LEADS 449`(b)) |
| ≥ 2/3 of zeros simple, via pair correlation | RH | Montgomery 1973 | [RECALL, UNVERIFIED] | the classical route BHB13 improves |
| `|ψ(x) − x| < √x log² x / (8π)` for `x ≥ 73.2` | RH | Schoenfeld 1976 | [RECALL, UNVERIFIED] | explicit prime-counting error |
| effective Chebotarev; least prime in a Frobenius class `≪ (log d_L)²` | ERH for the Galois closure | Lagarias–Odlyzko 1977; Lagarias–Montgomery–Odlyzko 1979 | [RECALL, UNVERIFIED] | needs ERH, not GRH: OpenAI's scope |
| least quadratic non-residue `≤ 2 log² q`; deterministic Miller test | GRH for Dirichlet `L` | Ankeny 1952; Bach 1990; Miller 1976 | [RECALL, UNVERIFIED] | — |
| Artin's primitive-root conjecture | ERH for the Kummer fields `ℚ(ζ_n, a^{1/n})` | Hooley 1967 | [RECALL, UNVERIFIED] | needs ERH beyond the abelian case: only OpenAI's scope covers it |
| rings of integers with infinite unit group: Euclidean ⇔ PID | ERH | Weinberger 1973 | [RECALL, UNVERIFIED] | — |

### 1.4 Wikipedia's "Related problems", item by item

Source: en.wikipedia.org/wiki/Riemann_hypothesis, oldid 1391900950, **[secondhand: Wikipedia]**. The page's §5 "Related
problems" and its neighbours reached us as a model summary, not verbatim text, so every row's statement needs `R11` before use.
"Status" means status given the three released proofs. The page itself carries 2026 claims about Alpöge and OpenAI;
none of them is relied on here.

| problem (page §) | status | trivial from what we have? |
|---|---|---|
| **Quasi-RH** (5.1): some strip `β < Re s < 1` has no zeros | follows from RH with `β = 1/2` | **yes, done**: `Trees.quasiRiemannHypothesis_of_riemannHypothesis` [proved here], three axioms |
| **GRH, Dirichlet L** (5.2) | proved: Alpöge, Sernau, OpenAI | yes: `Trees` bridges (§1.2) |
| no Siegel zeros (5.2, as a GRH consequence) | follows from GRH: a real zero near 1 is off the line | **yes, done**: `Trees.no_siegel_zero`, and OpenAI's statement `OaiSiegelZeros` |
| **ERH**, Dedekind ζ (5.2) | proved: OpenAI | yes: `Trees.extendedRiemannHypothesis_of_criticalLine` |
| ERH ⇒ GRH for abelian extensions of ℚ (5.2) | classical, via the factorisation | **yes, done** (`452`): `Cyclotomic.oaiGRH_of_erh_cyclotomic`, for the cyclotomic fields that carry every Dirichlet L |
| RH for Hecke characters (5.2) | **finite order only** (OpenAI's `exists_heckeLFunction`); Grössencharaktere of infinite order not covered | no |
| Grand RH, automorphic L (5.2) | open. Artin L zeros in the strip are covered (OpenAI) without automorphy | no |
| RH for the Selberg class (5.2) | open | no |
| Weil conjectures, function fields and varieties over `𝔽_q` (5.3) | proved classically (Hasse, Weil, Deligne), independent of these proofs | not applicable; Lean status not checked |
| arithmetic schemes (5.4) | open in characteristic 0. The case `Spec 𝓞_K` (dimension 1) is ERH | the dimension-1 case only |
| Selberg zeta of surfaces (5.5) | proved (Selberg 1956), independent | not applicable |
| Ihara zeta, graphs (5.6) | equivalent to the Ramanujan property, independent of RH | not applicable |
| Montgomery pair correlation (5.7) | open; **its RH-conditional corollaries become unconditional**: ≥ 2/3 simple zeros (Montgomery), ≥ 19/27 (BHB13, §1.3) | no: needs the paper proofs formalised, `LEADS 449`(b) |
| all zeros simple (5.7) | open; RH says nothing about multiplicity | no |
| Goss zeta; Iwasawa main conjecture (5.8) | Goss case proved (Sheats 1998); Iwasawa proved (Mazur–Wiles, Wiles), independent | not applicable |
| Lindelöf, `ζ(½+it) = O(t^ε)` (3.3) | follows from RH (classical, Littlewood) | no: a real argument through Jensen and Borel–Carathéodory, not a one-liner |
| prime gaps `O(√p log p)` (3.4) | follows from RH (Cramér 1920, [RECALL]); Cramér's conjecture is stronger and open | no |
| the analytic criteria (3.5): Riesz, Nyman–Beurling, Weil, Li, Speiser, de Bruijn–Newman `Λ ≤ 0` | all equivalent to RH, so **all now hold**. With Rodgers–Tao `Λ ≥ 0`: `Λ = 0` | true via the equivalences in the papers; none is formalised here |
| Robin `σ(n) < e^γ n log log n` (n > 5040), Lagarias (3.6) | equivalent to RH, so they hold | same as the row above |
| excluded middle (3.7): Littlewood, Gauss class number, totient | already unconditional | not applicable |
| zero-free regions (6.3) | RH gives the best possible: `σ > ½` | yes: `Trees.quasiRiemannHypothesis_of_riemannHypothesis` |

**The Grand RH, in more detail** [inferred, from the trees' statements]. It asks for the zeros of every automorphic
L-function (`GL(n)` over a number field, cuspidal) to lie on the line. The three proofs reach only part of that family:
* **`GL(1)`.** Covered for finite-order Hecke characters (OpenAI), which includes all Dirichlet characters. Hecke characters of
  infinite order (Grössencharaktere, such as those of CM elliptic curves) are not covered.
* **Artin L-functions** (OpenAI, zeros in the strip). Where an Artin representation is known to be automorphic, this gives
  GRH for that automorphic form. That includes the weight-one forms attached to odd 2-dimensional representations
  (Langlands–Tunnell, Khare–Wintenberger, [RECALL, UNVERIFIED]). The statement needs no automorphy.
* **Not covered:** holomorphic forms of weight ≥ 2, including Ramanujan's `Δ` and the L-functions of elliptic curves (the GRH
  case behind BSD-type applications). Also Maass forms not of Galois type, and `GL(n)` for `n ≥ 3` beyond Artin type. None of
  the three methods, as released, claims these.

So Grand RH stays open. What the trees settle is its "finite image" corner: the L-functions whose coefficients are sums of
roots of unity.

**Tally.** Of the 21 rows:
- 6 are proved by the three trees or follow from them, **all 6 now in Lean here** (abelian GRH and Siegel zeros added in `452`).
- 4 hold, true via equivalences in the papers but not formalised here (the two criteria rows, Lindelöf, prime gaps).
- 1 is open but its conditional corollaries are now unconditional (pair correlation).
- 5 are open (Hecke of infinite order, Grand RH, Selberg class, schemes in characteristic 0, simplicity).
- 5 are settled classically or are independent of RH (including excluded middle, already unconditional).

**What none of them gives:** the multiplicity of zeros. RH places the zeros and says nothing about their order. So
`NscStd` moves only through results like BHB13 that use RH as an *input*, never through the RH proofs themselves
(`COMPARISON.md` §10.5).

### 1.6 Beal's conjecture (`454`, `Riemann/Beal.lean`, standard three axioms each)

Beal: `A^x + B^y = C^z` with `x, y, z > 2` forces a common prime factor. It is not implied by RH or GRH, and no
tree in `trees.json` states it; OpenAI's release mentions neither Beal nor Fermat–Catalan [read: a grep of `oai-full`, 2026-12-17]. *(2026-12-17, later the same session: that grep was of `0a7d702b`. OpenAI's `d8a83e95` (update of 2026-12-14) **claims Beal in full in Lean**: comparator `ComparatorChallenges/Beal.lean`, proof `OAI.NumberTheory.Beal.conjecture`, 655 files at Lean `v4.34.1`, a route that does not use abc. Not built here. [secondhand] An outside build by one person is reported at vibemathlab.com, 2026-12-15, with no referee report yet.)*

| Result | Status here | Declaration |
|---|---|---|
| Coprime form: Beal at `(x, y, z)` ⇔ no solution with `gcd(A, B) = 1` | proved | `bealFor_iff_coprime` |
| At `(n, n, n)` Beal is Fermat for `n` | proved | `bealFor_iff_fermat` |
| Beal ⇒ Fermat's Last Theorem | proved | `fermatLastTheorem_of_beal` |
| `(n, n, n)` with `3 ∣ n` or `4 ∣ n` | proved outright (Mathlib's FLT 3, 4) | `bealFor_of_dvd` |
| Polynomial Beal (exponents `≥ 3`, nonzero in `k`) | proved (Mathlib's `Polynomial.flt_catalan`) | `polynomial_beal` |
| abc ⇒ every coprime solution has `C^z ≤ N` | proved from OpenAI's `abc` statement as a `Prop` | `beal_bounded_of_abc` |
| Effective abc ⇒ `C^z ≤ cutoff(1/22)^24` | proved from OpenAI's explicit bound as a `Prop` | `beal_bounded_of_explicit_abc` |
| OpenAI's abc itself | claimed in Lean at their pin (`OAI/NumberTheory/ABC`, 332 files, no `sorry` by grep); **not built here** | `OaiABC`, `Effective.OaiExplicitABC` |
| OpenAI's Beal statement ⇔ ours | proved | `bealConjecture_iff` |
| Fermat from OpenAI's Beal statement | proved, by composition | `fermatLastTheorem_of_beal ∘ bealConjecture_iff.1` |
| Beal itself | **claimed by OpenAI in Lean** (`d8a83e95`). *(2026-12-17, `455`: **built here at their pin**, 5,242 jobs, standard three axioms, comparator statement identical; `tools/trees.sh beal`.)* Unrefereed | `BealConjecture`, `oaiBealConjecture` |
| OpenAI's route, top layer, on this pin | proved: Beal from six signature families | `Route.bealConjecture_of_families` |

So if OpenAI's abc holds, Beal reduces to a finite search, but the bound is a tower of exponentials and nobody can run
that search. From the literature [RECALL, UNVERIFIED]: Darmon–Granville (finitely many primitive solutions per signature);
Darmon–Merel and others for families of signatures; the ten known Fermat–Catalan solutions all have an exponent 2, so none of
them is a Beal counterexample.

### 1.7 Collatz (`456`, `Riemann/Collatz.lean`, standard three axioms or fewer)

| Result | Status here | Declaration |
|---|---|---|
| Collatz ⇐ every `n ≥ 2` has a Terras-map iterate below `n` | proved | `collatzConjecture_of_drops` |
| Terras's lemma: `T^i(2^i m + r) = 3^j m + T^i r` | proved | `iterate_T_two_pow_mul_add` |
| A passing residue class mod `2^k` drops within `k` steps | proved | `drops_of_good`, `density_drops` |
| ≥ 63422/65536 > 96.7% of `n` drop within 16 steps | proved, kernel count (~70 s) | `density_drops_sixteen` |
| Terras–Everett: density of finite stopping time is 1 | *(2026-12-17, `457`: **proved**)*, via uniform parity vectors and a `√3/√2` tail bound | `tendsto_density_drops` |
| Rate: non-dropping `n < X` number `≤ 3 · 9^δ · X^{1-δ}`, `δ ≈ 0.0158` | proved (`458`) | `card_not_drops_le_rpow` |
| Sharper rate, `δ' ≈ 0.048`, via Terras's affine bound | proved (`459`) | `card_not_drops_le_rpow'` |
| Almost all orbits go below `3 n^θ`, `θ = log₂(15/8) ≈ 0.907` (literature: `θ > 0.79`, Korec) | proved (`459`) | `tendsto_density_goesBelow` |
| Korec's exponent: below `3 n^θ` for every `θ > log 3/log 4 ≈ 0.7925` | proved (`460`) | `tendsto_density_goesBelowAt_of_lt` |
| Tao's Lemma 2.1: Syracuse valuations are i.i.d. geometric; `Syr^n N mod 3^n` depends only on them | proved (`460`) | `CollatzTao.card_matches`, `syr_iterate_zmod` |
| `Syr n mod 3` is fixed by the parity of `ν₂(3n+1)`; `Syrac(ℤ/3) = (0, 1/3, 2/3)` | proved (`461`) | `CollatzTao.syr_mod_three` |
| Syrac weights sum to 1; `‖syracChar‖ ≤ 1` | proved (`461`) | `hasSum_weight`, `norm_syracChar_le` |
| Tao's pairing identity and the `b = 3` cancellation `|G| = 2|cos|` | proved (`462`) | `chiT_pair`, `norm_pairSum_one`, `syracChar_eq_chiT` |
| Tao Lemma 7.4: black points form triangles with white `R`-neighbourhoods (for an abstract phase field) | proved (`464`) | `black_triangle`, `claim_star` |
| One block for Tao's parameters: `|P − κZ| ≤ (600 + 4800K)(λ + 2)/((α − 1) log x)` | proved (`588`) | `tao_block`, `block_arith` |
| Error terms for Tao's parameters: `B`, `ε`, `P(Dev_{n₀})` | proved (`587`) | `tao_hB`, `tao_hε`, `tao_Pd`, `dev_tail_mono` |
| Tao's parameters (`λ = log^{3/5} x`, `Λ = 2Γ²`, (5.1), (5.2)) meet the block size hypotheses in the regime `TaoBig` | proved (`586`) | `lamP`, `LamP`, `n0P`, `m0P`, `TaoBig`, `taoBig_facts`, `sz_*` |
| One block: `|P(Pass ∈ E) − κZ| ≤ err` with `Z` block-independent; `0 ≤ Z ≤ B` | proved (`584`) | `pass_block_approx`, `Zval_le`, `Zval_nonneg` |
| `|W − log(b/a)/2| ≤ 1/a`; step counts `log(b/a)/log(4/3) ± (2 log G/log(4/3) + 1)`; sandwich ⇒ `|P − κZ| ≤ …` | proved (`583`) | `oddSet_mass_near`, `card_inner_ge`, `card_outer_le`, `approx_of_sandwich` |
| Block bound with explicit index sets `{n : (4/3)^n x within ΓΛ of [a,b]}`; counting naturals in real intervals | proved (`582`) | `pass_block`, `card_le_of_mem_Icc_real`, `card_ge_of_Icc_real`, `le_pow43_iff` |
| Where window events sit (`N ≍ (4/3)^n x` up to `ΓΛ`); preimage window for `ΓΛa ≤ (4/3)^n x ≤ b/(ΓΛ)` | proved (`581`) | `window_location`, `preimage_window`, `pow_bounds_of_not_dev` |
| `P(Pass ∈ E)` between `#I(W^{−1}(Z−ε) − P(Dev))` and `#R(1+δ)W^{−1}(Z+ε) + P(Dev)` | proved (`580`) | `pass_assembly`, `plog_dev_shift` |
| Tao's `Z` (5.21); `|Σ_{v∉Dev} weight·c(syracValue) − Z| ≤ B(P(Dev_k) + Osc_{m₀,k})` | proved (`579`) | `notDev_sum_sub_Z`, `sum_cfun_glaw_sub_Z`, `sum_cfun_avgm`, `Zval`, `notDev_sum_close` |
| Tao's (5.25) harmonic sum over an arithmetic progression; `c(X) ≤ 3^kΛ/((4/3)^{m₀}x) + 2 log Λ` (in place of Lemma 5.3) | proved (`578`) | `harmonic_ap_le`, `cfun_le`, `div_le_log_div_sub` |
| Lower half of (5.20); `E g(syracValue k v) = Σ_X g(X) glaw_k(X)` | proved (`577`) | `plog_window_ge`, `tsum_weight_syrac`, `glaw_true` |
| `1/M` approximation of `3^k/(2^sM − F)`; upper half of (5.20) via Tao's `c` (`cfun`) | proved (`576`) | `inv_affine_bounds`, `plog_window_le`, `cfun`, `weight_eq_vlist`, `sum_filter_product` |
| Tao's (5.18): preimage exists ⟺ `M ≡ syracValue k v (mod 3^k)` ∧ `F ≤ 2^{|v|}M`; point mass `≤`/`=` `[M ≡ syracValue] 3^k/(2^{|v|}M − F)/W` | proved (`575`) | `preimage_iff`, `plog_point_le`, `plog_point_eq` |
| Point mass `P(vvec k = v ∧ Syr^k = M) = 3^k/(2^{|v|}M − F(v))/W` (preimage in block); split of `P(Syr^k ∈ E' ∧ ¬Dev_k)` over `(v, M)` | proved (`574`) | `plog_point`, `plog_split_aM`, `mem_box_of_not_dev` |
| `Plog(Pass ∈ E)` between `Σ_{m₀≤n≤n₀} Plog(Syr^{n−m₀} ∈ E' ∧ ¬Dev)` and that sum plus `Plog(Dev)`; disjoint unions split `Plog` | proved (`573`) | `plog_pass_window`, `pass_iff_window`, `Plog_eq_sum`, `Plog_congr`, `dev_prefix` |
| Prop 5.2 event identity: first passage at `n` into `E` ⟺ `Syr^{n−m₀} N ∈ E'` under tracking; Tao's (5.14) tracking within `2^{λ+1}` | proved (`572`) | `window_iff`, `track_of_not_dev`, `FirstAt`, `InE'`, `pass_of_firstAt` |
| `vvec n N = a ∧ Syr^n N = M` ⟺ `3^n N + F(a) = 2^{|a|} M` (odd `N`, `M`); uniqueness of `N` | proved (`571`) | `vvec_syr_iff`, `matches_of_affine`, `vvec_syr_unique` |
| Orbit tracking `(3^j/2^s)N ≤ Syr^j N ≤ (3^j/2^s)N + 3^j`; Tao's (5.12) on a block | proved (`570`) | `syr_track`, `vsum_eq_Ssum`, `plog_dev_le`, `DevEv` |
| Uniform deviations `P(∃ j<n, |S_j − 2(j+1)| ≥ λ) ≤ 2n e^{−λ²/(32n)}`; event transfer model → `N_y` for finite-complement events | proved (`569`) | `Pr_dev_uniform`, `plog_event_le`, `Pr_add_compl` |
| Tao's Lemma 2.2: `P(|S_j − 2(j+1)| ≥ λ) ≤ 2exp(−λ²/(32(j+1)))` (sub-linear Chernoff, both tails) | proved (`568`) | `Pr_Ssum_dev`, `Pr_Ssum_upper`, `Pr_Ssum_lower` |
| **Tao's (1.19)**: `P(T_x(N_y) = ∞) ≤ C x^{−1/1000}` for `y = x^α, x^{α²}`, `α³ ≤ 201/200` | proved (`567`) | `eq119`, `eq119_block` |
| (1.19) steps: large valuation sum ⇒ `Reach x`; `Plog(valuation sum < κ) ≤ ρ^n + 2·2^{3n}/(aW) + 2(8/9)^n` | proved (`566`) | `reach_of_vsum`, `plog_small_le` |
| `N_y mod 2^k` near uniform: Prop 1.9's `δ ≤ 2^k/(a·W)` | proved (`565`) | `delta_le`, `card_odd_range_two_mul` |
| Residue class of a log block: `|Σ_{N≡c (M), N∈[a,b]} 1/N − log(b/a)/M| ≤ 1/a`; progression telescoping | proved (`564`) | `class_sum_bounds`, `prog_sum_bounds` |
| Lower Chernoff tail: `P(Σ(b_i+1) < k) ≤ ρ^n`, `ρ < 1`, when `10k ≤ 17n` | proved (`563`) | `Pr_vsum_lt`, `Pr_vsum_lt_rho`, `rho17_lt_one` |
| Valuation vector `vvec n N`, `F l ≤ 3^{|l|}2^{Σl}`, `2^{|a|}Syr^n N ≤ 3^n(N+2^{|a|})`, valuation events as `Σ PN` | proved (`562`) | `vvec`, `matches_vvec`, `F_le`, `syr_iterate_le`, `sum_PN_eq` |
| **Tao's Theorem 1.3 from Prop 1.11**: `Prop111 α → TaoAlmostBounded` (even `N` via odd parts; harmonic `log(X+1) ≤ H(X) ≤ 1 + log X`) | proved (`561`) | `tao_of_prop111`, `bad_le_two_odd`, `CLow`, `log_succ_le_sum_Icc` |
| Tao Thm 3.1 second part (odd `m`): `Σ_{odd m≤X, Syr_min(m)>N₀} 1/m ≪ log^{−c} N₀·(1+log X)`, from Prop 1.11; harmonic interval bound | proved (`560`) | `thm31_odd`, `sum_Icc_inv_le`, `oddSet_mass_le`, `sum_le_sum_cover` |
| Tao Thm 3.1 first part: `P(Syr_min(N_x) > N₀) ≪ log^{−c} N₀` per block `[x, x^α]`, from Prop 1.11 | proved (`559`) | `thm31_block` |
| Tao §3 chain: `B(z^{α^k}) ≥ B(z) − C log^{−c} z` under Prop 1.11 | proved (`558`) | `B_chain`, `chain_err_le`, `tele_seq` |
| Tao §3 setup: first passage `Pass_x`, logarithmic law `Plog`, Prop 1.11 as hypothesis, one-step inequality | proved (`557`) | `Pass`, `Plog`, `Prop111`, `pass_low_mono`, `B_step` |
| **Tao's Proposition 1.9** (finite TV form): valuation vector of `N` vs `Geom(2)^n` | proved (`556`) | `prop19`, `Pr_vsum_ge`, `sum_PN_le_one` |
| Tao §4, ℓ¹ form: valuation-vector error ≤ TV error of `N mod 2^k` (Lemma 2.1 at modulus `2^k`) | proved (`555`) | `sum_abs_matches_le`, `card_matches_pow`, `matches_unique` |
| **Tao's Proposition 1.14** (fine-scale mixing): `Osc_{m,n}(Syrac(ℤ/3^n)) ≪_A m^{−A}` for `1 ≤ m ≤ n` | proved (`554`) | `prop114`, `osc_telescope` |
| Chain inequality `Osc_{m,n} ≤ Osc_{n',n} + Osc_{m,n'}∘push` and consistency (1.23) of the laws | proved (`553`) | `osc_chain`, `push_glaw`, `push_push` |
| **Tao's Prop 1.14 near the top**: `Osc_{m,n}(Syrac(ℤ/3^n)) ≪_A n^{−A}` for `0.99n ≤ m ≤ n` | proved (`552`) | `prop114_high` |
| Prop 1.14 assembled with explicit parameters: `Osc ≤ PLC√M/(m−P+1)^A + 2P(bad)` and `P(bad) ≤ P/D + 3P/K + Chernoff` | proved (`551`) | `osc_law_le`, `Pr_bad_le` |
| Crossing events `G_{p,l}`: disjoint, `F_l < 3^N`, `3^N 2^{−l} ≤ M`, complement in the bad events | proved (`550`) | `Gev`, `Gev_disjoint`, `Gev_Fsum_lt`, `Gev_mass_le`, `not_Gev_imp` |
| One piece of Tao's §6 decomposition: `Osc ≤ C(q−(n−m)+1)^{−A}(3^n 2^{−l})^{1/2}` | proved (`549`) | `piece_osc_le` |
| Oscillation algebra: subadditive, `Osc g ≤ 2Σ|g|`, decomposition over disjoint events | proved (`548`) | `osc_add_le`, `osc_le_two_sum`, `glaw_exists`, `osc_decomp` |
| Tails of `Geom(2)` partial sums: `E u^{S_j}`, Chernoff lower tail, `P(M·2^{S_j} < 3^{j+1}) ≤ 1/M`, single-gap tail | proved (`547`) | `hasSum_pow_Ssum`, `Pr_Ssum_le`, `Pr_E1_fail`, `Pr_gap_large` |
| `Geom(2)` tuples: product moment `E Π t_i^{a_i+1} = Π t_i/(2−t_i)`, Markov, union bound, marginals | proved (`546`) | `hasSum_weight_mul_prod`, `Pr_le_moment`, `Pr_exists_le`, `Pr_castAdd` |
| `χ_{r+j}(3^j y) = χ_r(y mod 3^r)` and the high-frequency bound on `χ_q` | proved (`545`) | `chiT_three_pow_mul`, `chi_high_le`, `xsN_mod` |
| Collision bound and Tao's (6.11) high-frequency mass `≤ B²·3^n·2^{−l}` | proved (`544`) | `high_mass_le`, `glawP_le`, `sum_norm_fhat_glawP_le` |
| Tao's Lemma 6.2 (offsets injective) and Corollary 6.3 (abstract: `F_l < 3^N`) | proved (`543`) | `Fsum_inj`, `xsN_inj`, `two_pow_mul_xsN`, `xsN_eq_sum` |
| Restricted law `P(X_n = Y ∧ Ev)` and Tao's §6 factorization through `χ_q` | proved (`542`) | `fhat_glaw_split`, `fhat_glaw`, `eChar_pow_mul`, `weight_append` |
| Tao's offset `X_n` (forward indexing), splitting formula, `χ_n = E e(ζX_n)` | proved (`541`) | `xsN_add`, `xsN_eq_tval`, `chiT_eq_xsN`, `redm_xsN` |
| Tao's oscillation (1.27) bounded by high-frequency `L²` mass (6.10) | proved (`540`) | `osc_sq_le`, `fhat_avgm`, `ker_sum`, `kap_mul` |
| Plancherel and character orthogonality on `ℤ/3^n` (Tao §6) | proved (`539`) | `plancherel`, `sum_eChar_mul`, `fhat` |
| Tao's (7.37) on the full strip (row `1` included) | proved (`537`) | `prop78_tao_all`, `Qt_row_one` |
| **Tao's Prop 7.8, (7.41)**, for Tao's phase | proved (`536`) | `prop78_tao`, `Qt_bounds` |
| **Step of Prop 7.8** (Cases 1–3 combined) | proved (`535`) | `Qt_step_tao`, `blackTris_window_white` |
| Case 3 with `φ = taoθ` (Case 2's convention) | proved (`534`) | `Qt_case3_tao`, `case3_first_tao`, `wcount_eq_cntW_self` |
| **Case 3 of Prop 7.8**: `Qt ≤ m^{−A}M` at deep triangle points | proved (`533`) | `Qt_case3`, `exists_exp_tail_le` |
| Case 3 first factor `QG(m − ⌊m/10⌋) ≤ β` | proved (`532`) | `case3_first`, `exists_div_log_sq_ge` |
| P4 for Tao's phase (strip cut `stripθ`) | proved (`531`) | `P4_tao`, `stripθ`, `stripθ_black`, `cntW_stripθ` |
| P4 asymptotic: `P(cntW ≤ K₀) ≤ late(K − n₀) + ζ` for `s ≥ s₀` | proved (`530`) | `P4_small`, `blockτ`, `blockC`, `blockτ_le`, `exists_G_small` |
| Lemma 7.10 per block: `s' ≥ L(w+1)` makes the window event `≤ η` | proved (`529`) | `win_block_small`, `nine_pow_div_le`, `two_exp_le`, `Chold_nonneg` |
| P4 explicit: `P(cntW ≤ K₀) ≤ late + gaps + 2^{K₀}(3/4)^R + Σ_q Win_q` | proved (`528`) | `P_cntW_few`, `P_no_FP` |
| After FP: gap, few-white chain, or `Win` block event; strong Markov at FP | proved (`527`) | `fp_few_white_cases`, `P_FP_inter_shift`, `Win` |
| `P(¬Gaps G W) ≤ W(3/4)^G` | proved (`526`) | `P_not_Gaps`, `measurableSet_Gaps` |
| Deterministic (7.68): the trial chain finishes under block budgets | proved (`525`) | `chainS_finishes`, `Gaps_shift`, `Gaps_mono`, `G2_shift`, `shiftω_shiftω` |
| Deterministic trial speed (black point by `(K₀+1)G`, exit by `L/2+1+G`) | proved (`524`) | `fpT_fast`, `firstBlackT_fast`, `Gaps`, `card_renewals_ge`, `cntW_ge_card`, `cntW_mono` |
| `P(wcount ≤ K₀) ≤ P(chain unfinished) + 2^{K₀}(3/4)^R` | proved (`523`) | `P_wcount_le_chain`, `chainS_le_cntW`, `wcount_eq_cntW`, `cntW_add`, `B_shift` |
| Lemma 7.9 tail `P(finished, ≤ K₀ white) ≤ 2^{K₀}(3/4)^R` | proved (`522`) | `P_chainS_few_white`, `hhalf_of_blackTris` |
| Lemma 7.9 moment bound `E[λ^{#white}; finished] ≤ (λ+(1−λ)/2)^R` | proved (`521`) | `lintegral_gL_chainS`, `tsum_trialD_weight_le`, `gL_chainS_succ`, `trialD_local` |
| One trial's moment `≤ λ + (1−λ)/2` | proved (`520`) | `lintegral_exit_moment`, `measurableSet_fpT_B` |
| Strong Markov for locally determined data | proved (`519`) | `lintegral_local_markov`, `lintegral_indicator_mul_Rb`, `eq_preimage_of_local`, `fpT_eq_some_iff`, `firstBlackT_eq_some_iff` |
| Lemma 7.9 trial chain `chainS` and its locality | defined (`518`) | `shiftω`, `FP_congr`, `firstBlackT`, `fpT`, `chainS`, `firstBlackT_congr`, `fpT_congr`, `chainS_congr` |
| Uniform (7.51): exits from a `BlackTris` member land black w.p. `≤ 1/2` | proved (`517`) | `exit_black_le_half` |
| Remainder from `hM`: `QG(K, j'', ·) ≤ M(2/K)^A + M(3/4)^{K/2} + (3/4)^K` | proved (`516`) | `FP_zero_sub`, `no_FP_zero_sub`, `QG_rest_le` |
| `QG` submultiplicative in time: `QG(K) ≤ QG(τ)·sup QG(K−τ, j+τ, ·)` | proved (`515`) | `QG_le_mul_sup`, `QG_le_few_white_mul` |
| `QG ≤ P(#white renewal steps ≤ K₀) + (1−2ε²)^{K₀+1}` | proved (`514`) | `wcount`, `wprod_le_pow_wcount`, `QG_le_few_white` |
| Tao's Lemma 7.10, asymptotic: `≤ 2e^{−2T²} + δ + tails + 6(2T+1)(2D+1)C'/(x+1)` for large `s` | proved (`513`) | `near_asymp_bound`, `params710`, `lemma710_large` |
| **Tao's Lemma 7.10** (window form, explicit parameters) | proved (`512`) | `lemma710_window` |
| Lemma 7.10 near term: `≤ ((J₁+2D−J₀)/(x+1)+1)(2D+1)·C'/√(J₀+2)` | proved (`511`) | `near_term_le` |
| Lemma 7.10 window split: visit to a large member ≤ early + late + overshoot + increment + near-corner terms | proved (`510`) | `window_core`, `window_split` |
| Few renewals is rare: `E(1/2)^{N₃(τ)} = (7/8)^τ`, `P(N₃(τ) < p) ≤ (7/8)^τ 2^p` | proved (`508`) | `N3`, `N3_succ`, `P_eq_three`, `lintegral_half_pow_N3`, `P_N3_lt` |
| Fresh walk after first passage: `P(FP ∩ {b_{j+1..j+n} ∈ E}) = P(FP)·P(b_{1..n} ∈ E)`; increment tail | proved (`507`) | `P_Rb_preimage`, `P_FP_inter_Rb`, `B_add`, `B_eq_Rb`, `P_FP_inc_ge` |
| First passage near a separated set: `≤ ((J₁+2D−J₀)/s'+1)(2D+1)·C'/√(J₀+2)` + early + late tails | proved (`505`) | `card_sep_le`, `card_near_sep`, `sum_FP_on_le`, `sum_FP_near_sep` |
| First passage concentrates at scale `√s`: both tails `e^{−u·dev + 2su²}` (Chernoff at `y = 1 ∓ u`) | proved (`504`) | `two_mul_le_log_sub_log`, `log_one_add_ge`, `neg_log_one_sub_le`, `chernoff_low`, `chernoff_high`, `fp_conc_late`, `fp_conc_early` |
| Late first passage, sharp: `P(j_FP ≥ J) ≤ P(B_{i₀} ≤ s) + i₀(3/4)^{J−i₀}` | proved (`503`) | `B_mono`, `tsum_FP_late_sharp` |
| (7.48) with its Gaussian: `Σ_l P(FP s j l) ≤ C' G(s+3−4j, j+1)/√(j+1)` | proved (`502`) | `gaussT`, `P_Aset_gauss`, `sum_succ_mul_pow_le'`, `tsum_FP_time_gauss` |
| Triangle families: landing near a corner time; corner times separated; Tao's black triangles are `SameCorner` | proved (`509`) | `SameCorner`, `BigNear`, `land_near_corner`, `corner_times_sep`, `BlackTris`, `sameCorner_blackTris` |
| Lemma 7.10 geometry: landing near `Δ'`'s corner; corner times `x`-separated | proved (`506`) | `two_zpow_le_nine_zpow`, `row_top_mem`, `tri_land_corner`, `tip_low`, `tip_height`, `tri_corner_sep` |
| Lemma 7.4 uniqueness: triangles that share a point have the same corner | proved (`501`) | `InTri_mono`, `seg_propagate`, `tri_subset`, `InTri_corner`, `tri_unique` |
| First passage local in time: `P(A(i,·)) ≤ √2/√(i+1)`, `Σ_l P(FP s j l) ≤ 185220√2 C/√(j+1)` | proved (`500`) | `P_Aset_le`, `hold_le_Chold`, `sum_succ_mul_pow_le`, `tsum_FP_time_le` |
| Tao (7.53): `QG ≤ Vit ss`, first passage iterated over a list of levels, penalties kept | proved (`498`) | `Vit`, `Vit_mono`, `QG_le_Vit` |
| Case 3 late tail: `Σ_{j ≥ ⌊4m/5⌋} P(FP s j ·) ≤ c m^{−A}` for `100s ≤ 317(m+1)`, `m ≥ m₀` | proved (`497`) | `chernoff_3989`, `chernoff_ratio_le`, `late_08_small` |
| Tao (7.52): `|θ(j,l)| ≥ 9^{j−1}/3^n`; triangle depth `100(ls−l) ≤ 317(⌈n/2⌉+1−j)` | proved (`496`) | `taoθ_ge_pow`, `depth_of_pow_le`, `tao_tri_depth` |
| Prop 7.8 Case 2 for large `m`, any phase (window white, `ls − (l−3) ≤ m/log² m`) and for `taoθ` | proved (`495`, range `499`) | `Qt_case2_large`, `tao_Qt_case2` |
| Large-`m` parameters: Case 1 thresholds, and Case 2's `10s ≤ m`, `hη`, `hK` uniformly in `s ≤ m/log² m` | proved (`494`, range `499`) | `tendsto_log_pow_div_pred`, `case1_params`, `case2_params` |
| Late passage `≤ c m^{−A}` for `m ≥ m₀`, `10s ≤ m` (explicit `121/40·0.83^m + (m+1)·0.87^m`) | proved (`493`) | `P_no_FP_by_explicit`, `P_no_FP_by_small` |
| No first passage by step `m`: mass `≤` late tail at `J = m+1` | proved (`492`) | `P_no_FP_by_le` |
| Prop 7.8 Case 2 as a conditional bound `Qt(N−m,l) ≤ m^{−A} M` (hypotheses explicit) | proved (`491`) | `half_le_of_hM`, `Qt_case2_point`, `Qt_case2` |
| Case 2's white window next to each black triangle (`9^{⌊3s/10⌋} ≤ 2^s`) | proved (`489`) | `nine_pow_le_two_pow`, `window_near_tri`, `tao_window_white` |
| Uniform window: `∃ R₀, ∀ R ≥ R₀, ∀ s`, mass outside `(j < ⌊3s/10⌋+R+1, overshoot ≤ R)` is `≤ 1/2` | proved (`488`) | `succ_mul_pow_div_le`, `window_half` |
| First-passage window: mass outside `j < J, l ≤ s+R` ≤ late bound + `441 C (20/21)^{R+1}` | proved (`487`) | `tsum_FP_overshoot_le`, `tsum_FP_outside_le` |
| Prop 7.8 Case 1 in (7.41) form: white `(N−m,l)` ⇒ `Qt ≤ (1−ε²/2) m^{−A} M` for explicit large `m` | proved (`486`, gain `490`) | `Qt_case1_white` |
| Prop 7.8 Case 1 step: `Qt(N−m,l) ≤ cw · (M m^{−A}/(1−4t) + (3/4)^m)` | proved (`485`) | `P_FP_zero`, `Qt`, `Qt_case1` |
| Tao (7.42) and the Case 1 average `E[max(m−R,1)^{−A}] ≤ m^{−A}/(1−4t)` | proved (`484`) | `inv_max_sub_le`, `geom_mgf_le`, `case1_average` |
| Upper-tail Chernoff; early first passage `P(j_FP ≤ J) ≤ (y²/(2−y)²)^J / y^{s+1}` | proved (`483`) | `P_B_ge_chernoff`, `tsum_FP_early_le` |
| First passage happens a.s.: `Σ P(FP s j l) = 1` | proved (`482`) | `P_no_three`, `tsum_FP_eq_one` |
| Strong Markov at first passage: `QG ≤ Σ P(FP)·QG(restarted) + P(no FP)` | proved (`480`) | `wpath_split`, `lintegral_wpath`, `QG_le_FP` |
| Late first passage `P(j_FP ≥ J) ≤ ρ^{i₀}/((1−ρ)y^s) + (s+1)(3/4)^{J−i₀}` | proved (`479`) | `tsum_FP_late_le`, `sum_range_pc_le` |
| First passage is unique; exponential moment `E e^{η j_FP} ≤ 1 + O(η(s+1)e^{ηs/2})` | proved (`478`) | `FP_disjoint`, `tsum_FP_le_one`, `tsum_FP_exp_le` |
| Chernoff lower tail of `B_m` from the Pascal generating function | proved (`477`) | `hasSum_pc_mul_pow`, `P_B_le_chernoff`, `P_B_le_three_mul` |
| Renewal density `Σ_i P(B_i = L) ≤ 1`; first-passage overshoot `≤ 21 C (20/21)^{l−s}` | proved (`476`) | `tsum_P_B_le`, `tsum_hold_le`, `tsum_FP_le` |
| Lemma 7.7 union bound: first passage above level `s` via the last renewal point | proved (`475`) | `P_A_inter_H`, `P_FP_le` |
| Block laws at any offset: runs (`Pascal'^{∗m}`) and `Hold` blocks (`hold`) | proved (`474`) | `lintegral_Rb`, `P_run`, `P_holdBlock` |
| `QG` equals Tao's expectation over the walk (finite horizon) | proved (`473`) | `integral_wprod`, `hasSum_pathW`, `P_R_eq` |
| Tao's walk on `(ℕ^ℕ, infinitePi Pascal)`: law of `B_m`; the renewal Green's function as a probability with Gaussian bound | proved (`472`) | `law_B`, `green`, `green_le` |
| Gaussian local bound `C(n,k)/2^n ≤ (2/√(k+1))(e^{−(n−2k)²/(8k)} + e^{−|n−2k|/8})` (Tao's Lemma 2.2 shape, `l`-coordinate) | proved (`471`) | `nbw_le_gauss`, `pc_succ_le_gauss` |
| `b_{[1,m]}` is negative binomial; uniform local bound `P(b_{[1,m+1]} = L) ≤ 1/(2√(2m+2))`; `C(n,k)/2^n ≤ 1/√(k+1)` | proved (`470`) | `pc_succ`, `pc_succ_le`, `choose_div_two_pow_le` |
| Tao's renewal identity (7.35), finite horizon; kernel equals `Hold` | proved (`469`) | `QG_renewal`, `hold_succ_eq` |
| Tao Lemma 7.6: `Hold` is a probability law, mean `(4,16)`, exponential tail (base `21/20`), non-degenerate | proved (`468`) | `hasSum_hold_prod`, `hasSum_hold_mean_fst`, `hasSum_hold_mean_snd`, `summable_hold_mul_exp`, `hold_pos` |
| `|χ_n| ≤ QG` on Tao's grid (7.35); the pair step moves `(j,l) → (j+1, l+b)` | proved (`467`) | `norm_chiT_le_QG`, `pairQ_eq_QG`, `taoθ_red2` |
| Tao's `Q` recursion (`M_n ≤ Q_n`) and the change of variables (reduction mod 9 keeps the phase of `9y`) | proved (`466`) | `pairMaj_le_pairQ`, `sfr_red_red`, `white_iff_taoθ` |
| Lemma 7.4 for Tao's own `θ` (`3 ∤ ξ`, `2(j−1) < n`) | proved (`465`) | `tao_black_triangle`, `taoθ_isPhase`, `taoθ_ge` |
| Tao (7.5) majorant and Lemma 7.2 (white `b = 3` point: `|f| ≤ 1 − 2ε²`) | proved (`463`) | `norm_chiT_le_pairMaj`, `norm_pairSum_one_le_of_white` |
| **Tao's Fourier decay for `Syrac(ℤ/3^n)`** (Prop 1.17) | **proved (`538`)** | `syracFourierDecay`, `chiT_decay`, `QG_anti` |
| Tao 2019: almost all orbits attain almost bounded values | literature | — | *(2026-12-17, `460`: stated as `TaoAlmostBounded`; first layer built in `CollatzTao.lean`)*
| The conjecture | open | `CollatzConjecture` |

## Part 2 — the software catalog

### 2.1 Across the trees (`CROSSREF.md`)

| tool | job |
|---|---|
| `trees.json` | manifest of every tree: source, pin, hash, toolchain, Mathlib, family |
| `tools/trees.sh` | `fetch`, `slice`, `build`, `index`, `xref`, `all`: rebuilds `~/riemann-trees` |
| `tools/oai_slice.py` | cuts any root module's cone out of OpenAI's library as a Mathlib-only package |
| `tools/explorer/` (Go) | source-level parse of a tree: browsable map, compartments, and `-index` (one JSON line per declaration) |
| `tools/xref.py` | joins the indexes: anchors, shared vocabulary, cross-family candidates, edition concordance |
| `tools/trust_audit.py` | reproducible grep audit of an external Lean development (forbidden tokens, metaprograms, shadowing) |
| `Riemann/Trees.lean` | the headline statements of all three trees on this pin, and the bridges of §1.2 |

### 2.2 The ledger

| tool | job |
|---|---|
| `tools/proportion.go` | the fitness function: both rows, binding constraint, axiom count; `-append` writes `PROPORTION.log` |
| `audit/PrintAxioms.lean`, `audit/Declarations.lean` | every headline theorem's axiom cone, and the existence of every cited declaration |
| `forensics/board.py` | every ζ-level `Proportion` result, extracted rather than recalled |
| `forensics/calibration.py` | certified bounds against observed values |

### 2.3 Guards (each can fail; check what it fails on before quoting its green light, `LOOP.md`)

| guard | holds the line on |
|---|---|
| `forensics/banner_check.py` | `LOOP.md`'s banner against the disk |
| `forensics/claims_gate.py`, `session_gate.py` | overclaiming in prose and in the newest `SESSION.md` entry |
| `forensics/overclaim_floor.py` | unwitnessed overclaims in Lean docstrings, ratcheted. It scans code too: the tactic `exact` trips it (`450`) |
| `forensics/duplication_floor.py` | conclusions proved twice, ratcheted |
| `forensics/warning_floor.py` | `lake build` warnings |
| `forensics/statement_index.py` | the greppable index of every theorem here and in zeta-23: "does anything already conclude this?" |
| `forensics/preflight.py` | the same question, asked before proving |
| `forensics/citation_check.py`, `register_citations.py` | every declaration name cited in prose or registers resolves |
| `forensics/provenance_lint.py` | an input that is secretly an output |
| `forensics/vendor_check.py` | the vendored zeta-23 against its recorded provenance |
| `forensics/process_index.py`, `surprises.py` | rules, surprises and issues indexed and tallied |
| `forensics/absence_queue.py` | "X does not exist" claims, queued for re-check |
| `forensics/scope_gate.py` | **failed its calibration; do not rebuild** (its own header) |

### 2.4 Analyses (one-off measurements, kept runnable)

`equiv_check.py`, `farkas.py`, `tightness.py` (which `ZeroData` inequalities coincide, follow from others, or are attained),
`dependency_profile.py`, `near_haunting.py`, `gap_scaling.py`, `selberg_S.py`, `function_field.py`, `window_opt.py`,
`three_moment_lp.py`, `w16_price.py`, `w19_price.py`, `lawN256_shape.py`, `lemma1_guard.py`, `prose_numerals.py`, `quarry.py`.
Each one's header says what it measured and in which session.
