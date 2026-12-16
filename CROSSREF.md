# CROSSREF — the three RH proofs side by side, and how to work across them

**Written `SESSION 450`, 2026-12-16.** Grades follow `COMPARISON.md`: **[read]** means checked here against the
files at the pins below, **[parsed]** means a source-level edge from `tools/explorer` (it can miss elaborator-supplied
names and invent binder matches), and **[proved here]** means a theorem in this repository whose `#print axioms` is the
standard three. Nothing here grades the proofs themselves. `COMPARISON.md` §1–§11 does that.

## 1. The workspace

One manifest, `trees.json`, lists every tree, with its source, pin, hash, toolchain, Mathlib commit and family.
One script rebuilds the whole workspace from it, outside this repository:

```
tools/trees.sh fetch    # clone / download, verify commits and SHA-256s (COMPARISON.md §7)
tools/trees.sh slice    # OpenAI's ERH cone -> a Mathlib-only package (tools/oai_slice.py)
tools/trees.sh build    # lake build that slice + #print axioms (~10 min, ~24 GB on this machine)
tools/trees.sh index    # per-declaration index of every tree (tools/explorer -index)
tools/trees.sh xref     # cross-reference -> ~/riemann-trees/xref.md, xref.json (tools/xref.py)
```

`~/riemann-trees/explorer-data/<tree>` also holds the explorer's browsable data for each tree. Alpöge's release states
no licence. So its index and statements stay on this machine, as the explorer's `-statements` default already decided at `446`.

| tree | family | pin | toolchain | Mathlib | decls [parsed] | built here |
|---|---|---|---|---|---:|---|
| `riemann` (this repo) | ours | `HEAD` | `v4.33.0-rc2` | `51e6992e` | 925 | yes |
| `zeta23` (vendored) | ours | `vendor/PROVENANCE.md` | `v4.33.0-rc2` | `51e6992e` | 5,304 | yes |
| `alpoge` | alpoge | tarball `9631b4f0…` | `v4.33.1` | `0df444a3` | 1,061,504 | no (17.4M lines) |
| `sernau` (readable) | alpoge | `72fead10` | `v4.35.0` | `56a00585` | 23,839 | no |
| `sernau-compact` | alpoge | `72fead10` | `v4.35.0` | `56a00585` | 10,946 | no |
| `oai` (ERH slice) | oai | `0a7d702b` | `v4.34.1` | `d13f23b7` | 18,327 | **yes** (`449`) |

There are four toolchains and four Mathlib commits. No two proof families share a pin, and none shares this repository's.
So no single Lean environment can import two of them. That fixes the method: the trees are cross-referenced in
text (§3) and meet in Lean only through statements restated on this pin (§4).

## 2. The stages, aligned by hand

All three proofs share one shape. An analytic **endgame** turns a one-sided statement about a weighted prime sum into
zeros on the line. A **waist** is a single inequality or comparison. Behind it sit the **inputs** that bound the two
sides. The table names the declaration at each stage. Names and locations are **[read]**. That two cells in one row play the
same role is this session's alignment, and it is **[inferred]**.

| stage | Alpöge (release) | Sernau readable | Sernau compact | OpenAI ERH |
|---|---|---|---|---|
| headline | `riemannHypothesis := rhOfAll` (`Main.lean`); `Formalism.VW.rh_of_every` (`…/GammaFactorNonvanishing/CritLine.lean:29`) | `New.grh : DirichletLNonvanishingRightOfHalf` (`New/Reduction/OneSidedBound.lean:239`) | `New.grh` (`New/Main.lean:174`) | `riemannHypothesis := CriticalLine.riemannHypothesis dedekindZeta_criticalLine` (`…/ExtendedRiemannHypothesis/Main.lean:24`) |
| scope | RH; GRH, Dirichlet | RH; GRH, Dirichlet (all and primitive χ) | same | **ERH, every number field**; RH; GRH (primitive χ); Hecke (finite order); Artin |
| endgame: prime sum → zeros | `zero_free_of_Chebyshev_growth` (`…/TotientGaloisClasses/Landau.lean:538`), via `landau_entire` (`:115`) | `New.LFunction_ne_zero_of_primeRemainder_le` (`New/Reduction/Zeros/Criterion.lean:37`), via `New.IsPolar.landau` (`Lib/Analytic/Landau.lean:217`) | `entireL_ne_zero_of_primeError_le` (`New/Endgame/OneSidedCriterion.lean:28`) | `Primes.PrimeTarget` / `primeTarget` (`…/Primes/Target.lean:27`, `Theorem.lean:123`) |
| direction of the endgame | upper bound, **for all large `y`** | upper bound, `∀ᶠ x in atTop` | upper bound, "eventually" | **excess**, `∃ᶠ s in Scale.large`: an off-line zero forces a prime excess in a Chebotarev class, frequently |
| waist | `Gm y ≤ y^θ` from the lifts | `New.star_inequality : D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5` (`New/Reduction/MainInequality.lean:87`) | the same inequality, by its guide's (⋆) | `critical_line_of_comparison` (`…/Comparison/CriticalLine.lean:22`): `gain ≤ B` against `gain ≥ R` for every `R` |
| the bounded quantity | Chebyshev-type `Gm` | `primeRemainder`, weight `Λ(n)(1 − (n/d))`; `Data.primeRemainder_le` | `primeError` | excess per output `e(T)` of an admissible tensor (Eto) |
| `m`, the amplification | chain length of theta lifts | `m ∈ [√x, 2√x]`, `isLeast_m` (`Reduction/Data/Existence.lean:555`) | — | Frobenius at an auxiliary prime `q`, `m ≈ X^{1/2−δ}` (Eto) |
| upper side | divisibility from composed theta lifts (Theorems A, C) | Theorem A (`UpperBound`, `Derivatives`), Theorem C (`Determinant`, `OneLift`, `Congruences`) | A: `Curve`, `Columns`, …; C: `Heights`, `Rows`, … (`GUIDE.md` §2) | `ArithmeticBound` (`…/Activation/Statement.lean:27`), 100k-line cone |
| lower side / non-degeneracy | covolume from below (product formula) | Theorem B (`Spanning`) and C's covolume | B: `Filling`, `RealPlace`, `DiscreteSeries` | `GainLowerBound` (`…/Comparison/Gain.lean:80`), 94k-line cone, **independent of the primes and the zero** |
| Stepanov | "a descendant", per the note | `New.stepanov_count` (`New/UpperBound/ElementaryDivisors/RootLemma.lean:61`) | — | Stepanov–Bombieri, per Eto |

**What the table shows.** The two families agree on the endgame's *job* and differ in its *direction*. Alpöge's family
bounds a prime sum from above for all large `x`. OpenAI's derives a frequent excess from the zero and refutes it. Neither is
the windowed Landau–Turán statement of the Wikipedia account (`COMPARISON.md` §10.4, §11.2). Both are one-sided, and both
need only the sign of an order of vanishing, never its size. That is why neither touches this project's multiplicity rows
(`COMPARISON.md` §10.5).

## 3. What the machine cross-reference found

`tools/xref.py` over the six indexes. The full output is `~/riemann-trees/xref.md`; it takes 22 s.

* **Anchors [parsed].** These are the statements that mention a key Mathlib object. `NumberField.dedekindZeta`
  occurs in OpenAI's tree (12) and in Alpöge's (23), and nowhere else. `DirichletCharacter.LFunction` occurs in Alpöge's
  (236) and Sernau's (1 + 1), but not in OpenAI's slice, which reaches Dirichlet only through Hecke characters and
  `Statements`. `riemannZeta` is concentrated in zeta-23 (111) and Alpöge (115). `meromorphicOrderAt` is OpenAI's tool (26);
  `analyticOrderNatAt` is zeta-23's and Sernau's.
* **Shared results: none of substance.** 342 candidate pairs use the same set of distinctive Mathlib names and read alike
  once binder names are erased. 253 of them are inside one family, Sernau against his own compact edition or against
  Alpöge. Of the **89 across families**, every one read here is a generic helper: integrability of a continuous function,
  `log → ∞`, power-series substitution, `Nat.card` bounds. The single arithmetic pair is a prime-sum bound
  (`sum_log_sq_div_sq_primes_dyadic_le` against `Zeta23.XiPrime.sum_prime_log_sq_div_sq_le`), shared by Alpöge's tree and
  zeta-23, which he co-authored. **[parsed, then read]** The three families build disjoint vocabularies. Below the
  headline statements, there is no result one tree proves that another merely restates.
* **The editions do not concord by name.** Of Sernau's 23,839 readable declarations, 7,895 can be matched in his compact
  edition by name (full, with `New.` dropped, or by a unique last component). Only 754 can be matched in Alpöge's release,
  almost all by last component. The rewrite renamed everything, so a reader moving between editions needs the stage
  table (§2), not the names.

## 4. Where they meet in Lean: `Riemann/Trees.lean`

The headline definitions of all three, copied **verbatim** and compiled on this repository's pin. Alpöge's `src/Statements.lean` and
both Sernau editions' are **byte-identical** files (SHA-256 `79ef7ca776e42abe…` for all three). **[read]** The bridges between them are below. **[proved here]**, standard three axioms each
(`audit/PrintAxioms.lean`):

| theorem | says |
|---|---|
| `Trees.riemannZetaZerosOnLine_iff` | Alpöge/Sernau's `RiemannZetaZerosOnLine ↔ RiemannHypothesis` (Mathlib's, which OpenAI states). It is `Iff.rfl`: the explicit cast elaborates away, so **all three trees' RH theorems prove one proposition** |
| `Trees.primitiveDirichletLZerosOnLine_of_oaiGRH` | OpenAI's GRH (primitive χ, every zero off its `trivialZeros`) implies Alpöge/Sernau's primitive strip form |
| `Trees.extendedRiemannHypothesis_of_criticalLine` | OpenAI's top statement `CriticalLine` implies `ExtendedRiemannHypothesis K` for every `K : Type`, by uniqueness of continuation on `ℂ ∖ {1}`. This is the step that keeps OpenAI's ERH from being vacuous |
| `Trees.primitiveDirichletLZerosOnLine_of_dirichletLZerosOnLine` | the all-characters strip form implies the primitive one |

*(`451`: six more bridges, among them **`CriticalLine → RiemannHypothesis`** and **GRH from ERH given one named
`CyclotomicFactorization` hypothesis**. *(`452`: that hypothesis is now proved, in `Riemann/TreesCyclotomic.lean`, so
`CriticalLine → OaiGRH` holds outright.)* The full table is `TOOLKIT.md` §1.2. Item (b) below is done.)*

**Not bridged here, and why.** (a) Alpöge/Sernau's `DirichletLNonvanishingRightOfHalf` against the strip forms: the
reverse direction needs the functional equation of `L(χ, s)` and the imprimitive Euler factors. (b) `CriticalLine →
RiemannHypothesis` on this pin: OpenAI's `Rational.lean` does it in 93 lines at `d13f23b`, and porting it is a session of its own.
(c) `OaiGRH` against `DirichletLNonvanishingRightOfHalf`: (a) plus OpenAI's trivial-zero convention for `q = 1`. All three are
in `LEADS.md` `450`.

## 5. How to work across the trees

* **Find a result:** grep `~/riemann-trees/index/*.jsonl` by name or statement. For this repo, use `forensics/statement_index.tsv` first (`R7`).
* **Read a stage:** go to §2's row, then the explorer data for that tree. For OpenAI's tree, cut the stage's cone with
  `tools/oai_slice.py <root>`: the skeleton is 5.7k lines and `PrimeTarget` is 34k (`COMPARISON.md` §11.2).
* **Relate two trees in Lean:** restate the statement verbatim in `Riemann/Trees.lean`, prove the bridge on this pin, and
  register it in `audit/PrintAxioms.lean`. Never import across pins and never axiomatise a tree's theorem (`R5`).
* **Rerun after an upstream change:** bump the pin in `trees.json` and `tools/trees.sh`, then run `tools/trees.sh all`, and diff
  `xref.md`.
