# TOOLKIT — what can be used now, and the tools to use it with

**Written `SESSION 451`, 2026-12-16.** Part 1 is the mathematics: which results the three RH proofs supply, where
each is proved in Lean and at which pin, and how far it already reaches this repository's pin. Part 2 is the software:
every tool and guard in this repository, by job. Grades follow `COMPARISON.md`: **[built here]**, **[proved here]**,
**[secondhand]**, and **[RECALL, UNVERIFIED]** for literature quoted from memory and not yet fetched (`R11` applies
before any of it is used).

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
| ERH for every `ℚ(ζ_q)` **+ `CyclotomicFactorization q`** | GRH, primitive χ, strip form | `primitiveDirichletLZerosOnLine_of_erh` | `L(s, ψ*) = L(s, ψ)` for primitive `ψ` (`LPrim_of_isPrimitive`) |
| the same | OpenAI's full GRH | `oaiGRH_of_erh` | plus reflection through the functional equation (`gammaFactor_ne_zero`) |
| OpenAI's GRH | Alpöge/Sernau's primitive strip form | `primitiveDirichletLZerosOnLine_of_oaiGRH` | trivial zeros are ≤ 0 |

**Is GRH "trivial" from ERH?** On paper, yes: `ζ_{ℚ(ζ_q)}(s) = ∏_{χ mod q} L(s, χ*)` makes it one line. In Lean on this
pin, **no**. That factorisation is absent: a grep of the pin's Mathlib for `dedekindZeta` hits only its definition. So it
enters `Trees.lean` as the one named hypothesis `CyclotomicFactorization q`, and everything else in the derivation is proved.
OpenAI did not prove the factorisation either. They specialise their Artin theorem (Brauer induction, a 36k-line cone) to a
cyclotomic representation. Proving `CyclotomicFactorization` on this pin is `LEADS 451`(a): with it, GRH follows from ERH
with no hypothesis at all.

**RH, by contrast, is trivial from ERH in Lean as well.** It is about 60 lines, all on Mathlib, and done.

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

**What none of them gives:** the multiplicity of zeros. RH places the zeros and says nothing about their order. So
`NscStd` moves only through results like BHB13 that use RH as an *input*, never through the RH proofs themselves
(`COMPARISON.md` §10.5).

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
