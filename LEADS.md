# LEADS — the cutting-room floor


## `SESSION 181` — the profile dictionary, completed for the ledger and open for one quantity

Every ledger quantity now has a profile reading: `N`, `Noff`, `N⊛`, `Nsc`,
`NscStd` (the original five), `oddAtoms`, `atomCount` (`180`) and
**`hauntedCount`** (`181`, axiom-free). The last two were definitional
connections nobody had written down, and `hauntedCount`'s absence mattered — it
is the quantity `HauntedDensity`, the ladder and the off-line exchange all
consume, so had it not been a profile functional the blindness analysis would
have had a hole exactly where this project's own coined quantity lives.

**One quantity appears NOT to be a profile functional, and this is an argument,
not a theorem.** `ZeroData.distinctZeros` (introduced at `167` for the Wu
dictionary) counts distinct *points*; a profile entry `(m, o)` records `o` units
of off-line **mass**, not how that mass splits into distinct points. Two
configurations with profile `(4, 4)` — one ordinate with two off-line pairs at
distinct `β`, versus one pair at doubled multiplicity — should share a profile and
differ in `distinctZeros`.

**Not proved here.** Building the doubled-multiplicity witness needs a
construction the file does not have, and `175`/`176` are the record of what
happens when a plausible structural claim is written as though established. Filed
as the shape of an explanation for why `167`/`168`'s dictionary had to be an
*inequality* (`atomCount ≤ distinctZeros`) rather than an identity.

> **`SESSION 182` — attempted, and the witness pair is now named rather than
> sketched.** The construction exists and needs nothing new:
>
>     A = configAt 0 0 2 a                              -- one pair, doubled
>     B = superpose (configAt 0 0 1 a) (configAt 0 0 1 b)   -- two distinct pairs
>
> with `a, b ≠ 1/2`, `a ≠ b`, `a ≠ 1 − b`.  `superpose` imposes no disjointness,
> so both stack four off-line zeros at ordinate `0`: `H = 4`, `offAt = 4`,
> profile `{(4, 4)}` for both, while `distinctZeros` is `2` and `4`.
>
> **The profile half is easy** — `H_superpose` and `offAt_superpose` are additive
> and `configAt_H` / `offAt_configAt_self` / `offAt_configAt_other` give the
> values. **`409` corrects this line**: it said `configAt_offAt`, a name formed by
> symmetry with `configAt_H` that has never existed on disk. **The `distinctZeros` half
> did not close**: it needs `Finset` cardinalities over multiset literals
> (`toFinset_add`, `toFinset_replicate`, pairwise distinctness of four points in
> `ℝ × ℝ`), and the attempt was reverted rather than left half-built.
>
> So the claim is **still unproved**, but it is now a specified obligation with a
> named witness pair and a known hard half, rather than an argument.

> ✅ **PROVED, `SESSION 184`.** `Blindness.distinctZeros_not_profile_functional`
> (axiom-free): same profile `{(4,4)}`, and
> `distinctZeros A < distinctZeros B`. The route that worked avoids computing
> `distinctZeros B` at all — `A`'s support is contained in `B`'s and `(b, 0)` is
> in `B` and not in `A`, so `Finset.card_lt_card` gives the strict inequality.
> Three attempts: `182` and `183` both tried to *count* `B`.
>
> **`SESSION 183` — second attempt; half closes, and the working proof is
> recorded here so a third does not rediscover it.** The lemma name `182` guessed
> wrong is `Finset.card_insert_of_notMem` (capital `M`). With it, the *easy* side
> compiles:
>
> ```lean
> example {a : ℝ} (ha : a ≠ 1/2) : distinctZeros (configAt 0 0 2 a) = 2 := by
>   classical
>   have hane : a ≠ 1 - a := fun h => ha (by linarith [h])
>   show (Multiset.toFinset (Multiset.replicate 0 ((1/2 : ℝ), (0:ℝ))
>       + (Multiset.replicate 2 (a, (0:ℝ))
>         + Multiset.replicate 2 ((1 - a : ℝ), (0:ℝ))))).card = 2
>   rw [Multiset.toFinset_add, Multiset.toFinset_add, Multiset.toFinset_replicate,
>     Multiset.toFinset_replicate, Multiset.toFinset_replicate]
>   norm_num
>   rw [Finset.card_insert_of_notMem (by simp [Prod.ext_iff, hane])]
>   simp
> ```
>
> **The four-point side still does not.** `simp` leaves one membership goal
> (`¬b = 1 − b`) that its own hypothesis should discharge, and forcing it with a
> structured `refine`/`simp_all` hits `maximum recursion depth`. Two attempts,
> stopped by a kill condition set before the second began. The obligation is
> unchanged: **`distinctZeros (superpose (configAt 0 0 1 a) (configAt 0 0 1 b)) = 4`**,
> everything else in the argument being in hand.


## `SESSION 159` — a simplicity route that consumes *location* rather than multiplicity

Read from displayed statements in Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh,
arXiv:2306.04799 (fetched and read, **not** `[RECALL]`):

* **Theorem 2.** If every zero with `T^{3/8} < γ ≤ T` lies in the thin box
  `|β − 1/2| < 1/(2 log T)`, then for sufficiently large `T` at least **61.7%**
  of the nontrivial zeros are **simple**.
* **Theorem 3.** The same `61.7%` from a strong zero-density hypothesis:
  `N(σ,T) = o(T^{2(1−σ)})` for `1/2 + 1/(2 log T) ≤ σ ≤ 25/32 + η`.
* The paper's own remark: the method *"neither requires nor provides any
  information on whether any of these zeros are on or not on the critical line."*

**Why this belongs in the registers.** Every rung of `PRICES.md`'s menu is a
hypothesis about **multiplicity** (`NoSmallHaunted m`, `H ≤ M`). These two are
hypotheses about **location** — a thin box, and a density bound — and they buy a
simple-zero proportion without touching the line question. That is a *third axis*,
and the project has priced nothing on it.

✅ **Dictionary written, `SESSION 160`, and the axis dies on it.** Their `simple`
is multiplicity-one over *all* nontrivial zeros — the paper's own remark is that
the method says nothing about location — whereas **both** our notions demand
`p.1 = 1/2` (`Basic.lean`: `Nsc` and `NscStd` each filter on it). So theirs is a
**third, weaker quantity**, now named `ZeroData.NscAny`, and
`ZeroData.NscStd_le_NscAny` (axiom-free) is the entry that makes the numbers
comparable.

The consequence: our certified `NscStd/Nz ≥ 0.6725` transfers to *their* quantity
at the same constant, so the project already holds **67.25% on the very thing
they bound**, against their conditional `61.7%`, and without the thin-box or
zero-density hypothesis. ⚠️ **OVERCLAIMED — corrected `SESSION 163`.** What follows is true of
**arXiv:2306.04799's simple-zero theorems**, and I wrote it about *the location
axis*. The axis is wider than that instance. `Program.routeIII_with_narrowBox`
consumes a **narrow-box** hypothesis — location, not a ledger row — and
`conjectural_routeIII` delivers the `Nsc` row at `2/3 − ε`, i.e. **+15.79
points**, at a cone of **one** axiom. It was in the repo the whole time, in the
`Conjectural` section, and I never put it on the menu. See `PRICES.md`.

**That instance of the third axis buys nothing the ledger does not
already have, and it is aimed at a weaker row than the menu operates on.**

✅ **`SESSION 161` — and the reverse direction is walled, at every strength.**
`ZeroData.NscAny_le_NscStd_add_Noff` (axiom-free) is the exchange rate the other
way: `NscStd ≥ NscAny − Noff`. So a lower bound `NscAny ≥ κ·N` yields
`NscStd/N ≥ κ − 0.3275`, and beating `0.6725` needs `κ > 1` while
`NscAny ≤ N` (`NscAny_le_N`) caps `κ` at `1`. In exact rationals:

| `NscAny/N ≥` | gives `NscStd/N ≥` | beats `0.6725`? |
|---|---|---|
| `0.617` (their theorem) | `0.28950` | no |
| `0.900` | `0.57250` | no |
| `1.000` (every zero simple) | `0.67250` | **exact tie** |

**And the tie is not a coincidence — it is circularity.** The only off-line bound
we hold is `certified_offline`, which is `offLineImport_of_proportionStd
certified_std`, i.e. `β = 1 − κ` derived from the row being improved. The route
returns exactly what it consumed. `provenance_lint`'s **Rule 1** shape, on a
chain nobody had drawn.

**So no result of this genre can move the ledger through this route at any
strength, on the unconditional off-line bound.** What would break the wall is an
*independent* `β < 1 − κ`. `offline_via_xiPrime` **is** such a bound
(`β = 0.14162`, giving `0.85838` at `κ = 1`) — but it is `1 − κ'` minted from the
ξ′ row instead, and carries ξ′'s two hypotheses and two extra axioms. The
circularity moves rather than disappearing.

*Original note, superseded above:* that `61.7%` is comparable to any row of our
menu was **not claimed** until the dictionary existed. Their `simple` is
multiplicity-one over all nontrivial zeros; our rows are `Nsc` (`H = 1` at an
ordinate) against `Nz`.

*Also noted, not chased:* the paper attributes to PRZZ "more than **41.7%**"
simple, where this project records `0.4162`. Either a rounding of the same
result or a slightly weaker transcription; it carries no weight, since `147`
established the figure is redundant and `233` deleted the axiom that carried it.

> **`SESSION 246`.** This paragraph cited `Assumptions.baseline_przz`, which
> `233` removed on Joop's ruling. The `0.4162` figure survives as the theorem
> `Riemann.przz_of_zeta23`, derived from `baseline_zeta23` by
> `Family.ProportionStd.mono`; the axiom does not.

From Addendum 2 (Joop, 2026-08-13). Pointers into the space, decoupled from
the validity of the arguments that surfaced them. Nothing here has been acted
on yet; promotions into the skeleton get a `SESSION.md` event.

| # | Lead | Verdict this session | Cost to pursue |
|---|---|---|---|
| L1 | Differentiation *is* the arithmetic heat flow: `ξ^(m)` as a discrete `t`, keeping the Euler product Tao's obstruction removes | **Promote.** It is the one lead that changes the *structure*: it merges Routes II and III, and Route II's derivative side is already unconditional (ISSUES #2). Concretely: does `DensityNearLine` for `ξ^(m)` have an `m`-uniform transfer to `ζ`? | medium (literature: Forum Math. 2020 on `ξ^(m)`, Ki's Farmer–Rhoades convergence) |
| L7-Fujii | Fujii/Tsang proved **all** `2k`-th moments of `S(t)` unconditionally; the skeleton uses only `k = 1` | **Promote, jointly highest.** This is existing *unconditional higher-moment* information — the shape [OPEN D] wants. If the Gallagher–Mueller identity has a `2k` analogue, `C` is not obviously capped at `4/3` | medium |
| L3 | Davenport–Heilbronn / Epstein as a **negative control**: every lemma that forces zeros onto the line must identifiably fail for D–H | **Adopt now as a standing rule.** Directly relevant to ISSUES #8: an abstract-`Family` bridge that "works" for arbitrary families would prove too much for D–H. Also gives *real* off-line zeros for numerics instead of synthetic perturbations | cheap, permanent |
| **L9** (supersedes L5) | Port the post-1974 extremal technology into the unconditional signature container. **Donor identified: Chirre–Gonçalves–de Laat [CGdL20]** (extremal functions via SDP), 0.679 "by Montgomery's method with an optimized test function" — *not* CCCM | **Architecturally possible** (code read below), and the donor's 0.679 sits exactly in the gap our λ-sweep predicted. Headroom proved: ≤ 0.6818287 | small–medium |
| **L10** (new) | de Laat–Rolen–Tripp–Wagner arXiv:1908.04876 bound `N*(T) ≤ (1.3208+o(1))N(T)` for Dedekind zeta, improving 1.3275. **Under RH their `N*` is our `N⊛`** — the SDP school has been optimising the master coordinate of (★) directly, for years. Their programs "interpolate between the pair-correlation bound and Cohn–Elkies sphere packing in dimension 1" | **Promote.** A systematic *window-generation engine* for the container, not a single optimum. Note `1.3275 = 2 − 0.6725` is literally our `Cbound_lt_record` threshold, and `1.3208 ↔ 0.6792` | medium |
| **L11** (new, **classified AH-sensitive — ISSUES #15**) | Conrey–Ghosh–Gonek 1998: under RH **+ Generalized Lindelöf**, ≥ 70.3704% simple (≥84.57% distinct) — **above** the bandwidth-one ceiling 0.68183, via mean values of Dirichlet series sampled at zeros, not pair correlation | **Study target for [OPEN D].** First known over-ceiling technique; an existence proof that the ceiling has a far side. Standing question: run the L8 AH-oracle on CGG98's *mechanism* — would it work in an AH-world? First classification of an over-ceiling method | cheap (analysis only) |
| L2 | F. Brown: finite Li positivity ⟺ explicit zero-free regions; `λ_n` computable to `n > 20000` | Parked, interesting: it is a *different supplier* for the same interface as Doubt 3 / ISSUES #1 — and ISSUES #1's corrected form now asks for exactly a zero-free-region-flavoured input | one search + Arb numerics |
| L4 | Integral-operator form of the Bombieri/Yoshida functional | Background; relevant when the zeta-23 import is done for real (ISSUES #4) | low |
| L8 | **The AH oracle**: autopsy every failed/stalled attempt against the Alternative Hypothesis (BGST arXiv:2508.10857) — "would this mechanism have gone through in an AH-world?" `yes` → `correlated` (factors through pair information); `no/unclear` → `AH-sensitive`, escalate as an [OPEN D]-grade signal | **Adopt now, same tier as L3.** Together they make the three-column testbed (Odlyzko / Davenport–Heilbronn / AH-synthetic). The fingerprint across the three columns says what information a lemma *actually* consumes, independent of its prose; a mismatch is bin-3 | cheap, permanent |
| L6 | Crank-adjacency signal at the [OPEN A′] framing | Noted. Weak evidence that the A′ coordinate is natural. Do not cite | none |
| L7-NB | Nyman–Beurling–Báez-Duarte lower-bound machinery, dualised toward `N⊛` | one search's worth | tiny |
| L7-Res | Resonance method (Bondarenko–Seip) as a supplier for [OPEN 0′] close pairs | one search's worth | tiny |

## The three-column testbed (L3 + L8)

Every lemma that is supposed to force zeros onto the line gets three columns:

| column | what it is | expected verdict |
|---|---|---|
| Odlyzko zeros | the truth | passes |
| Davenport–Heilbronn | functional equation, **no Euler product**, real off-line zeros | **must fail**, and the failure point must be traceable to the missing Euler product |
| AH-synthetic | spacings locked near half-integer multiples of the mean gap (2508.10857's model) | passes ⟹ the lemma is pure pair information (`correlated`); fails ⟹ `AH-sensitive`, escalate |

Fingerprints go in `ISSUES.md`. **Jackpot branch:** any attempt that appears
to refute AH-configured zeros unconditionally — stop and write it up.

Retro-fingerprint of what exists today (claimed, not yet numerically tested):
`Basic`/`Transfer` are pure counting and pass **all three** columns — they
assume nothing about `ζ` beyond reflection symmetry, which is exactly why
`ZeroData` admits Davenport–Heilbronn-like families (ISSUES #8). `Fujii`'s
`Cbound` is second-moment input: `correlated` by construction, which is the
§5 ceiling restated. Nothing in the repo is yet `AH-sensitive` — consistent
with the claim that no route here passes `4/3`.

## L9: what the E2 code reading settles

`Zeta23/XiPrime/Defs.lean` makes the container **doubly parameterised**:

```
cWin D lam v := lam·(∫v)² / (∫v² + lam·jWin D lam v)
jWin D lam v := 2∫₀¹ D(lam·r)·(v⋆v)(r) dr
kappaXi lam v := 1 / cWin D1 lam v
```

* `D` is the **pair-correlation kernel**, a free parameter. `D(s) = s` is the
  ζ case (their own comment: "For D(s) = s this equals `Zeta23.ThmD.cFun`");
  `D₁` is the `ξ'` form factor — Farmer–Gonek's `F₁` minus its `T^{-2α}log T`
  term — given in **closed form** as a convergent series with a certified
  truncation (`D1trunc 9`, tail `ε₉ ≤ 3.43·10⁻⁷`).
* `v` is the **extremal window**, also free. `cert_of_strict_at_one` is
  generic in `v`; two instantiations exist (`vFlat`, `vQuartic`).

So the 1974 freeze is a *choice of `v`*, not a structural limit: **the
container can consume post-1974 extremal technology.** Cost of a swap: a new
`v` must (i) be a `ModFactor` (so the generic `admWindow_phiM` applies —
`vQuartic` needed only "f_Q = √vQuartic(·/L) is a ModFactor (A = 3/2, B = 12)"),
and (ii) have exactly-rational moments `∫v`, `∫v²`, `v⋆v`, `2∫₀¹D1trunc·(v⋆v)`
(`Certificate/Poly.lean`). Roughly one small subdirectory per window.

**The headroom is proved, and it is small.** zeta-23's own
`PairCeiling.ceiling_law256` shows every *bandwidth-one* certificate of this
type certifies at most **0.6818287** (+2.55·10⁻⁶ slack). So:

> L9's payoff window is `0.6725 → ≤ 0.68183`, i.e. **at most +0.93pp**, and
> the conditional record 0.6792 sits inside it.

> ⚠️ **Correction, carried up from cycle 3 (`E.md` E17).** `+0.93pp` is the
> *total* gap to the ceiling; it is **not** the available headroom. CGdL 2020
> already took `0.65pp` of it, so the bandlimited class's **remaining** headroom
> is **`0.28pp`**. Quote `0.28pp`, never `0.93pp`, when the question is what is
> left to win. (This correction lived only at line 275 and in `E.md`; it is
> repeated here because the stale framing is what a reader meets first —
> `CLAIMS.md`'s ordering rule.)

That is worth having — it would move the certified number without closing any
OPEN box — but it cannot approach the `4/3` question. Any port aiming higher
must leave bandwidth one, which is [OPEN D] again.

## Immediate consequences for the plan

* **L3 and L8 are adopted as project rules.** L3 is already written into
  `ISSUES.md` #8: any bridge `Prop` quantified over an arbitrary `Family` is
  suspect precisely because Davenport–Heilbronn is such a family. L8 applies
  from the next failed attempt onwards.
* **L1 + L7-Fujii** are the two candidates that could change what the
  skeleton *is*, and both bear on the `4/3` floor of §5. They belong in the
  next session's divergence phase, before any more plumbing.
* **L5** is the only item that could move a number without closing a box, and
  it is independent of everything else here — good subagent work if wanted.

  > ⚠️ **Refuted by the project's own history (`SESSION 127`).** `084` moved the
  > `Nsc` row from `0.00%` to `50.88%` without closing any box and without
  > touching `L5` — it was pure combinatorics on the existing baseline. The
  > board assessment above is from session 003 and was never revisited.


## Session-003 wildcard: the λ-sweep (L9 numerics, done)

Ran the ζ-case container (`D(s) = s`) with the window **optimised exactly**
rather than guessed: for fixed `λ`, maximising
`c(λ,v) = λ(∫v)²/(∫v² + λ²∬|s−s′|vv′)` over `v` is a linear solve —
`M v = a`, `a = h·1`, `M = h·I + λ²h²K`, `K_ij = |s_i−s_j|`, optimum value
`c*(λ) = λ·aᵀM⁻¹a` — so the optimum over *all* windows is computable, not just
the value at a candidate. N = 160.

| λ | `c*(λ)` | `2 − 1/c*` |
|---|---|---|
| 0.75 | 0.6325448 | 0.4190843 |
| **1.00** | **0.7533028** | **0.6725126** |
| 1.25 | 0.8299265 | 0.7950740 |
| 1.50 | 0.8728770 | 0.8543632 |
| 2.00 | 0.8995905 | 0.8883831 |

**Finding 1 — the M–T identification is confirmed at the level of the
optimisation, not merely at the candidate.** At `λ = 1` the optimum over all
windows is `0.6725126` against `3/2 − ϑ cot ϑ = 0.6725007` (quadrature error
~10⁻⁵). So `cos(√2 x)` is not one good window among many: it *is* the
optimiser, and Montgomery–Taylor 1974 already saturated the `v` slot.

**Finding 2 — this changes L9's prediction, and the dispatch confirms it.** If window shape at `λ = 1` is
already optimal, **post-1974 extremal technology cannot buy anything through
the `v` slot of this container.** The 0.93pp *total* gap up to zeta-23's proved
bandwidth-one ceiling (0.6818287) — of which only **0.28pp remains** after CGdL
2020, see the correction above — therefore does not live in window shape; it
must live in the richer certificate class their ceiling theorem quantifies
over (the `r`-weighting of `PairCeiling/Stability.lean`). L9's port target
moves accordingly — and this is consistent with the session-003 preview
wobble that BGST/GS attribute 67.9% to *Montgomery's method with improved
inputs*, not to a new extremal function. **L9 is demoted from "cheapest
constant movement" to "attack the certificate class, or nothing".**

**Finding 3 — [OPEN D] is quantified in the container's own coordinates.**
The `λ ≤ 1` restriction *is* the bandwidth-one/second-moment ceiling
(Montgomery's `F(α,T)` is known only for `|α| < 1`). The payoff curve past it
is steep: λ = 1.25 → 0.795, λ = 1.5 → 0.854, λ = 2 → 0.888. So extending the
admissible support by 0.25 is worth ~12pp, the next 0.25 ~6pp. That is a
concrete price tag on [OPEN D], and it says the *first sliver* of extra
support is worth far more than any amount of work inside `λ ≤ 1`.

Caveats: N = 160 midpoint quadrature, ζ-case kernel, and "λ > 1 = beyond known
support" is our reading of the container, not a quoted theorem. Numeric, not
certified. **Not** an escalation: no Lean change, certified number untouched.


---

# Entropy basket W1–W5 (dispatch, 2026-08-13)

One per cycle in the wildcard slot; L8 autopsy on every failure.

| # | wildcard | chat-instance prior | status |
|---|---|---|---|
| W1 | **Parity of `H`.** A "haunted" ordinate (on-line zero + a symmetric ghost pair) has `H(γ) ≥ 3`, odd. Does anything unconditional penalise odd `H`? | only virgin territory on the list | **queued — now top of the list** |
| W2 | **AH's horizontal footprint.** What horizontal structure does AH-spacing force, once combined with the `N⊛` identities and `ρ ↔ 1−ρ̄`? Jackpot branch applies | lottery ticket, side payoff certain | queued |
| W3 | **Audit the integers.** Is `rank A ≥ 2trA + 4trB − 4n₊(B) − ‖A+B‖²_HS` tight *at realised configurations*? Slack there = certified movement with no new analysis | the answer-thief's move | queued |
| W4 | **`F ≥ 0` past bandwidth one** | genuinely underpriced; bet a session | **DEAD — autopsy below** |
| W5 | **Dedekind ζ as positive control** (dLRTW have SDP-optimised `N*` there) | lottery ticket, testbed payoff certain | queued |

## W4 — **RESURRECTED. The autopsy below reached the wrong verdict; read the correction first.**

### Correction (dispatch of 2026-08-13, verified in the Lean source)

W4 was not an idiocy. **It shipped in 2018 as Chirre–Gonçalves–de Laat**,
*Pair correlation estimates for the zeros of the zeta function via
semidefinite programming*, Adv. Math. 361 (2020) 106926, arXiv:1810.08843 —
whose own introduction says the key idea is *"to replace the usual bandlimited
auxiliary functions by the class of functions used in the linear programming
bounds developed by Cohn and Elkies for the sphere packing problem"*.
Cohn–Elkies functions trade compact spectral support for **sign conditions
outside the band**, admissible precisely because `F(α,T) ≥ 0` everywhere for
free. That is W4, exactly.

**Where the autopsy went wrong.** It argued that `F ≥ 0` past the wall only
*licenses discarding* the unknown tail, hence lands you back inside the capped
bandlimited class. False: the Cohn–Elkies move keeps the **test function**
non-bandlimited and signs away only the unknown region's *contribution*. The
certificate that results is outside the bandlimited class, and CGdL's `0.679`
against the bandlimited optimum `0.6725126` is the proof that the widening
pays.

**What survives of the autopsy.** Only its part (b), and in weaker form: the
zeta-23 container *as built* cannot host a wide certificate, because
`lam < 1` is a hypothesis of its explicit formula (`wEF_flat`,
`FamilyHyps.lam_const`). Widening it means re-deriving the explicit formula
for a taper without compact support — real work, and exactly what "class swap"
names.

### The ceiling-class check (queued by the dispatch; run, and decisive)

`Zeta23/PairCeiling/Stability.lean`, `theorem ceiling_stability`: the weight
`r` carries derivative hypotheses **on `Icc 0 1` only**, the masses `s j` sit
at grid points `j/N`, `j = 1..N`, and the conclusion bounds
`|Σ_{j≤N} s_j·r(j/N) − ∫₀¹ r(x)·x dx|`. Everything lives on `[0,1]`.

> **`ceiling_law256`'s `0.6818287` caps the *bandlimited* class. It does not
> bind CGdL-type certificates.**

So the "0.93pp remaining" arithmetic restructures:

| class | best known | proved ceiling |
|---|---|---|
| bandlimited window at `λ=1` | `0.6725126` (M–T; our linear solve) | — |
| bandlimited certificates (r-weighted) | — | **`0.6818287`** (zeta-23) |
| sign-constrained past the band (Cohn–Elkies / SDP) | **`0.679`** (CGdL) | **none known here** |

CGdL sitting below `0.6818287` is therefore *not forced* — it is where their
SDP landed in a class the ceiling does not cap. **The headroom above `0.679`
is unknown**, which is a materially different statement from "0.0028 left".

### L9, re-scoped

Not a window swap — a **class swap**: widen the container's certificate class
from bandlimited to sign-constrained-past-one, with CGdL (arXiv:1810.08843)
as the mathematical donor and dLRTW (arXiv:1908.04876) as the ready-made SDP
engine for generating certificates with support constraints. The blocking
step is the explicit formula's `lam < 1`, not the window.

### The original autopsy, kept for the record (verdict superseded)



The kill condition was "check whether `PairCeiling` already uses `F ≥ 0`
outside; if so W4 dies". It doesn't — and W4 dies anyway, for a sharper
reason.

**What `PairCeiling` actually caps.** `Stability.lean`'s header is explicit:
the weight `r` and every identity live on `[0,1]`, and — its own words — *"No
sign condition on s."* So the ceiling theorem bounds certificates whose weight
is supported in `[0,1]`. It assumes nothing about `F` past 1 and would not
notice a certificate that used `F ≥ 0` there. W4's reading of the ceiling was
**correct**.

**Why W4 dies regardless.** The wall in this container is not `F`-side
ignorance. It is a **prime-side hypothesis of the explicit formula**:

```
theorem wEF_flat (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam < 1) : WEF …
structure FamilyHyps … lam_const : ∃ lam, 0 < lam ∧ lam < 1 ∧ ∀ T, (Pf T).lam = lam
```

`λ < 1` is a *hypothesis of the explicit formula itself*, not a consequence of
not knowing `F`. And `F ≥ 0` past 1 is the classical device for **discarding**
the unknown tail — it is what licenses restricting to bandwidth one in the
first place, i.e. it lands you back inside exactly the class the ceiling caps.
Nonnegativity cannot repair a prime side whose estimate is only valid for
`λ < 1`.

**What this buys, which is more than the wildcard cost.** The `λ ≤ 1` wall of
ISSUES #12 is now *located*: it is the range of validity of the explicit
formula's prime side, not a gap in pair-correlation knowledge. So the ~12pp
per quarter-unit of support is priced against **prime-pair (Hardy–Littlewood)
input** specifically — which is what the program document's [OPEN D] said, now
confirmed in the container's own source rather than by analogy. Fazzari–
Gerspach's limited unconditional range is the right shape of donor; `F ≥ 0` is
not.

**Repricing.** W4's death raises W1 and W3, which need no support past the
wall at all. W1 is the only item on the board touching virgin territory *and*
the live ISSUES #13 split, so it takes the next wildcard slot.

Not settled by this autopsy: whether some certificate class *outside* this
container can consume `F ≥ 0` productively. Only that this container cannot
host it, and for a reason on the prime side.


---

# Entropy basket II — W6–W15 (dispatch, 2026-08-13)

Same rules: one per cycle, kill condition stated before running (R12), L8
autopsy on failure. Calibration from basket I: treat each as *simultaneously*
a research direction and a literature probe — expect ~2 to already be papers.

| # | wildcard | prior | status |
|---|---|---|---|
| W6 | **Haunted-ordinate census.** Does an unconditional equidistribution/diophantine statement (Ford–Zaharescu school) force `D(T) = NscStd − Nsc = o(N)`? If so the two rows **merge asymptotically** and the transfer cost vanishes | would delete the transfer cost outright | queued — **now top pick** |
| W7 | **Realizability.** | tightening `C` for free | **DEAD (cycle 4) — and it kills the genre, not just the item. See below.** |
| W8 | **Run the container backwards** — off-line pairs via `n₋`, *inside* the `1/log T` strip where classical density is silent | chat's priority pick | **DEAD — autopsy below, and it is the good kind** |
| W9 | **The ε of finite T.** Make the link theorem fully explicit; combine with Platt–Trudgian (12.3 × 10¹² zeros to height 3.0 × 10¹²) for a statement true for *all* `T` | first theorem with no `o(1)` | queued |
| W10 | **Price (★) in prime currency.** Translate `C < 2.345` through Goldston–Montgomery into its weakest sufficient prime-side statement; ask how much is already known on average | deepest literature probe | queued |
| W11 | **Does GUE saturate the ceiling?** | pure calibration | **DONE (cycle 3): mis-posed — the ceiling is class capacity, not an input property. Window optimum against GUE = M–T exactly; 18.18pp separates the worst and best certificates on identical input; remaining bandlimited headroom is 0.28pp, not 0.93pp** |
| W12 | **Price horizontal information.** What does the container pay for Vinogradov–Korobov? (Expected: zero.) The point is the exchange rate W8/Route III would trade at | cheapest experiment | queued |
| W13 | **Family discount (q-aspect).** CIS asymptotic large sieve gets >56% for Dirichlet L-functions by family averaging; run `(★)`/`H`/two-row over the q-family, where averaging may push effective support past 1 | **strategic — only visible route to an over-ceiling number** | queued |
| W14 | **Local Bombieri.** Exact accounting in windows with few off-line zeros, statistical where forced | honest lottery ticket | queued |
| W15 | **Ask a net what Montgomery couldn't see.** Classifier on Odlyzko vs AH-synthetic vs GUE-synthetic; interpret its features as candidate beyond-pair observables | native-to-2026 lottery | queued |

## W8 autopsy — dead, and it upgrades ISSUES #10 from "hard" to "provably out of reach *here*"

Kill condition was "if `n₋` bounds reduce to trivial rank-counting, dead
fast". What actually happened is stronger. `Zeta23/ZeroSide/TightMult.lean`
says, in its own header:

> *"At `c = 2` this says: simple zeros (`m=1, k₂=3`), DOUBLE zeros
> (`m=2, k₂=4`) and TIGHT PAIRS (a `Q`-block of eigenvalue 2, priced `c²=4`
> per pair) are all extremal simultaneously — the certificate
> (`tr Ĝ`, `‖Ĝ‖_F²`, integer atoms `m_j` on vectors of norm ≤ 1,
> `n₊(Q) ≤ p`) **provably cannot separate an on-line double zero from an
> off-line pair at depth → 0**, and cannot be improved by any further
> inequality consuming only these quantities."*

That is W8's question answered in the negative *by a theorem*: the container
cannot say anything about off-line pairs inside the dead strip, because at
depth → 0 it cannot tell them from double zeros. No dual reading will extract
what the certificate provably does not contain.

**Why this is worth more than the wildcard.** It explains ISSUES #10 — and
GLSS's whole coordinate — from the other side:

> `H(γ)` fuses double zeros and off-line pairs **because the fusion is forced
> by the information available.** GLSS chose the coordinate that identifies
> them; zeta-23 proved that any certificate of this class *must* identify
> them. Same fact, two directions.

So the dead strip is not dead for want of effort: separating its two
inhabitants requires information outside the class, which is the same verdict
W3 returned for the certificate's constants and the λ-sweep returned for its
window. **Three independent saturation results, one conclusion: this container
is finished, and everything left is new-information work** — W13's family
averaging, W10's prime side, or [OPEN D] proper.

**Route III consequence.** Any [OPEN A″] variant that hopes to bound off-line
zeros *separately* inside `1/log T` is asking this container for the one thing
it provably cannot give. A″ must come from the BGST proof's own internals or
from a different instrument — not from re-reading the signature form.


---

# X — the characterization, and basket III (dispatch, 2026-08-13)

## The visibility map, as of `SESSION 224`

Sessions `220`–`223` asked, for each quantity the project or the literature
counts, which coordinate can compute it.  Every row below was `#check`ed this
cycle rather than recalled.

| quantity | `μ_T` alone | `(μ_T, offAt)` | witness |
|---|---|---|---|
| `N`, `N⊛` | **yes** | yes | `ZeroData.N_Nstar_ordinate_functional` |
| `N_sc` | **yes** | yes | `ZeroData.Nsc_eq_ordinate_functional` |
| `Σm^k` | **yes** | yes | `Blindness.thirdMoment_determined` |
| `atomCount` (distinct **ordinates**) | **yes**, by definition | yes | `Blindness.atomCount_ordinate_functional` (`220`) |
| `oddAtoms` | **yes**, by definition | yes | `Blindness.oddAtoms_ordinate_functional` (`229`) |
| `NscStd` | **no** | **yes** | `NscStd_not_ordinate_functional` · `NscStd_determined` |
| `N_off` | **no** | **yes** | `no_muInvariant_bundle_computes_Noff` · `Noff_determined` |
| `hauntedSet.card` = `hauntedCount` | **no** | **yes** | `hauntedSet_card_not_ordinate_functional` · `hauntedSet_card_determined` (`225`); carried to `hauntedCount` by `hauntedCount_eq_hauntedSet_card` (`226`) |
| `NscAny` | no | **no** | `NscAny_not_ordinate_functional` (`220`) · `NscAny_not_fiber_functional` (`221`) |
| `distinctZeros` = `N_d` (distinct **points**) | no | **no** | `distinctZeros_not_profile_functional` · `distinctZeros_not_fiber_functional` (`223`) |

Three levels, and the boundaries are where the project's difficulties sit.

* `N_sc` is `μ_T`-visible and `NscStd` is not. `ISSUES` `#13` is the entry that keeps the two
  apart; this row gives a coordinate-level difference between them.
* The ledger occupies the middle level exactly: `ledger_determined` computes all
  five entries from `(μ_T, offAt)`, and `216`/`217` show none of the five is
  recoverable from the other four.
* **`225`:** the master identity `NscStd = N_sc + hauntedSet.card` splits the
  first row against the fifth — `N_sc` is `μ_T`-visible, so the whole of
  `NscStd`'s invisibility sits in the haunted count. The quantity this project
  coined is the coordinate the certificate class cannot see.
* **Both** quantities the literature offers are on the far side — and `227`
  relates them to each other: `NscAny ≤ distinctZeros`
  (`NscAny_le_distinctZeros`), attained at `config 1 1 a` and strict at
  `config 0 2 a`. A relation between two quantities this project's coordinates
  cannot compute, holding regardless. `NscAny` and
  `N_d` are invisible even to the fiber coordinate, and `222` draws the
  consequence: no function of the profile computes `NscAny`, so `Basic.lean`'s
  three dictionary entries are inequalities with no identity to sharpen toward.
* **`229`:** `NscStd` sits at the middle level and `NscStd_le_oddAtoms` brackets
  it above by a top-level quantity. That is what makes the bracket useful to a
  certificate class rather than merely true — the same reading applies to
  `Nsc ≤ NscStd` from below, since `N_sc` is also top-level.
* `atomCount` against `distinctZeros` is the sharp pair — distinct ordinates are
  visible, distinct points are not — and the distinct-zero route reaches the
  ledger through the former, which is why it functions at all.

## X, proposed and **partially proved in-repo the same day**

> **X.** The certificate class factors through **bandwidth-≤1 functionals of
> `μ_T := Σ_ρ m(ρ)·δ_{γ_ρ}`**, the vertical multiplicity measure. Nothing else
> enters.

The three saturations become instances: the window optimum is the extremal
kernel against `μ_T`; `lemmaR_tight` is the extremal inequality on
`μ_T`-realisable configurations; and the discrimination failure is `μ_T`
being literally unable to tell a double zero from an off-line pair — **both
are one atom of mass 2**, because `H(γ) = μ_T({γ})`.

### Proved here (W24, first instalment — `Riemann/Basic.lean`, axiom-free)

* `ordinates := Z.map Prod.snd` — `μ_T` as a multiset;
* `H_eq_count : H γ = ordinates.count γ` — **`H` is `μ_T`'s counting function**;
* `N_Nstar_ordinate_functional : N = card μ_T ∧ N⊛ = Σ_atoms mass`;
* `Nsc_eq_ordinate_functional :`
  `Nsc = card (μ_T.filter fun γ => μ_T.count γ = 1)`.

The last one is the load-bearing instance and it needed the reflection
symmetry: an atom of mass one *must* carry an on-line zero
(`on_line_of_H_eq_one`), so the `β = 1/2` clause in `Nsc` is **redundant**.

### The consequence the dispatch did not draw

> **`Nsc` is a functional of `μ_T`. `NscStd` is not.**

`NscStd` asks for the multiplicity of a *point*, which is horizontal
information `μ_T` has discarded. So the two-row split of ISSUES #13 is not a
notational accident — it is the boundary of X, drawn through our own ledger:
**the row gap is the price of horizontal information, and the transfer cost
`(C−1)/2` is what that information costs in this class.** The project's own
notion is the one native to the available information; the literature's notion
is one channel richer.

This also predicts where W6 lands: if ordinate coincidences are `o(N)`, then
horizontal information becomes free asymptotically and the rows merge — i.e.
W6 is asking whether X's boundary is visible at infinity.

### Still to do for W24 proper

State X as a theorem *about the certificate class* (not just about our
counting layer): "the certified value is a function of `μ_T` through kernels
of Fourier support ≤ 1". If the proof fails, the failure names a fourth input
the class secretly consumes — the most interesting outcome available.

## Basket III (W16–W24) — aimed at channels, per the three escape directions

`(i)` value data · `(ii)` horizontal data · `(iii)` fine/higher vertical data

| # | wildcard | dir | prior |
|---|---|---|---|
| W16 | **Landau's formula** `Σ_{0<γ≤T} x^ρ = −(T/2π)Λ(x) + O(log T)` (Gonek, uniform). `x^ρ = x^β e^{iγ log x}` is **β-sensitive**: an off-line pair contributes `2x^{1/2}cosh(δ log x)` against a double zero's `2x^{1/2}`. The `cosh` *is* the discrimination `TightMult` proved unbreakable from inside — and it is pinned to a prime value unconditionally. Kill: if `O(log T)` swamps the `cosh` gain for all usable `x` | ii | **chat's #2; my #1** |
| W17 | Fazzari's `|ζ|^{2k}`-weighted pair correlation | i | probe first |
| W18 | Any published **hybrid** consuming both `μ_T` and mollified value moments (pair correlation × Levinson) | i | structural either way |
| W19 | **Fujii's `2k`-th moments as the order>2 escape**: `k ≥ 2` are higher correlations of `μ_T`, certified since 1974–86. Does the `k=2` moment exclude the ceiling's extremal configuration? | iii | realizability with a named input |

> ⚠️ **PRICED, `SESSION 143`** (`forensics/w19_price.py`). The answer is a
> **scale separation, not a yes/no.** A mass-3 atom perturbs `∫S²` by exactly
> `2δL` (the perturbation is exact combinatorics: `ΔS = ∓1` on two adjacent
> gaps), against a main term `L·log log T/2π²`. So the signal is `o(main)` —
> but only by `1/log log T`, and at `T = 7.5×10⁴` it stands at `11.2·δ`, i.e.
> `δ ≈ 0.09` doubles the second moment. **W19 converts from "does `k=2` help?"
> into a want-ad**: an S-moment identity helps iff its error term is `o(T)` with
> no `log log` — a question about the SECOND-ORDER term of Fujii's expansion,
> not its main term. Only that one error term is now worth fetching.

> ✅ **FETCHED AND CLOSED, `SESSION 144`.** Chirre–Quesada-Herrera
> (arXiv:2006.08503) §1.2 displays the error terms. Unconditionally (Selberg
> 1946, their (1.4)) it is `O(T√(log log T))` — larger than the `2δL` signal for
> every `δ` at every height. The `o(T)` the want-ad needs exists (Goldston 1987,
> their (1.8)) but **only under RH**, and RH gives `Noff = 0`, which gives
> `hauntedCount = 0` by `Fiber.noHaunted_of_Noff_zero`. **W19 dies as an
> unconditional ledger route**, by a margin of exactly `√(log log T)`. Moved to
> `FAILURES.md`.
| W20 | Rudnick–Sarnak `n`-level, `n ≥ 3`: what is unconditional, and does BGST de-conditioning generalise? | iii | probe |
| W21 | Platt–Trudgian's 12.3 × 10¹² verified zeros as **exact microscale `μ_T` data** spliced into a theorem, not a sanity check | iii | pairs with W9 |
| **W22** | **RE-SCOPED (day cycle 2): the composition exists and has been done — see the autopsy below.** Motohashi's fourth moment as the seam of the two budgets (PRICES.md). Both traditions' walls (mollifier length, `F`-support) break on shifted-convolution input, whose common engine is the additive divisor problem, where Motohashi is the richest certified object | i | **now the hybrid's address, not a probe** |
| W23 | Non-vanishing technology (Iwaniec–Sarnak genre) re-aimed from "value ≠ 0" to "ordinate clean" | i | long shot, large pot |
| W24 | **State and prove X.** Converts the basket into a coordinate system; upgrades R13 from heuristic to decision procedure | — | **priority; first instalment done above** |


## W16 preparatory estimate (pencil, 2026-08-13) — **the kill condition does not fire**

The chat instance's kill condition: *does the `x`-window where `cosh` discriminates
overlap the `x`-window where Gonek's uniform error permits?* Computed at
`T = 10¹²`, `x = T^θ`, depth `δ ~ 1/log T` (so `δ·log x = θ`), signal per pair
`2x^{1/2}(cosh θ − 1)`, error `≍ x·log(2xT)·loglog(3x)`:

| θ | cosh θ − 1 | signal/pair | error | pairs needed (√-cancellation) |
|---|---|---|---|---|
| 0.10 | 0.0050 | 3.98e−2 | 6.66e+2 | 2.8e+08 |
| 0.25 | 0.0314 | 1.99e+0 | 7.33e+4 | 1.4e+09 |
| 0.50 | 0.128 | 2.55e+2 | 1.14e+8 | 2.0e+11 |
| 1.00 | 0.543 | 1.09e+6 | 1.88e+14 | 3.0e+16 |

against `N(T) ≈ 4.4e+12`. **The windows overlap by orders of magnitude**: at
`θ = 0.25`, detecting `1.4e9` pairs — `0.03%` of the zeros — already beats the
error. Direction (ii)'s cheapest channel is *not* error-term-blocked.

**Where the real obstruction sits: separability, not size.** Landau pins the
*total* `Σ_ρ x^ρ`, in which the off-line excess `Σ_pairs 2x^{1/2}(cosh(δⱼ log x) − 1)·e^{iγⱼ log x}`
carries phases shared with the on-line zeros. Nothing in the formula isolates
it at a single `x`. Removing the phases means averaging over `x` — and

> `|Σ_ρ x^ρ|² = Σ_{ρ,ρ'} x^{β+β'}·e^{i(γ−γ')log x}`

is a **horizontally weighted pair correlation**: manifestly not a functional of
`μ_T`, hence outside X, and the natural object of the whole wildcard.

**W16, restated after the pencil pass.** Not "use Landau's formula" but *"use
the moments of Landau sums over `x`"*. The analytic target is not a better
Landau error term — the error is fine — it is control of `∫|Σ_ρ x^ρ|²` type
averages. Literature probe for the web side: Goldston–Gonek and the
Landau-sum-moment line; my prior is that this exists and is partly
unconditional, which would make direction (ii)'s first inhabitant a 1993-vintage
theorem rather than a new one.

Status: **alive**, reshaped, not yet formalised. Kill condition retired as
answered; new kill condition — *if the second moment of Landau sums is only
available under RH, W16 dies for our purposes.*


## W7 — **CLOSED.** Epitaph: *the cheap invariants are satisfied by construction; only the Euler product bites; Davenport–Heilbronn is the witness.*

### Autopsy (overnight cycle 4) — the cheap-constraint genre is empty

Kill condition was "dies in an hour if the extremal config is all `m = 1`". It
is not all `m = 1` — `TightMult` makes doubles extremal too — but it dies
anyway, harder:

> the extremal configurations are *"on-line atoms with integer multiplicities
> `m_j ≤ c` ⊕ `b` pair-blocks"*, with `c = 2` (simple zeros) or `c = 3`
> (distinct zeros).

So the extremal configurations use multiplicities **≤ 3**, while Jensen's free
bound permits `m ≈ log γ ≈ 27` at `γ = 10¹²`. The constraint is slack by an
order of magnitude and grows slacker with height. It excludes nothing.

**The genre-level finding.** "Realizability" splits into

* **cheap constraints** — Riemann–von Mangoldt density, the functional
  equation's pairing, multiplicity caps `m ≪ log γ`: the ceiling's extremal
  configurations satisfy all of them with room to spare, *by construction*,
  because they are built from a density-normalised law with tiny atoms;
* **one expensive constraint** — the configuration must be the zero set of
  something with an **Euler product**, i.e. must satisfy the explicit formula
  against every test function.

And the expensive one is the problem itself. Davenport–Heilbronn is the proof
that it is doing all the work: same functional equation, same density, no Euler
product, and off-line zeros exist.

So no free classical invariant will exclude the ceiling's extremal
configuration, and any future proposal of that shape must first explain why the
extremal configuration is already modest in *every* cheap invariant. Filed
against E11's pincer: the "ceilings from below" jaw works; a "cheap
realizability from above" jaw **does not exist**.

**Re-checked, `SESSION 259`, and the absence is half refuted.** A jaw *does*
exist: `247`'s `oddAtoms ≥ c·N` excludes `Gauge.pairOnly`
(`Optimal.oddAtoms_bound_excludes_pairOnly`) and is `μ_T`-visible by
construction (`229`). What survives is the word *cheap* — every instance of
that bound the project holds is bought from the baseline at `c = κ`, and
`252` showed that inside multiplicity two the odd-atom currency and the
simple-atom currency are the same number
(`Blindness.oddAtoms_eq_Nsc_of_mult_le_two`), so the jaw is not a second
instrument there. The theorem's own docstring has said this since `247` —
*"neither 'the jaw does not exist' nor 'E11 is refuted': the jaw exists, is
`μ_T`-visible, and every instance the project holds is priced in `κ`"* — and
this line was the register still carrying the older form.

*`249`:* and the one class known to exclude `prop1`'s tight witness (`247`, `oddAtoms ≥ c·N`) turns at exactly `2 − c` — `oddAtom_class_ratio`. So the pincer's upper jaw does not close below the star-bound break-even; the two jaws meet at the same number rather than crossing.

*`250`:* and the reason is now an iff — `boundedMult_two_iff_star_exact`. Multiplicity `≤ 2` is not a class on which `C ≤ 2 − κ` is provable; it is the class on which `C = 2 − N_sc/N` is an equality. A pincer that wants to close below `2 − κ` has to leave the class, not sharpen inside it.

*`251`:* `oddAtoms_eq_Nsc_of_mult_le_two` — inside the class the odd-atom currency and the simple-atom currency are the same number, so `247`'s "cheap jaw" buys nothing the star bound did not already have there. It can only differ outside multiplicity two.

*`252`:* `boundedMult_two_iff_oddAtom_exact` — the odd-atom equality cuts out the same class as the simple-atom one, so the "cheap jaw" is not a weaker instrument, it is the same instrument. E11's pincer needs a hypothesis that is not a multiplicity cap in disguise.

*`287`:* and the visibility map has a level nobody had separated — `NscStd` and `oddAtoms` are functions of the **on-line count alone** (`Blindness.NscStd_eq_onAt_one`, `Blindness.oddAtoms_eq_odd_onAt`), while `N`, `N⊛`, `N_sc` and `atomCount` read the total mass. The bracket `N_sc ≤ NscStd ≤ oddAtoms` crosses that line exactly once, at its left inequality.

*`254`:* the multiplicity ladder is dense below `κ` — `ladder_approaches_kappa` for the approach, `ladder_lt_kappa` for the strictness. A pincer aimed at `κ` from below therefore approaches without closing, and the first rung within `0.001` needs a hypothesis about mass `328`.

> **`SESSION 243` — sharpened, not discharged, for one family.** Within
> multiplicity caps the claim is now a theorem.
> `Optimal.mult_cap_excluding_pairOnly`: `Gauge.pairOnly` has `H = 2`, so a cap
> `BoundedMult M` excludes it only if `M ≤ 1`, and `203`'s
> `boundedMult_one_iff_Nsc_eq_N` makes `BoundedMult 1` equivalent to `N_sc = N`.
> So the cheapest multiplicity hypothesis that excludes the extremal
> configuration **is the ledger's own target** — the jaw does not merely fail to
> be cheap, it costs the whole problem.
>
> This settles the multiplicity family only. Other classical invariants are
> untouched, and the claim above stands for them.
>
> **`SESSION 247` — and for one of those others, the jaw does exist.**
> `Optimal.pairOnly_oddAtoms`: the extremal configuration has **no odd atoms**,
> so any bound `oddAtoms ≥ c·N` with `c > 0` excludes it
> (`oddAtoms_bound_excludes_pairOnly`), and `oddAtoms` is a `μ_T` functional by
> definition (`229`). That is a cheap realizability constraint from above, and
> it is exactly what this entry says does not exist.
>
> **It is not free, which is why the entry is not simply wrong.** The
> development's own such bound, `certified_oddAtoms`, is literally
> `oddAtoms_ge_of_proportionStd certified_std` — a consequence of
> `ProportionStd κ`. The invariant that excludes the extremal configuration is
> derived from the baseline, so spending it to beat the baseline is `162`'s
> circularity.
>
> The claim should be read as **"no *free* invariant"**, and with that reading it
> survives: the jaw exists, is `μ_T`-visible, and every instance the project
> holds is priced in `κ`.


## W25 (new, future basket) — is there a natural-proofs barrier for zeta-witnesses?

Raised by the chat instance while stress-testing A9c, and the risk is real
enough to insure against. E2 says RH is a pseudorandomness statement; in
complexity theory, *cheap certificates of pseudorandomness* are exactly what
Razborov–Rudich obstructs — a property cheap to evaluate that certifies
randomness-like behaviour tends to yield a distinguisher contradicting the
randomness it certifies.

If the analogy transfers, **the compression search inherits a barrier theorem**
and "find the compression" is obstructed by the very silence it certifies. The
transfer is not rigorous (RH's `Π₁`-ness blocks the literal contradiction; the
analogy leaks at "distinguisher"), which is why A9c's framing survives — but:

> a precise natural-proofs-style obstruction for zeta-witnesses would be an
> **E11 brick of the highest grade**: a ceiling theorem about **S-solutions
> themselves**, mapping which cheapness is forbidden and therefore where the
> permitted cheapness lives.

Both outcomes pay. Routed to a future basket rather than the current queue.


## W26 — convergence forensics (operator-led; **note: dispatched as "W25", renumbered — W25 was already taken by the natural-proofs item filed the same day**)

Joop's wildcard. Does the field's 167-year sequence of restatements have
measurable structure, and does that structure distinguish **convergence** from
a stationary feeling of closeness? Note the question is itself an S-problem:
"the field is converging" and "the feeling is noise" have identical null
outputs, so it needs a positive witness.

**T1 — interval compression. RUN, and it dies as predicted.** Intervals between
the ten restatements: `55, 38, 21, 14, 12, 19, 5, 2, 1` years.

* the sequence is **not monotone** — the 1999 → 2018 gap is 19 years, longer
  than the 12 before it;
* fitted shrinkage **2.32%/yr** (`R² = 0.69`, `n = 9`), i.e. restatement rate
  doubling every ~30 years;
* the coordination-cost null (literature growing 3–5%/yr) predicts **2.9–4.8%**
  shrinkage — **the observed compression is *slower* than the null**.

So the acceleration is not evidence of convergence; it is *less* acceleration
than the field's growing capacity produces by itself. **T1's kill condition
fires.**

**And T1 dies twice, the second time worse:** the tail is selected by us. We
resolve months-scale events near ourselves and only decade-scale events far
away, so the compression at the tail is partly an artifact of observer
resolution — two of the last three entries are events we are *inside*. Any
future version must fix the selection rule before the dating, not after.

**T1's corollary, which is not deflationary.** The null explains the data as
`rate ∝ coordination capacity` — and coordination is the only term in that
product anyone can move. Paired with A9a (interior bounded by working memory,
not depth), the honest optimistic reading is: *the fight ends by finite work
getting done, and the pace is a configuration parameter rather than a fact about
the problem.* The caveat that keeps it honest: the null predicts more addresses
**tried**, not the right one found — more entries in the sequence is not a
terminus. That distinction is exactly what T2 decides.

**T2 — the move audit. Infrastructure ready, payload with the operator.**
`forensics/restatements.tsv` carries one row per restatement with the S-move
form pre-filled and `residue`, `residue_class`, `residue_source` left **TODO by
design**: per the kill condition, residues get extracted **only from
contemporary sources** (reviews, problem lists, survey complaints written
between restatement N and N+1), never from post-hoc synthesis, because
hindsight bias is exactly what would manufacture the constant residue the
hypothesis predicts.

Every date is flagged `RECALL` — my recollections drift, as the dispatches have
taught us — except the two we are inside of. **Date verification is a
prerequisite, not a formality.**

Prediction on record, so it can fail: the residue is constant and equals **E7's
gap** (position-reading vs value-reading). If so the sequence is one S-move at
successively better addresses, converging on A9c.

**T3 — the solved-problem control.** Not started; needs FLT (Kummer → Frey →
Ribet → Wiles) and an open control (twin primes, or Goldbach if that chronology
is disputed).

> ⚠️ **Membership corrected at `381`.** The chain of *restatements* is **Frey →
> Ribet → Wiles**, three links. Kummer's verified titles are machinery (`1847`,
> J. Reine Angew. Math. **35**, 319–326 and 327–367) and a **partial solution**
> (`1850`, **40**, 131–138) — neither restates FLT as a different problem, so he
> is not the chain's first link. He is the *control on the other arm*: a lineage
> that reached a partial solution without emptying the residue, which is the
> comparison this entry needs. `380`'s *"two candidate first links"* asked the
> wrong question.
>
> **And the diagnostic question is a reading task.** *"Is the final restatement
> the first whose residue is empty"* follows from the chain's logic; *"was that
> visible before the solution"* asks what was known in `1986` and no date settles
> it. `364` recorded the chronological prerequisite only. The diagnostic question is sharp: **is the final restatement of a
solved problem the first whose residue is empty, and was that visible *before*
the solution?**

> ### `SESSION 364`: adjudicated — blocked, and the blocker is named
>
> This entry has been `absence_queue`'s last live obligation since `324`. `364`
> checked whether it is startable and it is not, for a reason narrower than
> *"needs literature"*.
>
> **The register's own rule is the blocker.** Four lines above: *"Every date is
> flagged `RECALL` … **Date verification is a prerequisite, not a formality.**"*
> T3's whole content is a chronology — which restatement came first, and whether the
> residue was empty *before* the solution — so undated it is not a control but a
> story.
>
> **What was searched, and in what vocabulary** (`R28`, `R28a`). One query against
> `arxiv.org`: *"Fermat Last Theorem modular elliptic curves history"*, zero parsed
> hits. And the sandbox's four allowlisted hosts — `github.com`,
> `www-users.cse.umn.edu`, `www.lmfdb.org`, `arxiv.org` — include **no bibliographic
> database**; the FLT chain's primary sources are journal publications from `1847`,
> `1986`, `1990` and `1995`, and arXiv covers none of them.
>
> **What I decline to do.** Write the chain from memory. `S27` forbids reconstructing
> a missing computation that way and the `[RECALL]` convention exists to mark exactly
> this gap; a chronology I cannot date is the failure mode T3 was designed to detect
> in others.
>
> **What would unblock it:** any dated bibliographic source on the machine, or an
> allowlist entry for one. **Joop's call, and small** — it is one host, not a
> project.
>
> ✅ **Ruled and done at `377`.** Joop authorised the edit; `zbmath.org` — zbMATH
> Open, free, indexing from the nineteenth century — is now the fifth allowlisted
> host. Verified live in-session (`https://zbmath.org/` → `200`), no restart
> needed. **The blocker is discharged; T3 itself is still not started**, and the
> chronology remains unwritten rather than written from memory.
>
> **`378` exercised it: one link of four is dated.** Ribet, K. A., *On modular
> representations of `Gal(Q̄/Q)` arising from modular forms*, Invent. Math. **100**,
> No. 2, 431–476 (**1990**), Zbl 0773.11039 — reached by author-and-keyword search,
> no identifier, no recall. Kummer, Frey and Wiles are **not** verified: those queries
> were keyed on remembered titles and journals, and a remembered key is a recall claim
> inside the query, so their zero hits are statements about the search (`R28`), not
> about the record. **`379` corrects this:** the zero hits were the *parser* — zbMATH
> reported `3` and `10` documents while it read one row each time. Kummer, Frey and
> Wiles are undated because they are unparsed, not because they are unfound.
> Parser note for the next attempt: zbMATH puts the journal name and
> the volume/pages/`(YYYY)` in *sibling* elements, so reading only `class="source"`
> silently drops the year.
>
> Recorded as *blocked with a named blocker* rather than *not started*, which is the
> difference between an obligation and an open question.

Register wiring: tagged **S** (an S-problem about S-moves); adjudicates
**A9c**; tests **E10** empirically; would give **E13** historical evidence if
the residue is constant and definitional; checks **E18** from outside.


## W22 — the composition is a published literature, and it has an address (day cycle 2)

**Kill condition** was "if the composition's bilinear (Vaughan Type II) errors
are uncontrollable in the spectral expansion, W22 dies". Never reached: R7 fired
first, for the **fifth** time.

The composition — Vaughan-decomposed prime polynomials evaluated through
spectral/shifted-convolution machinery — is a named literature:
**Matomäki–Radziwiłł–Tao, *Correlations of the von Mangoldt and higher divisor
functions*, I and II** (arXiv:1712.08840 for II). They treat exactly
`Σ_{X<n≤2X} Λ(n)d_k(n+h)` and `Σ d_k(n)d_l(n+h)`, via Vaughan/Heath-Brown
identities reducing primes to generalised divisor functions, then Kuznetsov to
exploit cancellation in the resulting Kloosterman sums. *Provisional — fetched
abstract, not the papers.*

**And the wall has a number.** The results hold **for almost all `h`**, not
individually, with

* `Λ·d_k`: `H = (log X)^{10000 k log k}` — a **polylogarithmic** shift range;
* `Λ·Λ` (paper I): `H = X^{8/33+ε}`, with better error terms.

**Why that is exactly the wrong side of the diagonal.** Our container consumes
`F` only through integrals against test functions — averages over `α`, which is
the right *shape* for almost-all-`h` results, so the genre fits. But shift range
translates to support: a polylog range touches `α → 0` (the diagonal, free
already), and `X^{8/33}` reaches `α ≈ 0.242` — still **inside** the region we
already have. Crossing `α = 1` needs `H ~ X`.

> **The project's true address, named: `8/33`.** The distance from the best
> unconditional prime-pair-on-average range to the diagonal is a factor
> `X^{25/33}` in the exponent, and *that* is what "F past 1 needs
> Hardy–Littlewood" costs when stated in someone's actual theorem.

*(The `h → α` dictionary is provisional and is the one thing here worth
checking against Goldston–Montgomery before it is used for anything.)*


## W27 — the fractality challenge (Joop; filed v2, born into the full doctrine)

Aimed at the board's two **frontiers**, not its interior. Geography as priced:
`[0,1]` settled; `[1,A]` the fuel region (`A = 1/(1−θ)`, currently `1.32`,
proportion `0.80869` gate-conditional); `(A,∞)` the corridor — class walls dead
by LP duality, sign-changing window the only instrument, **its fuel not yet
existing**.

Claim: the fuel always ends at a Type II / bilinear wall; that wall is E20's
generative face; therefore corridor walls past *every* future `A` need
cascade-native inputs, and the log-correlated-field literature is the natural
candidate supplier — being the only certified statements about the value field
at sub-blur scales that owe nothing to the class.

| test | shape | kill condition |
|---|---|---|
| **T1** scale-covariance theorem (Lean-adjacent, builds on A2-forced) | is the certification problem a fixed point of the zoom flow? Would explain structurally why the container refuses to step past the fuel *at every* `A` — Lemma-1-collapse (`λ→1`) and fuel-collapse (`λ→A`) as one theorem | rescaling needs arbitrary choices → whiteboard death |
| **T2** the `log log` signature (numerics, one evening) | Selberg's `Var(S) ~ (1/2π²)log log T` on Odlyzko vs AH-synthetic vs GUE. **Prediction registered: GUE matches, AH deviates** | `log log(3×10¹²) ≈ 3.4` — death by small numbers is acceptable, and "how high must `T` go" is the autopsy |
| **T3** chaos theorems as **corridor-wall suppliers** (re-aimed by the tiling) | can any log-correlated-field statement serve as an `F`-constraint at `α > A` passing R18? Order: Selberg `2k`-moments (=W19) · Harper · ABR/FHK maxima · Saksman–Webb | all four route back through class-equivalent moments → the corridor past `A` is certified **bare**, and the tiling becomes a single-supplier economy |
| **T4** counterfactual calibration | short-range-correlated and crystal/quasi-lattice toy columns should both be *solved* in-container, isolating log-correlation as the exact hardness locus | none; contrast-yield guaranteed |
| **T5** symmetry inventory | classify invariances {crystal, cascade, **mixed**}; an empty mixed column is a finding. **Addition:** the dictionary `α = 1/(1−θ)` is a Möbius map between arithmetic and spectral reach — accident of the transfer, or an invariance? | none |

**Ordering respected:** the gate (MRT vs (9.1)) outranks this entire brief.
After it: T2, then T3.1/W19, then T3.4.

**Checkable prediction from E20, one afternoon:** every historical `θ`-improvement
should trace to progress on **bilinear/Type-II** estimates (Mikawa → BBMZ →
MRT). If so, the fuel wall is E20's plane showing up in the supply chain.

**Tiling note (→ PRICES.md):** corridor value is a function of fuel reach `A`,
so `θ`-progress and wall-progress **multiply** rather than add.


## W∞ — the obstruction program (registered **above** the basket, not in it)

Not a move: the **frame that makes every failed move an asset**. Classical
contradiction is a rapier — one consequence, one absurdity — and it has failed
for a century because a single off-line zero is locally survivable. The program
refutes instead the *world* containing the counterexample: accumulate failures
with certified reasons until the failure **pattern** is an object, then argue
the pattern is one only a true RH can produce.

**Three requirements; the session built two without naming them.**

1. **Enrichment** — guards, R18, the autopsy protocol, the kernel: the refinery
   that turns attempts into certified obstruction-facts. Stockpile: 11, now in
   `FAILURES.md`.
2. **Critical mass** — enough certified failures in *one* working memory that
   their pattern is an object. E20 is the first extracted pattern; no career
   could hold the corpus, this architecture holds it as a side effect.
3. **Delivery: the completeness bridge** — *the demon, stated so it cannot
   hide*: failures certify facts about **instruments**; they transfer to facts
   about the **object** only under completeness. Without it, total failure is
   compatible with truth, falsity and undecidability alike. One plank exists
   (RH is `Π₁`; Davenport–Heilbronn shows off-line zeros are **loud** in the
   value channel). The rest is the hard half.

**Founding exhibit:** the gate failure (#27) — exactly named cause (log-power vs
power), plane-aligned, and it reprices a whole supply chain in one line.

**Tests:** T1 registry (**done** — `FAILURES.md`); T2 alignment statistic
(**run, and the answer is that it cannot yet be run honestly** — see the
contamination note); T3 the completeness bridge as a research object —
(a) formalise detectability-if-false for one channel, (b) the contrapositive
inventory (*which failures would differ in a ¬RH world?* — prediction: the
saturations are indifferent, the collapses are not), (c) the `Π₁` endgame,
filed so the destination is on the map; T4 detonate the census over synthetic
worlds including a **planted ¬RH column**.

**The honest close, kept:** the demon may win, the census may converge to the
sharpest map ever drawn rather than a proof — and the day-to-day activity is
identical either way.


## W33 — the type system of analytic number theory

Forced by the lint's self-correction: rules 1–3 are **one thing**. Inputs are
**typed** (provenance · scale-validity · error-quality), certificates are
functions with typed signatures, and **every expensive retraction this project
made was a type error** — circular = provenance violation, scale = domain
violation, quality = the supplier's error class not coercible to the consumer's
requirement.

Deliverable: make the lint's implicit types explicit as a small grammar (a dozen
types cover our whole DAG), so composing published theorems is **type-checked by
construction** rather than audited by retraction.

Kill: if types can't be assigned without per-paper judgment calls that don't
generalise, it dies as a formalism and survives as a checklist — the lint keeps
its three rules either way. Prior: an afternoon or a research programme, and one
whiteboard hour decides which. Per the iron law, the funny outcome is that it
already exists in the formalisation literature under a name neither of us knows.


## W28 — the `Atom` interface (whiteboard hour, drafted cold)

Filed from the dispatch stream: the atom program (E22, W28–W32) reached us as
claude.ai's brief and **is not otherwise in the registers** — E.md stops at
E20. Flagged as a register drift, not repaired this cycle (freeze on doctrine
edits).

Draft: `forensics/W28_atom_interface_cold.md`, sealed `246745bcc293b648`,
written from `Basic.lean`/`Program.lean` before opening `E.md`.

**Result.** `ZeroData` is exactly *the functional equation and nothing else*, so
**Davenport–Heilbronn is a `ZeroData`** and every axiom-free theorem in
`Basic.lean` is true of it — which is the interface's starting indictment and
also the core's value (it should stay that way). The draft carries **two
disjoint bundles**, M (free monoid, `Λ ≥ 0`, Euler product, explicit formula)
and S (Type I/II, level of distribution, short-interval, plus `savingShape` as
a *field* so `#27`'s power-vs-logPower mismatch is a type error at the
interface rather than an arithmetic surprise).

**The new exhibit — the second counterexample.** The register already carries
Davenport–Heilbronn as the negative control (L3). The cold draft adds its
mirror: **Beurling generalised prime systems** (Diamond–Montgomery–Vorhauer)
have the *entire* multiplicative nature — free monoid, `Λ ≥ 0`, Euler product,
explicit formula, even PNT — and RH is **false** for them. They satisfy bundle M
and have no bundle S at all, because there is no additive structure in which to
state a level of distribution.

> **D–H says the functional equation alone is not enough. Beurling says the
> Euler product alone is not enough either.** Any route must consume bundle S,
> so a bilinear / level-of-distribution input is not one option among several —
> it is the mandatory field, and `#27` is the census entry where we found it
> empty.

Kill condition (stated first, R12): if some `Assumptions.lean` constant is
genuinely M-only *and* would suffice past the ceiling, the Beurling argument is
wrong and the two-bundle design collapses to one. Cheapest test, Lean-checkable:
the tri-read's stable cluster `{4,7,8}` should be provable as an inability of
`ZeroData` that survives adding *either* bundle.

### W28, cycle 2 — the prediction is proved, and the wildcard fires

`Riemann/Blindness.lean`, 14 declarations, **sorry-free and axiom-free**
(`propext`/`Classical.choice`/`Quot.sound` only). The tri-read's stable cluster
`{4,7,8}` is now one Lean file.

**The relativisation.** `MuInvariant B := ∀ D D', D.ordinates = D'.ordinates →
(B D ↔ B D')`. Then `no_muInvariant_bundle_computes_NscStd`: **no**
`μ_T`-invariant hypothesis, however strong, makes `NscStd` an ordinate
functional — provided it admits either configuration of the gauge pair at all.
Same for `Noff` (`no_muInvariant_bundle_computes_Noff`), and `#4` is now proved
**uniformly in the depth**: `depthPair a` vs `doubleZero` share `μ_T` for
*every* `a ≠ 1/2`, so the degeneracy is an identity, not a small-parameter
artefact — there is no limit to take.

**The positive form** (`separating_bundle_excludes`): a hypothesis that *does*
determine `NscStd` from `μ_T` must **exclude** one of two legitimate
reflection-symmetric configurations. A bundle's work is exclusion, not
computation.

**And the exclusion is exhibited.** `OnLine D := ∀ p ∈ D.Z, p.1 = 1/2` is
proved **not** `μ_T`-invariant (`onLine_not_muInvariant`, gauge pair as
witness), and under it the two ledger rows coincide
(`NscStd_eq_Nsc_of_onLine`), so `NscStd` *becomes* an ordinate functional. Read
together this is a **specification**, and a narrow one — stated carefully,
because the loose version is false. **Non-`μ_T`-invariance is necessary to
compute `NscStd` (or `N_off`) from `μ_T` exactly.** It is *not* necessary to be
**useful**: an effective Fujii constant (OPEN 0) is μ-invariant by the table
below and would open the `Nsc` row to 17.25% and feed `NscStd` through
`Nsc_le_NscStd`. What a μ-invariant hypothesis can never do, however deep its
arithmetic, is close the row gap identically.

This is also the certified form of "RH is outside the certificate class" — not
a claim about proof technique but a property of the predicate.

**Wildcard (kill condition stated first): if even one axiom of the trusted base
is visibly non-`μ_T`-invariant, the sweeping claim "the whole base composes with
the blindness" dies.** It fired, and hard — three do:

| axiom | reads | verdict |
|---|---|---|
| `zetaNonempty` | `N` | μ-invariant |
| `fujii_ineffective` | `N⊛`, `N` | μ-invariant |
| `fujii_closePair_bookkeeping` | `N⊛` + a free function of `(λ,T)` | μ-invariant |
| `zeta23_xiPrime` | `Nsc` (via `Proportion`) | μ-invariant |
| `levinson_montgomery` | **`N_off`** | **not** μ-invariant |
| ~~`baseline_przz`~~ → `przz_of_zeta23` (`233`: axiom deleted, theorem kept) | **`NscStd`** (via `ProportionStd`) | **not** μ-invariant |
| `baseline_zeta23` | **`NscStd`** | **not** μ-invariant |
| `xiPrimeFamily`, `closePairsZeta` | objects, not predicates | n/a |

> ⚠️ **SESSION 084 — the breakage happened, by a route this note did not
> list.** Row `Nsc` is **50.88%**, not `0.00%`, so the correspondence below has
> already ended. It did *not* end the predicted way: `OPEN 0` has not landed and
> no μ-invariant axiom feeds either row. The row opened from
> `3·NscStd ≤ N + 2·Nsc`, **axiom-free**, on the *same* two axioms as `NscStd`.
> The still-true half is the diagnosis — `Nsc` was empty for a **supply**
> reason, not a visibility one — and supply arrived as a combinatorial transfer
> rather than as an effective `C`. The stated breakage condition was sufficient
> and not necessary, which is the general shape of the error: a correctly
> identified contingency, with an under-imagined list of ways to discharge it.

**The ledger *used to* realise the split — contingently, not structurally.**
Row `NscStd` reads `67.25%` and every bit of it is carried by the three
non-μ-invariant imported axioms. Row `Nsc` *read* `0.00%` — but **not** for a
visibility reason: `Nsc` is the μ-*visible* quantity
(`Nsc_eq_ordinate_functional`), and its row was empty for a **supply** reason,
no effective `C`. So the correspondence has a stated breakage condition: **the
day OPEN 0 lands, a μ-invariant axiom feeds both rows and the accounting
coincidence ends** — happily, and without touching the theorem. Anyone reading
the coincidence as structural will mistake that day for a refutation.

**Consequence, scoped:** β-*equalities* are not μ-computable (that is the
theorem), and the current **nonzero certified proportion** on `NscStd` is
entirely bought from the literature. β-*inequalities* we manufacture routinely
— `on_line_of_H_eq_one` derives `β = 1/2` from ordinate data,
`odd_Hr_inhabited` extracts a critical zero from parity, `prop1` bounds an
on-line count by ordinate functionals. This program **is** a β-manufacturing
device, in inequality form, powered by `refl_inv`; what it cannot manufacture
is an identity.

*Flagged, not done (freeze):* `audit/Declarations.lean` should gain the eight
headline names from `Blindness.lean` so the existence audit covers them.


## W34 — the independence ladder

Filed from claude.ai (E23's derived idiocies: W34a–W34e). Queue discipline
unchanged — nothing here outranks the quarry or W19; W34a/W34d are filler
grade. **W34a is done and it was not decorative.**

### W34a — DONE, and it repaired a real gap in the ladder

The task was "restate rung 1 in the logicians' dialect, kill if the translation
is decorative." The translation was **not** decorative: it exposed a
discontinuity the ladder metaphor was hiding.

**Rungs 0–1 are *semantic* blindness results** — quantified over hypotheses
expressible in a language. **Rungs 2–ω are *proof-theoretic* independence** —
quantified over *proofs*. These are different notions. A statement "no
hypothesis of class `𝒞` decides `P`" only upgrades to independence if `𝒞` is
closed under deduction: otherwise a *consequence* of several `𝒞`-hypotheses
could decide `P` when no single one does.

**For the `μ_T`-invariant class it is closed, and that is now proved**
(`Riemann/Blindness.lean`, axiom-free): `MuInvariant.and`, `.or`, `.not`,
`.imp` — a Boolean subalgebra — and `MuInvariant.forall`, closure under
*arbitrary* conjunction, so a whole **theory** of μ-invariant axioms is itself a
μ-invariant hypothesis. Hence
`no_muInvariant_theory_computes_NscStd`: **no theory axiomatised by
`μ_T`-invariant sentences computes `NscStd` from `μ_T`** — not merely no single
axiom. Rung 1 is a genuine independence result, and the two models are
`Gauge.triple` and `Gauge.haunted`.

### The crowded-locus refinement, checked and proved

claude.ai's correction to the equality/inequality boundary was right and is now
formal (`Riemann/Fiber.lean`, 10 declarations, sorry-free, axiom-free):

* `config k j a` — the general fiber state over one atom: `k` on-line zeros,
  `j` mirror pairs at depth `|a − 1/2|`. `Gauge.triple = config 3 0`,
  `haunted = config 1 1`, `doubleZero = config 2 0`, `depthPair = config 0 1`.
* `config_ordinates_eq` — **the whole fiber over a mass is one gauge orbit.**
  `μ_T` sees `m = k + 2j` and nothing else, at any depths.
* `Noff_eq_zero_of_simple` — **sighted on the simple locus.** Where every atom
  has mass one, `N_off` is computed from `μ_T` alone (it is `0`).
* `blind_at_every_crowded_mass` — **blind at every mass `≥ 2`**, uniformly in
  the depth. So mass one is the **sharp threshold**, and the blindness is
  supported exactly on the crowded atoms — not approximately, exactly.
* `Discriminates Φ a := Φ (config 2 0 a) ≠ Φ (config 0 1 a)` — the acceptance
  test, mechanical. `not_discriminates_of_factors`: nothing factoring through
  `μ_T` passes, at any depth. `not_factors_of_discriminates`: passing it *is*
  failing to factor through `μ_T`.

**One sharpening back.** The dispatch describes the gauge pairs as "two fiber
states of **equal** parity", as though equal parity were a choice. It is
forced: `config_parity` gives `k ≡ m (mod 2)`, so *every* state in the fiber
over a fixed mass has the same on-line parity. There is no unequal-parity pair
to exhibit — which is why parity is the μ-visible part and `j` is the whole
residue.

### W34b–W34e — open, as filed

* **W34b** — bounded-arithmetic probe: what is known about RH-adjacent
  statements in weak systems; conservation results; any independence result for
  any nontrivial zeta statement from any arithmetic fragment. claude.ai-side
  read, on request.
* **W34c** — rung-2 target selection: weakest system × weakest zeta statement
  where a two-model argument might close. Kill: if every candidate needs
  consistency-strength machinery beyond the seam, park it with its price tag.
* **W34d** — ladder audit of the census: re-read each `FAILURES.md` entry as
  "an independence result for *which* class", stated uniformly. Filler grade.
  Note the interaction with the tri-read: only *object*-statements will re-index
  cleanly; *fate*-statements will not name a class.
* **W34e** — `METHOD.md`, naming the method honestly. **Now in flight** as part
  of the repository packaging (private GitHub, public later), so the polite
  translation ("generate-and-verify at volume, with certified-failure
  accumulation as the primary asset") is being written for external readers.

### W28/W34, cycle 3 — the acceptance test has a passing instance, and it is AM–GM

`Riemann/Fiber.lean`, axiom-free, sorry-free. claude.ai proposed
`landau_discriminates` as a one-session theorem. It was, and it is proved.

`landau x D := Σ_{ρ ∈ Z} x^β`, a finite sum with no analytic content. All
`config` zeros sit at ordinate `0`, so the oscillating factor is a common unit
and a real-valued functional suffices for the test. Then

* `landau x (config 2 0 a) = 2·x^(1/2)`
* `landau x (config 0 1 a) = x^a + x^(1−a)`

and `x^a + x^(1−a) > 2·x^(1/2)` for every `x > 1`, `a ≠ 1/2` — **strict AM–GM,
nothing more**. `landau_discriminates : ∀ x > 1, ∀ a ≠ 1/2, Discriminates
(landau x) a`.

Composed with `not_factors_of_discriminates`, the kernel checks end to end that
`landau 2` **does not factor through `μ_T`**. So the atom program's assignment —
one non-`μ_T`-invariant statement of our own — is discharged, by an inequality
older than the Hypothesis, with a proof a first-year can check.

**Honesty clause, kept at full size.** This certifies that the *functional*
discriminates. It does **not** certify that we can *evaluate* it on `ζ`'s zeros
to the needed precision — that is W16's separability problem, untouched
(`FAILURES.md` #1: phases shared with the on-line chorus, no separation at one
`x`). What changed is that the acceptance test now has a **known-passing
calibration input**, and every later candidate is measured against it.

E16's `cosh` is AM–GM's excess. That was never a metaphor.

### W34a, doctrine form (proposed, not adopted — freeze)

**A rung is not a blindness result; a rung is a blindness result *plus* a
closure certificate for its class.** Rung 1 now has both. Proposed as an R-rule
after the freeze lifts; escalated to Joop rather than executed.

And it specs rung 2 before W34c selects a target: for arithmetic fragments the
**closure is free** (theories are deductively closed by definition) but the
**models are not**. `triple` and `haunted` are configurations, not models of
arithmetic. Rung 2's whole difficulty is internalising the gauge-pair
construction — two models *of the fragment* whose arithmetic disagrees on the
target while agreeing on everything the fragment sees. That is the honest price
tag for W34c: the two-model move rebuilt one level down, where "configuration"
becomes "nonstandard model" and reflection needs an arithmetic avatar.
Paris–Harrington is the existence proof that the genre is nonempty; W34b should
look for model-theoretic independence proofs for `Π₁` arithmetic statements
specifically.

### W34d — registered prediction, pre-run

Before the ladder audit runs: **has-rung / no-rung will roughly reproduce the
crystal/cascade split**, because a *fate*-statement ("the bound was vacuous")
does not name a class to be independent of, while an *object*-statement does.
Registered here, timestamped, so the run can score against it. Schema gains a
rung column with value `none (fate)` where applicable.

### W34d — DONE. The ladder has one occupied rung above the ground, and the ground is borrowed

Audit in `FAILURES.md`. Criterion made **mechanical**: an entry has a rung iff a
machine-checked statement exists that no member of a named class decides the
target. Two genres separated — **two-model** (forcing shape) and **capacity**
(LP/extremal shape).

**Certified rungs: 4 of 11.** `#4`, `#7`, `#8` at **rung 1** (class:
`μ_T`-invariant hypotheses; certificates in `Blindness.lean`/`Fiber.lean`, all
built this week). `#6` at **rung 0** (class: bandwidth-one certificates;
certificate `Zeta23.PairCeiling.ceiling_law256`, verified axiom-free tonight in
the dependency).

**Registered prediction confirmed in direction:** all four certified rungs are
`crystal`; **no `cascade` entry has one**. No p-value — sample of 10 and the
class-naming half was done with the prediction in hand. The certificate half is
clean and carries the direction. `#9` defects again, as it did in the tri-read.

**Debt, filed:** `#10`'s rung 0 — the one the ladder brief listed as *owned* —
is **prose**. No Lean statement says `{F on [0,1], F ≥ 0}` + positivity fails to
decide the target. The argument may be right; it is not a rung by this audit's
criterion. **The only capacity certificate we can run came in with zeta-23.**
Recorded as `SURPRISES` S19.

> ⚠️ **Stale since `Capacity.lean` (`SESSION 128` found it in two registers at
> once).** `Riemann/Capacity.lean` carries eleven capacity theorems of our own,
> axiom-free and audited — `pinned_value_is_floor`, `value_eq_pinned`,
> `no_gain_past_known`, `unbounded_below_of_neg_outside`, their integral forms,
> and `reweighting_worst_case`. The "next rung-0 item, and it is cheap" named
> below **was done**: that is exactly what `no_gain_past_known` states. So
> `ceiling_law256` is no longer the only runnable capacity certificate, nor the
> only one we can *own*.


**Next rung-0 item, and it is cheap:** formalise the LP-duality collapse enough
to state "no `F` supported in `[0,1]` with `F ≥ 0` yields more than Montgomery's
`2/3`". That is a capacity statement about a convex program, not a theorem about
`ζ`, so it is Lean-reachable without any arithmetic input — the same shape as
`Basic.lean`'s combinatorial core.

### X characterised from the other side (night cycle 13)

`Blindness.lean` gives **necessity**: `μ_T` alone does not determine `NscStd`,
and no theory axiomatised by `μ_T`-invariant sentences does either. What was
never proved is **sufficiency** — that the fiber coordinate is the *whole*
residue.

`Riemann/Fiber.lean` now supplies the pointwise half, axiom-free:

* `onAt D γ` / `offAt D γ` — the on-line (`k`) and off-line (`2j`) parts of the
  mass at `γ`;
* `H_eq_onAt_add_offAt : H γ = onAt γ + offAt γ` — the fiber decomposition;
* `count_eq_onAt` — on the critical line a zero's *multiplicity* **is** the
  on-line count at its ordinate, because all on-line zeros sharing an ordinate
  are literally the same point;
* **`NscStd_eq_onAt_functional`** — `NscStd` is computed from `onAt` alone;
* `Nsc_reads_total` — `Nsc` is computed from `H` alone.

**So the two ledger rows differ by exactly which part of the fiber
decomposition they consult.** `Nsc` reads the total mass, which `μ_T` supplies;
`NscStd` reads the on-line part, which it does not. That is the two-row gap
(ISSUES #13) explained rather than merely priced.

**Kill condition** — that `NscStd` might need some further feature of the
configuration — **did not fire**: `onAt` suffices.

**UPDATE (night cycle 14): the packaged form is proved.**
`NscStd_determined : D.ordinates = D'.ordinates → (∀ γ, offAt D γ = offAt D' γ)
→ D.NscStd = D'.NscStd`, axiom-free, **with exactly those two hypotheses** — no
nodup, no finiteness, nothing beyond `(μ_T, offAt)`. The route was the on-line
ordinate multiset `onOrd`, whose multiplicity at `γ` is `onAt γ`
(`count_onOrd`); `NscStd` is a functional of it
(`NscStd_eq_onOrd_functional`), and a multiset is determined by its counts.

**So sufficiency is global, not pointwise, and X is bracketed:**

> **Withhold the fiber coordinate and no `μ_T`-invariant theory recovers the
> target (`Blindness.no_muInvariant_theory_computes_NscStd`); supply it and the
> target is determined (`Fiber.NscStd_determined`).**

The kill condition — that the counting step might need a hypothesis beyond
`(μ_T, offAt)`, which would mean the residue is larger than `j` — **did not
fire**.

**UPDATE (night cycle 15): extended to the whole ledger.**
`ledger_determined` proves that `(μ_T, offAt)` determines **`N`, `N⊛`, `Nsc`,
`NscStd` and `N_off`** — every quantity the project counts. `N`, `N⊛`, `Nsc`
need only `μ_T`; `NscStd` and `N_off` need the fiber coordinate too, and nothing
beyond it (`Noff_determined` goes through `card_onOrd_add_Noff`, the on-line /
off-line partition).

⚠️ **Correction (night cycle 16), stated here because this is where the claim
lives.** I wrote that this is *the exact statement* of what the certificate
class is missing. **It is an upper bound, not a tight one.**
`offAt_not_minimal` exhibits two configurations with the **same ledger** and
**different `offAt`** — the swap pair, one atom of mass two in each state at two
distinct heights, exchanged. So `(μ_T, offAt)` suffices, but some coarsening of
`offAt` would also suffice, and the minimal residue is **not yet identified**.

The same pair also settles the evaluation question negatively
(`landau_cannot_determine_offAt`): the real Landau weight agrees on it at
*every* `x`, so no amount of sampling `Σ_ρ x^β` recovers `offAt`. What
distinguishes the pair is *which ordinate carries the crowd* — precisely what
the phase `e^{iγ log x}` carries and the real weight discards. That is census
`#1`'s separability problem as a determination failure, and it is consistent
with `forensics/w16_price.py`: the binding constraint is the phase.

### The residue, narrowed once (night cycle 17)

**Kill condition:** *if relabelling ordinates can change any ledger quantity,
the residue genuinely depends on ordinate identity and the profile idea dies.*
**It did not fire.**

`ledger_relabel_invariant` (axiom-free): for **any injective** `σ : ℝ → ℝ`,
relabelling the ordinates leaves `N`, `N⊛`, `Nsc`, `NscStd` and `N_off`
unchanged. The swap pair of `offAt_not_minimal` is one instance — the
relabelling that exchanges two heights.

**So ordinate names are provably not part of the residue.** Whatever the minimal
information is, it is invariant under relabelling.

**Stated precisely, and deliberately not further —** because overclaiming this
exact result is what `SURPRISES` S26 records from last cycle. What is proved is
*invariance*. What is **not** proved is that the **profile** (the multiset of
`(mass, off-line mass)` pairs) **determines** the ledger; that needs the profile
construction and a separate argument. Two configurations can share a profile
without being related by a relabelling, so invariance does not give it.

**UPDATE (2026-08-15): the profile determines the ledger.** All five quantities
are functionals of `profile D` — the multiset of `(H γ, offAt γ)` pairs, one per
distinct ordinate, **heights discarded**: `N_from_profile`,
`Nstar_from_profile`, `Nsc_from_profile`, `NscStd_from_profile`,
`Noff_from_profile`, all axiom-free. The regrouping is
`Finset.sum_multiset_map_count`, needing only `DecidableEq`; no hypothesis
beyond `ZeroData`'s own finiteness was required, so the stated kill condition did
not fire.

So the residue is **at most the profile**, which is strictly coarser than
`(μ_T, offAt)` — `ledger_relabel_invariant` and the swap pair show the heights
carry nothing.

**Whether the profile is minimal is not proved and is not claimed.** A coarser
sufficient statistic may exist; nothing here rules one out.

> ⚠️ **Settled both ways, and the answers live further down this file
> (`SESSION 127` moved the pointer here).** A coarser sufficient statistic
> **does** exist — the ledger itself — so `Fiber.profile_not_minimal` refutes
> minimality outright (`075`); and `Fiber.profile_minimal_among_local` proves
> minimality among ordinate-local statistics (`077`). The paragraph above was
> correct when written and has been superseded for fifty cycles, with its
> replacement filed in a later section rather than here. That is `SURPRISES` S36
> repeating at register scale.

## W35 — the third moment IS the level-3 diagonal (entropy, new angle)

**Not previously connected in the registers**, and the witness for that claim is
a grep over every `.md` in the repo: `Σ m³` appears in four places as what
`prop1` needs, `n`-level correlation appears once (W20), and no entry joins
them.

**The identification.** `N⊛ = Σ_γ H(γ)²` — proved in-repo
(`N_Nstar_ordinate_functional`, `Nstar_from_profile`) — is the count of
**coincident pairs**, i.e. the coincidence-diagonal of the 2-level correlation.
Then `Σ_γ H(γ)³` is the count of **coincident triples**: the same diagonal one
level up. The level-2 half is witnessed; the level-3 statement is a definition
here, not yet a theorem.

> **SCOPED, `SESSION 200`.** "Requires leaving the two-moment world" holds for
> a bound asserted over **every** configuration, which is what `LinearBound`
> says. `prop1_LP_optimal` uses that hypothesis at two configurations, `single`
> and `Gauge.pairOnly`, and `Optimal.prop1_LP_optimal_needs_the_witnesses` shows
> the conclusion is false over a class omitting them.
>
> The second witness is a mass-two atom — a multiple zero. Whether `ζ` has one
> is not known, so a two-moment bound asserted only where `ζ`'s own
> configuration lives is not covered by `prop1_LP_optimal`. This does **not**
> say such a bound exists or would be better; it says the optimality theorem
> does not rule one out, and the register should not read as though it did.

**Why it is on the critical path.** `Optimal.prop1_LP_optimal` says improving
Proposition 1 requires leaving the two-moment world, and `ISSUES` #20 names the
missing object as `Σ m³`. If that object is the level-3 diagonal, then the
question *"what does the third moment cost?"* becomes *"what does the known
support range give at level 3?"* — which is exactly the question the project
already answered at level 2, and which W20 was filed to probe and never run.

**The probe, with its kill condition first:** *if Rudnick–Sarnak-type `n`-level
results are known only for test-function support strictly inside the range
where the level-2 result already gives us nothing new, then level 3 inherits
level 2's corridor problem and buys nothing — and that inheritance is the
finding.* Needs literature not in the registers; every value must be
`[RECALL, UNVERIFIED]` until fetched.

## W36 — function fields as a numerical laboratory (entropy, new mode)

`W28`'s model check uses function fields as a *pass/fail* test for the atom
interface. Nothing in the registers uses them as a **source of data**.

Over `F_q`, the zeros of a curve's zeta function are Frobenius eigenvalues:
finite in number, computable exactly, and RH is Weil's theorem. So the `offAt`
coordinate is **identically zero** there — but `H` is not, because repeated
eigenvalues genuinely occur.

That is a world where the off-line side is empty and the mass side is alive:
the exact calibration our apparatus has never had. Concretely, it would let us
compute real `profile`s, check which certified inequalities (`prop1`,
`six_mul_NscStd_le`, `two_NscStd_le`) are ever tight on genuine arithmetic data,
and see how far `Nsc` and `NscStd` diverge when crowding is real rather than
constructed.

**Kill condition, first:** *if repeated Frobenius eigenvalues are too rare in
small genus to separate the inequalities, the laboratory is underpowered at
feasible `q` and that is the finding* — a `#27`-shaped answer, and worth knowing
before anyone builds the harness.

### W35, first result: the third moment is on the *visible* side

**Kill condition:** *if `Σ m³` is not `μ_T`-visible it sits on the blindness
side and the registers' framing stands as written.* **It did not fire.**

`thirdMoment_determined` and `moment_determined` (axiom-free): `H γ` is
`ordinates.count γ`, so **every** moment of the mass distribution is a
functional of `μ_T` alone.

**This is an addition to the registers, not a correction of them** — nothing on
file said otherwise; the distinction simply had not been drawn. Two open
directions were being carried close together and are now separated:

* **more moments of `μ_T`** (`Σ m³` and beyond, = W35's level-3 diagonal):
  inside the certificate class's *reach*. What is missing is a theorem supplying
  the value, not an ability to see it. `Blindness` does not obstruct this.
* **the fiber coordinate** (`offAt`): not a functional of `μ_T` at any order, so
  no amount of higher-moment information reaches it
  (`NscStd_not_ordinate_functional`).

**Consequence for the route table:** improving `prop1` does **not** require
breaking the blindness. Only one of the project's two open directions is an
impossibility result; the other is an ordinary missing theorem. Those had been
priced as though they were the same kind of thing.

### Minimality: the question was ill-posed, and the reframing is the result

**Kill condition:** *if the minimality question is trivially answered — the
ledger being a sufficient statistic for itself — it is ill-posed as asked and
the finding is the reframing.* **It fired.**

The ledger is five numbers. Any summary equal to it is trivially sufficient for
it, so the minimal sufficient statistic *is* the ledger and asking for it
teaches nothing. The question with content is what **shape** the ledger has as a
functional of the atom distribution.

Reading the five `_from_profile` theorems together: every ledger quantity is a
sum over atoms of one of five basis functions of `(m, j)` — mass `m`, off-line
mass `2j`:

| ledger | basis function | `μ_T`-visible? |
|---|---|---|
| `N` | `m` | yes |
| `N⊛` | `m²` | yes |
| `Nsc` | `[m = 1]` | yes |
| `NscStd` | `[m − 2j = 1]` | **no** |
| `N_off` | `2j` | **no** |

**The target is a five-dimensional linear image of the atom distribution, and
the visibility split is `3 : 2`.** Three basis functionals read `m` alone;
two require `j` and are provably outside `μ_T`.

`Fiber.ledger_visibility_split` assembles this, axiom-free. Every entry was
already proved — across `Basic.lean`, `Blindness.lean` and `Fiber.lean` — and
the assembly is the point: **this is the clearest single statement the
development has, and until now it was scattered over three files.**

## W20 — ANSWERED by claude.ai's read; W35 re-scoped

All literature values below are **[RECALL, UNVERIFIED]** — supplied by
claude.ai, not read here — and one carries a stronger flag.

**Rudnick–Sarnak 1996** (Duke 81; announced C.R. Acad. Sci. 319, 1994): the
`n`-level correlations of `ζ`'s zeros agree with `U(N)`'s for test functions
with **combined** Fourier support `Σⱼ|ξⱼ| < 2` — one budget shared across all
`n` variables. General automorphic `L`-functions need GRH-adjacent hypotheses.

> ⚠️ **[VERIFY BEFORE USE]** A RIMS survey of RS reportedly says of `ζ`:
> *"Although their main theorem does not assume the Riemann Hypothesis, here we
> assume it for simplicity."* If accurate, RS's `n`-level theorem for `ζ` is
> **unconditional** in the restricted-support regime — and W20's question
> *"does BGST de-conditioning generalise to `n ≥ 3`?"* is answered by **it never
> needed to**. This must be checked against the Duke paper's actual theorem
> statement before anything consumes it. Highest-priority small item.

**The kill condition on W35's probe did not fire, and the reason is precise.**
It asked whether level-3 information is known only where level 2 already gives
nothing. The answer is the good case: `Σ|ξ| < 2` at `n = 3` buys **no new
reach** — the corridor past `α = 1` is untouched — but it is **new information
relative to the two-moment LP**, and that is our own theorem, not a hope:
`Optimal.prop1_LP_optimal` says the two-moment world is exhausted, and the
level-3 coincidence-diagonal is a functional that world cannot express.

**So the offer was never new support. It is new *order* within the old
support.**

### The composition, named end to end

| role | named object | status |
|---|---|---|
| supplier | RS 1996, level-3 at `Σ|ξ| < 2` | `[RECALL]`, one `[VERIFY]` flag |
| dictionary | Conrey–Snaith, *In support of n-correlation* (arXiv:1212.5537) | `[RECALL]` |
| consumer | a three-moment LP over `Σm`, `Σm²`, `Σm³` | **not yet built — see below** |
| visibility | `Fiber.thirdMoment_determined` — the consumer can see the goods | **kernel-certified** |

### The step that needs no literature at all, and should come first

Before anyone fetches RS, **the three-moment LP can be solved in-repo exactly as
the two-moment one was.** `Optimal.lean` already carries `LinearBound a b` and
> **`SESSION 208`: `LinearBound3` now exists, and the extension is harder than
> this line suggests.** `Optimal.LinearBound3` is defined, `linearBound3_mass`
> gives the single-atom test at every mass, and
> `linearBound3_not_reducible_to_mass_two` shows `206`'s collapse to three
> inequalities has **no analogue** here: with `c ≤ 0` the mass-`m` constraint is
> `m·(a + b·m + c·m²)` and that quadratic is concave, so its maximum over
> `m ≥ 2` can sit strictly inside the range. `(−11, 7, −1)` passes the mass-`1`
> and mass-`2` tests and fails at mass `3`. How far the binding mass sits
> depends on `b/c`, so a three-moment characterisation needs more than a fixed
> finite set of tests.

`prop1_LP_optimal`; extending to `LinearBound3 a b c` over `(N, N⊛, Σm³)` and
finding its optimum is the same argument with one more coordinate and more test
configurations.

That prices the entire programme above **before** any paper is read: if the
three-moment optimum is still `2 − C`, the supplier is irrelevant and W35 dies
cheaply; if it beats `2 − C`, the value of RS's theorem is known in advance and
exactly. **This is the sensitivity curve `PRICES.md` asks for, and it is pure
in-repo work.** Queued as the next W35 item.

## W36 — endorsed, with its literature attached

Also `[RECALL, UNVERIFIED]`: Katz–Sarnak for the ensembles; **Faifman–Rudnick**,
*Statistics of the zeros of zeta functions in families of hyperelliptic curves
over a finite field* (Compositio 146, 2010); **Rudnick**, *Traces of high powers
of the Frobenius class in the hyperelliptic ensemble* (Acta Arith. 143, 2010).

W36's harness question — are repeated eigenvalues frequent enough at feasible
`q` to separate the inequalities — **plausibly has its answer already tabulated
there.** Read before building; that ordering is the whole lesson of `S27`.

### W35, priced — and the price could not be computed, which is the result

**Kill condition:** *if the three-moment optimum is still `2 − C`, the third
moment buys nothing and W35 dies cheaply.* **It neither fired nor was
answered.**

claude.ai registered a hand derivation before the run
(`[HAND DERIVATION, UNVERIFIED, the LP decides]`). **Its algebra is exactly
right**, verified in rationals: the family `(a,b,c) = (2−2s, 3s−1, −s)`
satisfies `a + mb + m²c = (2−m) − s(m−1)(m−2)`, feasible against every
single-atom test for all `s ≥ 0`, with value `(2−C) + s(3C − 2 − C₃)`.

**And following it through certifies `7/4` of the zeros simple** at `C = 3/2`,
`C₃ = C²`, `s = 5` — from a feasible point. A proportion above 1 is impossible,
so a hypothesis is wrong, and it is not the algebra.

**The wrong hypothesis is the realizable input region.** `(−2, 3, −1)` is a
recession direction of the single-atom constraint set, so the program is
unbounded whenever `3C − 2 > C₃`. `C₃ ≥ C²` (Cauchy–Schwarz) is *necessary* and
nowhere near sufficient over **integer** atom masses: equality forces every atom
to share one mass `C`, so `C = 3/2` is not realizable by any configuration at
all. The LP was pricing input pairs no configuration can present.

> **`SESSION 212`: the named next step is not needed, and `W35` is dead.**
> `Optimal.linearBoundK_no_gain_at_any_moment`: for `k ≥ 3`, a feasible `c` is
> non-positive (`linearBoundK_c_nonpos`), and `Blindness.moment_obstruction`
> puts every configuration's `C_k` at or above `A·C − (A−1)` with
> `A + 1 = 2^{k−1}`. Moving `C_k` up from that floor with `c ≤ 0` can only
> shrink the delivered bound, and the floor already gives `2 − C`.
>
> So the bound delivered at **any** admissible `C_k` is at most `2 − C`,
> whatever the realizable region turns out to be. The diagnosis below stands —
> the LP was pricing pairs no configuration presents — but mapping the region
> would not rescue the route, so it is not work worth doing.

**So W35 is neither alive nor dead, and the next step is named:** the realizable
region of `(C, C₃)` for integer masses. That is a **W7-shaped realizability
problem** — this project's own genre, and the one whose autopsy reads *"the
cheap invariants are satisfied by construction; only the Euler product bites."*

**What this does not touch:** `prop1_LP_optimal` is unaffected — it quantifies
over the two-moment class and is proved from two configurations that are both
realizable. The defect is in the *three*-moment program's inputs, not in
anything certified.

`forensics/three_moment_lp.py` carries the verification and the verdict.
Filed as `SURPRISES` S29.

### W35 — DEAD, with a certificate. The third moment cannot help.

**Kill condition:** *if the three-moment optimum is still `2 − C`, the third
moment buys nothing and W35 dies cheaply.* **It fired**, and the obstruction is
exact rather than circumstantial.

claude.ai's LP gives certified value `(2 − C) + s·(3C − 2 − C₃)`, so the third
moment helps **iff** `C₃ < 3C − 2`. That is never satisfiable, by an identity:

> `3N⊛ − 2N − Σm³ = − Σ_atoms m(m−1)(m−2)`, and `m(m−1)(m−2) ≥ 0` for every
> natural `m`.

Hence **`Σm³ ≥ 3N⊛ − 2N` for every configuration**
(`Fiber.three_Nstar_le_thirdMoment_add_two_N`, axiom-free), the improvement term
is `≤ 0` always, and the optimum sits at `s = 0` — `prop1` unchanged.

**This kills the route, not the probe's timing.** No supplier can change an
inequality true of all configurations: RS, Fujii, Tsang are all irrelevant to
it. **The pricing was worth doing precisely because it cost nothing and the
literature fetch it pre-empted would have cost a session.**

**What the obstruction is made of.** `m(m−1)(m−2)` vanishes at `m ≤ 2` and
equals `6` at `m = 3`. The third moment carries information about atoms of mass
`≥ 3` and nothing else, and it carries it in the direction that costs.

> WARNING **Correction (2026-08-15), at the location of the error.** I wrote
> that this and the `/6` census result are "two readings of one polynomial", and
> that the coincidence "is not a coincidence". **Both sentences were wrong.**
> `six_mul_card_le_Nstar_sub_N` runs on `N* - N = sum m(m-1)`; the third-moment
> obstruction runs on `sum m(m-1)(m-2)`. **These are different polynomials.**
> They agree at `m = 3` (`3*2 = 6` and `3*2*1 = 6`) and nowhere else: at `m = 2`
> they read `2` and `0`, at `m = 4` they read `12` and `24`.
>
> **The shared `6` is exactly the coincidence I declared it not to be.** What is
> true and survives: both bounds become active at `m = 3`, because that is where
> crowding starts. The *threshold* is shared; the polynomial is not.

**Live remainder:** the level-3 *correlation* may still matter elsewhere — this
kills its use as a third moment in a linear bound on `Nsc`, which is the only
consumer W35 named. Any other consumer needs its own pricing.


### W28 gains a third audit column: constitutive vs merely used (E24)

The interface's audit has asked two questions of each candidate axiom: does `ζ`
satisfy it, and does it help. E24 adds a third:

> **Is this axiom part of what `ζ` *is*?** Checkable against the Hamburger /
> Kaczorowski–Perelli shelf: *does dropping it admit known non-`ζ` satisfiers?*

D–H answers that question for the current `ZeroData` axioms — functional
equation plus counting admits D–H, so those axioms are **not** constitutive, and
`Blindness.lean` already says so in its opening indictment.

**And W32's result sharpens what this column can be worth.** The atom bundles
classify `3/11` of the census; the other eight are information, capacity and
logic limits. A constitutive axiom set would have to speak to the eight, and
nothing in M or S does. **The rigidity criterion is therefore not a refinement
of the bundles — it is a different demand on them**, and W28's whiteboard hour
should treat it as such rather than as an extra checkbox.

Cast members `[RECALL, UNVERIFIED]`: Hamburger 1921; Kaczorowski–Perelli on
Selberg-class low degree. A converse-theorem survey (Hecke, Weil converse
theorems, higher degree) is offered by claude.ai on request — the field's
existing rigidity inventory, never priced in our currency.

## W38 — the equivalence atlas (filed as briefed)

Origin: Joop, via the P=NP analogy — *are there very different-looking problems
likely equivalent?* — sharpened by the observation that the answer may be worth
more than RH.

**The object:** every **proven** RH-biconditional, classified by which face of
E20's plane its statement lives on, with the **crossings** as the payload.
Certified iff-theorems only; no analogies, no "morally equivalent".

Seed members, all `[RECALL, UNVERIFIED]` until source-verified: Nyman–Beurling
and Báez-Duarte; Lagarias 2002 and Robin; `Λ = 0` for de Bruijn–Newman (given
Rodgers–Tao's `Λ ≥ 0`); Li's criterion; Weil positivity / Bombieri's form;
Speiser; Franel–Landau; the Redheffer matrix criterion; von Koch's
`ψ(x) = x + O(x^{1/2+ε})` and the Mertens form — **the last flagged in the brief
itself as sufficient-but-check-necessity, so every arrow's direction is graded,
not just its membership.** Broughan's two volumes are the raw material.

**Face definitions are frozen before any entry is filed**, per R19, and the
crossing definition is the one that matters:

> a proven biconditional whose two sides lie on different faces **without
> routing through "zeros on the line" as the junction** — the classifier must
> check the **proof's route**, not the statement pair, because every atlas entry
> trivially "crosses" through RH itself.

**Blinding is in the design rather than appended after the first embarrassment**
— one instance classifies faces from hypothesis-neutral phrasings, the other
routes the proofs independently, Joop holds both sealed hashes. **Given
`SURPRISES`' two correlated misses (S5 shared priming, S6 anchoring on
disclosure), this is the first W-item designed against the failure mode the
seam has actually exhibited**, and that is the right lesson to have drawn.

**Both outcomes pay.** A crossing exists: someone has already built a certified
bridge over the cleavage and filed it as a curiosity — cross-plane certification
in theorem form. No crossing exists: **RH is the unique articulation point of
its own equivalence graph**, which is a finding about the *literature*
independent of anyone's opinion about `ζ`, and it hands the fourth approach its
sharpest constraint — **the constitutive axioms must BE the junction**, with the
atlas as acceptance suite.

**T4 connects it to W32's result:** the atom bundles classify `3/11` of our
census; the atlas is a second, harder exam **written by the field itself**.

The atlas cannot die — a verified classified table of proven equivalents is a
permanent asset at any outcome — so per R12 **the risk lives entirely in the
classification claims**, which is exactly where the blinding sits.

### The shadow measured: `⌊m/2⌋ + 1` configurations per atom

**Kill condition:** *if two distinct fiber states shared the same `N_off`, the
orbit would be smaller than claimed and the ambiguity count wrong.* **It did not
fire** — `N_off = 2j` separates them, so the indexing by `j` is faithful.

The registers have called the missing datum *"one bounded natural number per
crowded atom"* since W28 without ever saying **how** bounded. It is exactly
`⌊m/2⌋`: the fiber states over mass `m` are `(m − 2j, j)` for
`0 ≤ j ≤ ⌊m/2⌋`, all sharing one `μ_T`, all separated by `N_off`.

| mass `m` | states | alternatives the class cannot rule out |
|---|---|---|
| 1 | 1 | **0** |
| 2, 3 | 2 | 1 |
| 4, 5 | 3 | 2 |
| 6, 7 | 4 | 3 |

**`m = 1` giving orbit size 1 is the R17 witness** — the mass-one case must be
unambiguous, and `Noff_eq_zero_of_simple` says so independently. Two routes to
the same fact, one of them the formula's own boundary case.

`Fiber.gauge_orbit_size`, axiom-free. This is the quantitative form of the
qualitative claim, and it says the shadow grows **linearly in the mass**: a
crowded atom of mass `m` hides `⌊m/2⌋` alternatives, no more and no fewer.


## Minimality of the profile — answered in the negative, and re-posed

`profile_not_minimal` (axiom-free) exhibits two realisable configurations with
**distinct profiles and identical ledgers**: mass `4` carrying `2` off-line
beside a wholly on-line mass `2`, versus a wholly on-line mass `4` beside a
mass `2` carrying `2` off-line. Profiles `{(4,2),(2,0)}` and `{(4,0),(2,2)}`;
`N = 6`, `N⊛ = 20`, `Nsc = 0`, `NscStd = 0`, `N_off = 2` on both.

So `profile → ledger` is not injective and the profile is not minimal. But the
useful content is that **the question as posed is degenerate**: the ledger is
trivially its own minimal sufficient statistic, so "is `X` minimal for the
ledger" is only meaningful once the competitors are restricted. Two restricted
forms worth asking, neither yet attempted:

1. **Minimal among `μ_T`-augmentations.** `(μ_T, offAt)` is sufficient
   (`ledger_determined`) and not minimal (`offAt_not_minimal`). Is there a
   *smallest* `f` with `(μ_T, f)` sufficient, and is the profile it?
2. **Minimal among ordinate-local statistics** — statistics of the form
   "a function of the per-ordinate data, aggregated". The profile is local in
   this sense; the ledger is not (it is the aggregate itself). Under locality
   the counterexample above is unavailable, because it exchanges data *between*
   ordinates.

   > ✅ **ANSWERED next cycle, in the affirmative.**
   > `Fiber.profile_minimal_among_local` (axiom-free): any per-atom coarsening
   > `g` whose value-multiset still determines `N` and `N_off` is **injective**
   > on realisable atoms. Two atoms sharing a `g`-value but differing in mass
   > are separated by `N`; sharing a mass but differing in off-line mass, by
   > `N_off`. Single-atom configurations are the whole witness set, so the
   > argument uses nothing about crowds. **The profile is minimal among
   > ordinate-local statistics**, and only two of the five ledger rows are
   > needed to force it — `N⊛`, `Nsc` and `NscStd` are not used.

Filed as the honest successor to the queued question, not as a claim that
either restricted form has an answer.


## Tightness of the `NscStd` bracket — done on one family, open in general

`Fiber.bracket_tight_two_atoms` (axiom-free) attains all of `[0, 2]` on two
atoms of mass `3` at one `μ_T`. The mechanism generalises transparently: an odd
atom of mass `m ≥ 3` is an **independent binary choice** — put its off-line pair
in (`k = 1`, contributes `1`) or leave it wholly on-line (`k = m`, contributes
`0`) — while mass-`1` atoms are forced to contribute and even atoms are forced
not to. So the attainable set should be exactly

> `{ Nsc + t : 0 ≤ t ≤ #{odd atoms of mass ≥ 3} } = [Nsc, #{odd atoms}]`

with **every** value hit, because the choices are independent.

> ✅ **BUILT next cycle.** `Fiber.chain` is the arbitrary-arity builder,
> `chain_profile` reads its profile, and `bracket_tight_chain` attains every
> `t ≤ n` on `n` atoms of mass `3` at a `t`-independent `μ_T`. The reusable core
> is `profile_superpose_disjoint`, and the kill condition asked exactly the right
> question: **disjointness of the ordinate supports is the only hypothesis
> needed.** The paragraph below records what was wanted; it is now supplied.

**What the general theorem needs, and why it was not attempted this cycle.** A
builder taking a multiset of ordinates plus a per-atom on/off choice to a
`ZeroData` — a fold of `superpose` over `configAt` at distinct heights — plus a
lemma that the profile of such a fold is the multiset of the chosen pairs. That
is the same shape as `twoAtom_profile` but at arbitrary arity, and it needs
injectivity of `(· : ℕ → ℝ)` to keep the heights distinct. Filed as the next
Lean-shaped item in this thread; nothing about it is conjectural, only unbuilt.

**`416`: built.** `Blindness.nAtom`, `Blindness.nAtom_H`,
`Blindness.nAtom_mem_ordinates`, `Blindness.nAtom_profile`. Heights are the
integer casts, exactly as this paragraph guessed. This lead is closed.


## After `S084`: what could still improve the `Nsc` row

`bridge_optimal` closes the shape `c·NscStd ≤ N + d·Nsc` at `(3, 2)`, so
`(3κ − 1)/2 = 0.50875` is the most that shape yields from the baseline. Three
directions remain, in increasing order of cost:

1. **A bridge using more `μ_T`-visible data.** The proof of `(3,2)` throws away
   the fact that a *non*-contributing even atom has mass `≥ 2`. A bound in
   `(NscStd, N, Nsc, oddAtoms)` — all four visible — is not excluded by
   `bridge_optimal`, whose scope is the triple. **This is the cheapest item on
   the board and it is pure combinatorics.**

   > ❌ **RUN THE SAME CYCLE, and it does not move the row.**
   > `Fiber.two_mul_atomCount_add_oddAtoms_le`: `2·A + #{odd atoms} ≤ N + 2·Nsc`,
   > where `A` is the atom count — strictly finer, tight at masses `1, 2, 3`.
   > But `A ≥ NscStd` and `#{odd atoms} ≥ NscStd`, and substituting recovers
   > `3·NscStd ≤ N + 2·Nsc` **exactly** (`three_mul_NscStd_le_of_four`). The
   > literature input supplies a proportion for `NscStd` and nothing for `A` or
   > `#{odd atoms}`, so the finer bound has nothing to spend. It becomes useful
   > only alongside a lower bound on the *atom count* — i.e. an upper bound on
   > average multiplicity, which is `N⊛` territory and therefore back to `(★)`.
2. **A better `κ`.** The row is `(3κ − 1)/2`, so every point of `ProportionStd`
   is worth `1.5` points of `Nsc`. Improving the literature input is now
   *leveraged*, which it was not when the row was believed closed.
3. **A star bound**, which now has to *beat* `0.50875` rather than open the row:
   Proposition 1 needs `C < 1.49125`, the `/6` bridge `C < 1.9825`. Both are far
   inside what any current route offers, so this direction became **less**
   attractive, not more.


## Where `(★)`'s constant lives — two walls, certified (SESSION 092)

`N⊛/N = Σ H² / Σ H` (`Blindness.Nstar_eq_sum_H_sq`): the **size-biased mean
multiplicity**. Two certified walls now locate it.

* **Below:** a proportion of *simple* zeros cannot reach it at any constant.
  `no_starBound_from_proportionStd` — `3m` simple atoms beside one atom of mass
  `m` hold the proportion at `3/4` while `N⊛/N = (3+m)/4` runs away.
* **Above:** a multiplicity *supremum* `M` reaches it, at constant `M`
  (`starBound_of_multiplicity_le`) — and `prop1` needs `C < 2`, so over the
  naturals that is `M ≤ 1`: every zero simple, the conclusion rather than a
  hypothesis.

**So `(★)` asks for control of a size-biased mean**, which is strictly weaker
than a supremum and strictly stronger than a proportion of simple zeros. Every
route in the program is an attempt to supply exactly that, and the two walls say
neither of the project's cheap neighbours will substitute.

> ⚠️ **Narrowed the next cycle.** The obvious candidate family is dead:
> `no_starBound_from_lowMult` kills *every* threshold `k`, not just `k = 1`. Any
> statistic that survives must therefore say something about how the
> **non-good** zeros are arranged, not merely how many there are — a proportion
> of any low-multiplicity class is blind to a single unboundedly crowded
> ordinate.

*Open, and now sharply posed:* is there a `μ_T`-visible statistic strictly
between "proportion of simple zeros" and "size-biased mean multiplicity" that the
literature does supply? The blindness results say `μ_T` sees `H` entirely, so
this is not an information question — it is a question about which functionals of
`H` the analytic methods reach.


## The multiplicity criterion, with its tolerance (SESSION 099)

`Fiber.Nstar_add_pred_mul_Nsc_le_except`:

> `N⊛ + (M−1)·Nsc ≤ M·N + E²`

for any decidable set of exceptional ordinates, where `E` counts the zeros
sitting at them and `H ≤ M` holds outside. So the sufficient condition for `(★)`
is not "no zero has multiplicity `> M`" but

> **"`H ≤ M` outside a set carrying `o(√N)` zeros".**

**The `E²` is attained, so the tolerance is not an artifact of the proof.** Put
all `E` exceptional zeros at one ordinate: `Nstar_from_profile` on a single atom
of mass `E` gives exactly `E²`. Hence an exceptional set of size `c√N` shifts `C`
by `c²`, which is not `o(1)`, and `√N` is the true boundary rather than a
convenient one.

*Scope: the `√N` statement is the asymptotic reading of the inequality, and the
attainment is arithmetic on `Nstar_from_profile` for a one-atom configuration —
not a separate theorem. The inequality itself is certified.*

**Why this matters for the route table.** Every route so far has needed control
of *all* zeros. This is the first criterion in the registers with a genuine
exceptional-set allowance, which is the form analytic number theory actually
delivers — zero-density results are always "outside an exceptional set". The
allowance is small (`√N`, not `εN`), and that smallness is the honest news.


---

# The multiplicity criterion — consolidated (SESSION 100)

Cycles `096`–`099` produced four results that supersede one another. **This is
the current statement; everything below it is history.**

## The one theorem

`Fiber.Nstar_add_pred_mul_Nsc_le_except` — axiom-free, and the others are its
specialisations (`Nstar_add_pred_mul_Nsc_le_of_except` proves that in Lean, not
in prose):

> Let `M ≥ 1`, let `exc` be any decidable set of ordinates, suppose `H γ ≤ M` for
> every `γ ∉ exc`, and let `E` be the number of zeros at exceptional ordinates.
> Then `N⊛ + (M−1)·Nsc ≤ M·N + E²`.

Dividing by `N`: **`C ≤ M − (M−1)·κ + E²/N`**, where `κ` is a certified lower
bound on `Nsc/N`.

Per-atom it is `H² + (M−1)·[H = 1] ≤ M·H`, tight at `H = 1` **and** at `H = M`;
the exceptional term is `E²` because the worst case puts all `E` zeros at one
ordinate, and that case is attained.

## The one extra ingredient

`Fiber.Nsc_eq_NscStd_of_mult_le_two` — **under `M ≤ 2`, `Nsc = NscStd`.** This is
what lets the *standard* baseline `0.6725` be used as `κ` instead of the
project's `0.50875`, and it is the whole reason `M ≤ 2` is so much stronger than
`M ≤ 3`.

## What it yields

| hypothesis | usable `κ` | star constant | `Nsc` row via `prop1` |
|---|---|---|---|
| `M ≤ 2`, no exceptions | `0.6725` (`Nsc = NscStd`) | **`1.3275`** — below Route III's `4/3` | **`0.6725`** |
| `M ≤ 3`, no exceptions | `0.50875` | `1.9825` | `0.0175` |
| `M ≤ 4` | `0.50875` | `≥ 2` — fails | — |
| `M ≤ M₀` outside `o(√N)` zeros | as above | as above, `+o(1)` | as above |

`C < 2` iff `κ > 1 − 1/(M−1)`. The `M = 3` line clears by `0.00875` and exists
only because of `084`; at the pre-`084` row of `0` the criterion is empty for
every `M ≥ 2`.

*Re-checked in exact rationals, `SESSION 259`.* Every entry of the table above
reproduces: the `M = 3` margin is `407/800 − 1/2 = 7/800 = 0.00875`, its star
constant `3 − 2κ = 793/400 = 1.9825` and `prop1` image `7/400 = 0.0175`; `M = 4`
gives `1979/800 = 2.47375`, which is `≥ 2` and so carries nothing; and at `κ = 0`
the criterion `0 > 1 − 1/(M−1)` needs `M < 2`, so it is empty for every `M ≥ 2`
as stated.

## Superseded, and why kept

* `096`'s `Nstar_add_mul_Nsc_le` — weaker by exactly `N − Nsc`. Annotated at its
  location.
* `096`'s `starBound_of_multiplicity_two` (`C ≤ 1.9825` from `M ≤ 2`) — the same
  hypothesis now gives `1.3275`. Annotated at its location.
* `092`'s "a multiplicity supremum is useless" — true of the **bare** supremum,
  false once the `Nsc` row is available. Annotated at its location.

**Nothing here asserts any multiplicity hypothesis.** All are carried as
hypotheses; the ledger is unchanged at `NscStd 67.25% / Nsc 50.88%`.

## The criterion is one-way (SESSION 101)

`Fiber.starBound_allows_any_multiplicity`: for every `m` there is a configuration
with `N⊛ < 2·N` — `(★)` below `prop1`'s threshold — containing an atom of mass
`m` (`m²` simple atoms beside one atom of mass `m`). **So `(★)` tolerates any
fixed multiplicity**, and no multiplicity bound can be extracted from a star
bound. The implications run one way only:

> `multiplicity ≤ M` (+ a certified row) `⟹ (★)`,  and **not** conversely.

Recorded so that nobody spends a cycle trying to close the loop.


---

# The master identity (SESSION 109)

Everything in the `084`–`108` arc reduces to one equation and one inequality:

> **`NscStd = Nsc + hauntedCount`**  (identity — `NscStd_eq_Nsc_add_haunted`)
> **`Nsc + 3·hauntedCount ≤ N`**     (mass accounting — `Nsc_add_three_mul_haunted_le_N`)

From these alone:

| result | how it follows |
|---|---|
| `084`'s `3·NscStd ≤ N + 2·Nsc` | eliminate `hauntedCount` between the two |
| `NoHaunted ⟹ Proportion κ` (`107`) | `hauntedCount = 0` in the identity |
| `Nsc = NscStd ↔ NoHaunted` (`108`) | the identity with `hauntedCount = 0` |
| the ladder (`105`) | replace `3` in the mass accounting by `m` |
| the `Nsc` row's exact value | `Nsc/N = NscStd/N − hauntedCount/N` |

**The last line is the useful one.** The row is not approximately the baseline
minus something — it is *exactly* `κ` minus the haunted density. So any bound
`hauntedCount ≤ δ·N` gives `Proportion (κ − δ)` immediately, and the whole
conditional apparatus is a search for such a `δ`.

`0.50875 = 0.6725 − 0.16375`, and `0.16375` is the haunted density the trivial
mass accounting permits.


## The haunted count, canonically bounded (SESSION 110)

`109` reduced the row to `Nsc/N = NscStd/N − hauntedCount/N`. The bound on the
subtracted term is

> **`2·hauntedCount + NscStd ≤ N`**  (`two_mul_haunted_add_NscStd_le_N`)

— each haunted ordinate carries `≥ 2` off-line zeros, each standard-simple one
carries an on-line zero, and the collections are disjoint. Hence
`hauntedCount ≤ (N − NscStd)/2` and the certified row is
`0.6725 − (1 − 0.6725)/2 = 0.50875`, read off in one line.

**Three routes, one inequality.** The registers reached the haunted count three
ways — `083`'s coupling through `N_off`, `109`'s mass accounting, `090`'s
off-line density row — and all three give exactly this. That is worth recording
so a future cycle does not look for a fourth: within the counts
`(N, NscStd, Nsc, N_off)` there is nothing else to say.

**And it is attained** on `104`'s extremal family, mixtures of simple and haunted
mass-`3` atoms (`two_mul_haunted_add_NscStd_eq_iff`) — the same equality set,
which is the consistency check.

**So improving the row requires leaving these counts.** Any `δ < 0.16375` bound
on the haunted density must come from a fact about ζ that is not a relation among
its own counting functions — which is exactly what `087`'s ξ′ route and `105`'s
pattern-exclusion are, and why both are hypotheses rather than theorems.


## `NoHaunted` in the known hierarchy (SESSION 115, from claude.ai)

The hypothesis of the project's strongest conditional row sits below a standard
conjecture:

> **LI** (linear independence of the positive ordinates over `ℚ`; Wintner,
> Ingham 1942, the standing hypothesis of Rubinstein–Sarnak's bias work)
> **⟹ all ordinates distinct ⟹ no haunting.**

So `NoHaunted` is the **weakest** member of that chain — milder than what the
prime-race literature routinely assumes.

> ⚠️ **Sharpened in `SESSION 116`, and the sharpening matters more than the
> ordering.** Certifying the chain shows the middle member is far stronger than
> "mild": **all ordinates distinct forces `N_off = 0`**
> (`Fiber.Noff_eq_zero_of_allDistinct`) — the functional equation puts every
> off-line zero at its partner's height, so distinctness *is* RH-in-window.
> `LI` presupposes RH anyway.
>
> `NoHaunted` does **not** imply `N_off = 0`: a lone off-line pair is unhaunted
> (`noHaunted_not_imp_Noff_zero`). So it is not merely the weakest member of the
> chain — **it is the only member that is not already the conclusion.** A
> conditional row keyed to LI or to distinctness would be conditioning on RH; a
> row keyed to `NoHaunted` is not. A conditional row keyed to it asks less
than the field's own standard extra hypothesis. **[RECALL, UNVERIFIED]** on the
attributions; the implications themselves are immediate (distinct ordinates make
every atom mass one, so `hauntedCount = 0`).

**Empirically absent too:** the verified zeros to height `3×10¹²` have pairwise
distinct ordinates, so haunting — like off-line zeros — is empirically absent at
computed heights. Two absences, one instrument each.

**Why the quantity has no name.** claude.ai searched and reports none, with a
reason worth keeping: haunting only exists in the *unconditional* world. Under
RH it is vacuous;

> ⚠️ **`SESSION 145` — this sentence predicted `144`'s result, and I did not read
> it.** "Under RH it is vacuous" is exactly why `W19` died: the only S-moment
> identity precise enough (Goldston 1987, error `o(T)`) is RH-conditional, and
> RH empties `hauntedCount`. `143` wrote the want-ad and `144` spent a fetch
> confirming what was already three registers deep on disk. This is the `S27`
> shape — *check the registers before reconstructing* — applied not to a
> computation but to a **verdict**. The repair is mechanical rather than
> resolutional: `forensics/provenance_lint.py` Rule 4 (VACUITY) now refuses any
> chain pairing an RH-conditional input with `hauntedCount`, so the next time it
> is the guard that says this and not a paragraph nobody re-reads.

*(original note continues)* the classical unconditional quantities (`N`, `N_d`, `N⊛`) are
`μ_T`-visible and, by `Blindness`, provably cannot isolate it. The nearest named
object is the distinct-zeros deficit `N(T) − N_d(T)`, of which `hauntedCount` is
the cross-term nobody has had reason to separate. The unconditional regime where
it is live was opened recently; an unnamed inhabitant is expected.


## The chain, complete (SESSION 117)

> `LI` ⟹ all ordinates distinct ⟹ `N_off = 0` (RH-in-window) ⟹ `NoHaunted`

Certified links: `noHaunted_of_allDistinct`, `Noff_eq_zero_of_allDistinct`,
`noHaunted_of_Noff_zero`. **[RECALL, UNVERIFIED]** on `LI ⟹ distinct` only —
that is the attribution, not the arithmetic.

**The last link is strict** (`noHaunted_strictly_weaker_than_RH`): a lone
off-line pair is unhaunted with `N_off = 2`. So

> **the project's conditional row is keyed to a hypothesis strictly weaker than
> RH restricted to the window.**

That is the strongest available positioning statement, and it is now certified
rather than argued. Every other hypothesis in the neighbourhood — `LI`,
distinctness, RH itself — contains the conclusion; `NoHaunted` does not.


## The conditional row, in one statement (SESSION 118)

Every conditional result in the `084`–`117` arc is an instance of

> **`ProportionStd κ` + `hauntedCount ≤ δ·N` ⟹ `Proportion (κ − δ)`**
> (`proportion_of_hauntedDensity`)

because `109`'s identity makes the row a subtraction. The instances:

| `δ` | hypothesis | row at `κ = 0.6725` |
|---|---|---|
| `0` | `NoHaunted` (`107`) | `0.6725` |
| `β/2` | an off-line import at `β` (`087`) | `κ − β/2` |
| `0.16375` | the unconditional off-line row (`090`) | **`0.50875`** — the ledger |
| `(1 − κ)/(m − 1)` | the mass ladder (`105`), odd rungs | `κ − (1−κ)/(m−1)` |
| `(C − 1)/6` | a star bound `C` — the `/6` bridge (`Gaps`) | `κ − (C−1)/6` |

> The ladder's `δ` was written vaguely when this table was first drawn; `119`
> certified it as `(1 − κ)/(m − 1)` via
> `Fiber.pred_mul_haunted_add_NscStd_le_N`, which generalises `110`'s canonical
> bound to `(m−1)·hauntedCount + NscStd ≤ N`. At `m = 3` it is `0.16375`, at
> `m = 5` it is `0.081875`, and `0.6725 − 0.081875 = 0.590625` — `105`'s number
> exactly.

So there is one conditional instrument, not five, and the search is for a `δ`.
`111` caps what the counting can supply at `δ = 0.16375`; anything smaller must
come from outside.


## The three certified bounds on `hauntedCount` (SESSION 123)

Every conditional row is `hauntedCount ≤ δ·N`. There are exactly three certified
inequalities bounding that quantity, and they consume three different inputs:

| bound | consumes | source |
|---|---|---|
| `2·hauntedCount ≤ N_off` | the off-line count | `083`'s coupling |
| `2·hauntedCount + NscStd ≤ N` | the baseline alone | `110` |
| `6·hauntedCount + N ≤ N⊛` | **`(★)`** | `Basic.six_mul_NscStd_le` via `109`'s identity |
| `6·hauntedCount ≤ factMoment 3` | the third factorial moment | `124` — **nil value**, nothing bounds it |

> ⚠️ **`SESSION 125`: stop counting.** `123` said three, `124` found a fourth,
> and two more are one line each (`3·haunted ≤ N`, `haunted ≤ NscStd` —
> `Fiber.best_delta_is_from_110`). Bounds on this quantity are cheap; the table
> below lists the ones that are *sharpest on an input we hold*, which is the only
> property worth tabulating. **`δ = 0.16375` is the best the certified inputs
> support**, and `111` caps any baseline-only argument there.

> ⚠️ **"Exactly three" was wrong (`SESSION 124`).** There are four, and the
> fourth is the third-factorial-moment bound above. Its ledger value is nil —
> nothing certified bounds `factMoment 3`, and `Optimal.moment_route_walled`
> shows no moment inequality of order `≥ 3` can be made to bind
> [**corrected `SESSION 146`: `moment_route_walled` does NOT wall this bound.**
> Its two witnesses have masses `≤ 2`, so their `factMoment 3` and
> `hauntedCount` are both zero; it walls prop1's LP, not this inequality. The
> real obstruction is the scale separation priced in `forensics/w19_price.py`
> and the RH-vacuity that killed W19 in `144`. `Fiber.lean` was corrected at
> `144`; this copy was not, and that is the `142` shape again — one sentence,
> two documents, fixed in one] — which is why
> the enumeration missed it: I was listing bounds that *pay*, and wrote the
> sentence as if I had listed bounds that *exist*.

The third is the only one that consumes a star bound, and it is why the `/6`
bridge exists. With a star bound `C` it gives `δ = (C−1)/6`, which beats the
unconditional `0.16375` exactly when `C < 1.9825` — the threshold `098` recorded
from the other direction, and since `304` a theorem,
`Gaps.starBound_delta_beats_baseline`, rather than prose.

**So `(★)`'s entire contribution to the `Nsc` row is a bound on the haunted
count.** Route I and Route III exist to buy a `C`; what a `C` buys is `δ`.


## ⚠️ ESCALATION — a four-day-old arXiv paper in this project's exact area (SESSION 355)

**`arXiv:2608.13637`, submitted 13 Aug 2026, Levent Alpöge and Ralph Furman:**
*"More than two thirds of the zeta zeros are simple and on the critical line"*.
Found by running `LOOP.md`'s own cycle step 1 — the arXiv sweep of the active
suppliers — at `SESSION 355`, for the first time in many cycles.

**Abstract, quoted rather than summarised** (fetched from `arxiv.org/abs/2608.13637`
this cycle):

> We prove unconditionally that at least two thirds of the nontrivial zeros of the
> Riemann zeta function, counted with multiplicity, are simple and lie on the
> critical line, and that at least five sixths are distinct; the previous
> unconditional records are `5/12` and `0.6603`. With the Montgomery–Taylor window
> the constants become `0.6725` and `0.8362`. The argument makes Montgomery's 1973
> deduction unconditional: the Riemann hypothesis, classically needed to read the
> zero side as a positive sum over real ordinates, is replaced by a rank-trace
> inequality applied to a finite compression of Weil's Hermitian form, with
> Sylvester's law of inertia handling off-line pairs. The analytic inputs are those
> of Aryan and of Baluyot, Goldston, Suriajaya and Turnage-Butterbaugh. The results
> extend to primitive Dirichlet `L`-functions and are formally verified in Lean 4.

**One factual observation, and no inference past it.** The two window constants the
abstract names — `0.6725` and `0.8362` — are the same numerals as this project's
baseline `Zeta23.ThmD.HD 1` and its distinct-zeros companion `GD 1 = 0.83625`. The
abstract also names Aryan and BGST as its analytic inputs, and both are already rows
in the genre table below.

**What is NOT established by reading an abstract**, and each of these would change
what the paper means for the ledger:

* whether the paper's *"simple and lie on the critical line, counted with
  multiplicity"* is this project's `NscStd` (multiplicity one, on the line) or its
  stronger `Nsc` (`H = 1`) — the two differ by `hauntedCount` and the whole ledger
  turns on that distinction;
* whether the *"formally verified in Lean 4"* artifact is `zeta-23-lean`, which this
  repo vendors at `vendor/zeta23` and whose `ThmD` supplies the `0.6725`;
* whether `2/3` or `0.6725` is the figure comparable to this project's rows, since
  the abstract gives `2/3` unconditionally and `0.6725` under a named window;
* whether the paper cites or subsumes zeta-23.

**Joop: this was the escalation, and `356` read the paper.** All four questions above
are answered from the text, quoted below. The short version: **this paper is the paper
of the artifact this repo already vendors**, the count is ours, the constant is ours,
and the paper's own §1.4 states this project's blindness thesis.

**1. The Lean artifact is `zeta-23`.** *"The repository is available at
https://github.com/anthropics/zeta-23-lean."* That is the repo pinned at
`3635e74…` and vendored at `vendor/zeta23`.

**2. The count is ours.** The paper reproduces its own definition:
`def N0simple (T₁ T₂ : ℝ) : ℕ := (zerosIn T₁ T₂ ∩ {ρ | ρ.re = 1/2} ∩ {ρ | zeroMult ρ = 1}).ncard`
— on-line zeros of multiplicity one, which is what `274` identified with our `NscStd`.

**3. `2/3` and `0.6725` are two windows, both unconditional — not a theorem and a
hypothesis.** *"With the Montgomery–Taylor window `ψ_MT` of (2.6) in place of the
indicator window `ψ₀`, the constants improve to `2 − c_MT⁻¹ = 0.67250…` and
`½(3 − c_MT⁻¹) = 0.83625…`, where `c_MT⁻¹ := ½ + (1/√2)cot(1/√2)`; among windows `ψ`
(equivalently, certificates of the form `2 − R(ψ)`), this is optimal [CCLM17, Cor. 14].
The ceiling over the broader class of all bandwidth-one certificates is approximately
`0.682`."* Our `Zeta23.ThmD.HD 1 = 2 − (cStar 1)⁻¹` and `279`'s
`baseline_decimal_le_exact` proves `0.6725 ≤ 3/2 − cot(1/√2)/√2`, which is the same
expression. **So the ledger's `67.25%` is the optimal-window constant and the `2/3` is
the indicator-window one; nothing in our row was conditional and nothing is superseded.**

**4. What the paper says the results are not — and it is this project's thesis.**
§1.4, verbatim: *"The theorems are lower bounds only: the remaining third of the zeros
are not shown to be off the line, merely not reached by the certificate. The inputs are
insensitive to `o(N)` off-line zeros and hold for Davenport–Heilbronn and Epstein zeta
functions, for which the analogue of RH is false."* That is `X` — a certificate class
that cannot see the difference, stated in the source rather than derived here.

**And one thing the paper settles that a register has been waiting on:** see the rung-0
note in `PRICES.md`, annotated this cycle. `EnclOK` is *"certified by interval
arithmetic and not checked by the Lean kernel"* at tag `v1.0`, by the paper's own
statement — which is what the project priced without being able to confirm.

*Still unread: the proof. `356` read §1, §1.4, the constant definitions, and Appendix A;
`361` added §7.2, §7.3 and Remark 7.1. Nothing here is a claim about correctness.*

### `361`: §7.2 and §7.3 — the method's own ceiling, and the third thing named

**The class the ceiling is over is close to this project's `X`.** §7.2 defines a
*bandwidth-one certificate* as a function `p` of a configuration that *"(a) depends on
the configuration only through its first two trace moments against test functions of
Fourier support in `[−1,1]` and the partition into on-line points and off-line pairs,
and (b) satisfies `p ≤ N₀ˢ/N` configuration by configuration."*

The project's ledger is a functional of the **profile** — the multiset of
`(mass, off-line mass)` pairs — and `348`/`351` show the moments determine the mass
counts. **The resemblance is close and is not an identification:** the paper's data are
trace moments against test functions, an analytic object; the profile is a combinatorial
multiset. Recorded as an analogy for a later cycle to make precise or refute.

> **`363` refuted it in its naive reading, which is the reading I had.** If *"first two
> trace moments"* meant two numbers, the shadow of the paper's data on a `ZeroData` would
> be `N`, `N⊛`, `N_off` and `Σ onAt` — three numbers, since `351`'s identity determines
> the fourth. `Riemann.Blindness.NscStd_not_determined_by_two_moments_and_split` shows
> those do not fix `NscStd`, on `353`'s pair. So a certificate depending only on them
> could not satisfy `p ≤ N₀ˢ/N` configuration by configuration, and **the paper's class is
> strictly richer than the shadow** — its moments are a family indexed by test functions.
> The `≈0.682` ceiling is over the paper's class and is untouched by this.

**`2/3` is within `0.016` of its own method's ceiling.** §7.2: the ceiling over all
bandwidth-one certificates is `≈0.682`, established by Eric Easley and *"sharpened by
Stephen McAleer"*, and `Zeta23.PairCeiling.ceiling_law256` is the Lean form.

**What would pass it, named.** §7.2(a): *"the ceiling of any argument of the present
kind is `100%`"*; the restriction `L ≍ log T` (equivalently `X ≤ T`) comes from
Proposition 5.4, and lifting it *"would require information on prime pairs (the
Hardy–Littlewood conjectures, or equivalently Mo[ntgomery's form factor])"*. §1.4 puts
the same thing as *"pair-correlation information beyond Fourier support `1`"*.

**Two conditional rows with sources.** §7.3: `HL*(k₀)` gives
*"`liminf N₀ˢ(T,2T)/N(T,2T) ≥ 13/18`"* — that is `0.7222…`, **above the project's
`0.6725`** — and *"`HL*(k₀)` for all `k₀` would give proportion `1`"*. And:
*"if Montgomery's form factor were known on support `(−λ₀,λ₀)` for all `λ₀`, the method
would certify `100%` simple zeros on the line."* The paper adds *"RH itself is out of
reach of the mechanism"*, which is §1.4's blindness again from the other side.

### `361`: Remark 7.1 is the project's own `ξ′` axiom, stated unconditionally

Remark 7.1 applies §§4–6 to `ξ′` and gets, **unconditionally**,
`N₀ˢ_{ξ′}/N_{ξ′} ≥ 0.85838` and `N_{d,ξ′}/N_{ξ′} ≥ 0.92919` (flat window; `0.86864`
and `0.93432` with a quartic window).

**`411`: the vendor has no star bound, and the reason is structural.** Of `4627`
vendored declarations, `44` mention `mult` and none square it; the `63` squares in
the tree are Frobenius norms of the mollified matrix
(`Zeta23.Assembly.frobSq_eq_sum_norm_sq`). The vendor's own `2 − C` transfer,
`Zeta23.Assembly.Certificate.N0star_lower_moment`, runs on that matrix moment and
lands on `N0simple` — the `0.6725` this repo already consumes. So a search of the
vendor for `[OPEN D]`'s constant is closed. *Scope: a measurement over statements
as indexed, not a theorem about the vendor's mathematics.*

**`0.85838` is the constant of `Riemann.zeta23_xiPrime`**, one of the six axioms still
declared here. `267` already found `Zeta23/XiPrime/Final.lean` proving it sorry-free in
lines we vendor and never import.

**Why it is still an axiom, and it is not the constant.** Two blockers, both already
named on disk:

* `Riemann.xiPrimeFamily` is **itself an axiom** — a `Family` declared, not
  constructed. `337` could discharge `baseline_zeta23` because `zetaFamily` is a
  construction; there is no `ξ′` analogue, so nothing about `xiPrimeFamily` can be
  proved from the vendored tree.
* the axiom asserts `Proportion 0.85838` — the project's `N_sc` row — while the source
  proves it for `N0simple`, the `NscStd` count. `ISSUES` `#7` has said so since
  `SESSION 003`, and `283`'s `Riemann.xiPrime_proportion_of_std_and_noHaunted` names the
  exact content the axiom absorbs: `NoHaunted xiPrimeFamily`.

So Remark 7.1 confirms the *constant* and its unconditionality, and changes neither
blocker. **What it does change** is the price of the honest half: an
`xiPrimeFamily.ProportionStd 0.85838` would need only the construction, not `NoHaunted`.

*Discipline, per `136`: this discharges "does the paper claim this", not "is the claim
correct", and not "what does it mean for us".*

**Also fetched this cycle:** `arXiv:2508.10857`, Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh,
*"The Alternative Hypothesis for Zeros of the Riemann Zeta-Function"* (14 Aug 2025) —
assumes RH and an AH formulation, obtains constraints on pair densities at `k/2`
spacings which *"restrict the density of (possible) multiple zeros"*, and shows a
stronger AH implies the Essential Simplicity Hypothesis. Recorded because
multiple-zero density is the project's `hauntedCount` territory; **[abstract only]**.

## The genre, and where `NoHaunted` sits in it (SESSION 132, from claude.ai)

> ✅ **Three of four verified from the arXiv abstracts, `SESSION 136`** — the
> allowlist opened and I read them. **Abstracts, not proofs**: this discharges
> "does the paper claim this", not "is the claim correct", and the distinction is
> the whole of what a citation buys.

| cited as | arXiv | abstract says |
|---|---|---|
| Goldston–Suriajaya, PCC without RH | **2507.06823** (Goldston, **Lee, Schettler**, Suriajaya) | *"PCC … can be used to prove **without the assumption of RH** that asymptotically 100% of the zeros are both simple and on the critical line"*, plus an AH form ✓ |
| Aryan, `2/3` under a density hypothesis | **1902.05473** | *"at least two-thirds of the zeros … are simple under a **zero density hypothesis, which is weaker than the Riemann hypothesis**"* ✓ |
| BGST, location-shaped | **2501.14545** (Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh) | pair correlation applied to the **horizontal distribution** of zeros ✓ |

**Declined:** the *"`1/3` simple-and-critical, unconditional"* figure attributed
to BGST-I. It is not in the abstract I read and I will not carry a number I have
not seen. **Still [RECALL, UNVERIFIED]:** the *Acta Arith.* 214 narrow-box
statement and its `61.7%`.

> **`355` tried and failed to find it, and names the search.** Three queries against
> `arxiv.org`: the author-team keywords *"Baluyot Goldston Suriajaya
> Turnage-Butterbaugh simple zeros"* (four hits, none matching the hypothesis shape),
> the author listing `arxiv.org/a/baluyot_s_1` (redirected, no listing parsed), and
> the hypothesis-shape keywords *"zeros very close to the critical line simple zeros
> proportion"* (no parsed results). So the label stays. What this does **not** show is
> that the paper is absent from arXiv — only that three searches in that vocabulary
> did not reach it, and a journal-only item would not be there at all (`R28`, `R28a`).

**And Aryan's mechanism is ours.** The paper is titled *"On an extension of the
Landau–Gonek formula"* — the `2/3` comes from **Landau–Gonek**, which is the
object `Fiber.landau` models and `landau_discriminates` proves separates the
off-line configurations. A member of the genre reaches its result through the
tool this project independently built as its discriminator. Filed as a lead, not
a claim: I have read an abstract, not a proof.

**[RECALL, UNVERIFIED]** for anything not in the table above.

| member | hypothesis shape | conclusion |
|---|---|---|
| BGST 2024 (*Acta Arith.* 214) | **location** — all zeros in `T^{3/8} < γ ≤ T` within `1/(2 log T)` of the line | `≥ 61.7%` simple |
| Goldston–Suriajaya 2025/26; GLSS arXiv:2507.06823 | **statistics** — PCC assumed *without* RH (and the AH variant) | `100%` simple and critical, asymptotically |
| Aryan arXiv:1902.05473 | **density** | `2/3` simple |
| **`NoHaunted`** (this project) | **coincidence** — one exact-height pattern absent | `0.6725` |

`NoHaunted` is not comparable to the narrow box: the box permits haunting inside
it. It is exact where PCC is asymptotic. And it is strictly weaker than
RH-in-window (`117`), which no other member is.

**The normal form is the contribution.** Every conclusion in the table factors
through `ProportionStd κ + hauntedCount ≤ δ·N ⟹ Proportion (κ − δ)`
(`proportion_of_hauntedDensity`), and the five in-repo instances are its
specialisations. A young genre with a zoo, given a normal form.


---

# The foreign-entropy harness and the data column (SESSION 133, from claude.ai via Joop)

**Received and filed. Nothing here outranks the standing queue.**

## The harness — six tasks

OpenCode on the VPS with free model families. The principle: for the divergent
slot **lineage distance beats capability**. Every cognitive component of this
project shares one ancestry; `T2` proved our blind passes are blind to context
but not to lineage. Free models are **entropy wells**, their outputs feedstock
tagged `[FOREIGN, family, UNVERIFIED]`, never conclusions.

1. **R19 blind classification, lineage-grade** — census/residue/atlas faces to a
   foreign model with hypothesis-language stripped. Agreement is finally
   *replication*; disagreement is their noise or our lineage-artifact.
2. **Collision beats** — two register entries, neutrally stated: "do these know
   each other?"
3. **Vocabulary probes** — a bare statement, "what is this called and who works
   on it?" A literature channel orthogonal to claude.ai's searches.
4. **Adversarial claim reading** — "find the sentence that claims more than its
   citation supports." Semantics-grade where `claims_gate` is a wordlist, and
   foreign readers lack our habituation to our own prose.
5. **Idiocy generation from neutral seeds** — plain-words statement of an open
   item, harvest approaches.
6. **Per-family calibration ledger** — every output scored hit/known/noise/harmful.
   Doubles as the first measurement of how independent the free lineages really
   are. (They all ate arXiv too.)

**Kill condition for the harness, pre-stated:** if after the calibration window
no family beats noise on any task type, the wells are dry and the harness retires
to a one-line `METHOD.md` note — which would itself be a finding about how much
of the free tier is one lineage in different wrappers.

## The data column — and it is blocked

Diagnosis: the reading phase was **skeleton-building**, and skeletons are what
literature supplies. The skeleton is load-tested; the flesh phase is due. Items:

| item | status |
|---|---|
| `W15` Odlyzko/AH/GUE classifier, foreign models as feature-proposers | never run |
| `W21`/`W9` the verified `12.3` trillion as load-bearing input | never run |
| `W36` function-field laboratory — `offAt ≡ 0` a theorem, ground truth attached | briefed, unbuilt |
| `T2`-of-`W27` log log signature on real zeros | briefed, unbuilt |
| **the haunted census, empirically** — near-hauntings, minimal vertical gaps | **new, cheapest, and nobody has looked** |

> ✅ **DISCHARGED (`SESSION 146`, and it had been discharged since `134`).**
> Joop widened the allowlist; `data/zeros1` carries 100 000 Odlyzko ordinates
> and sessions `138`–`143` all ran on it. The escalation below is answered and
> is retained as the record of the ask.
>
> **Why it stayed visible as an open escalation for twelve sessions:** the
> absence queue never listed it. Two independent settle-rules each hid it — the
> `⚠️` in its own banner, and `SESSION 139` appearing in the *unrelated heading*
> that follows it. Neither fix alone surfaces it; they masked each other. Both
> repaired in `forensics/absence_queue.py` this cycle.

**⚠️ ESCALATION — the data column cannot start on this VPS as configured.**
`find` over the repo returns **no numeric data of any kind**, and the sandbox's
network allowlist is `github.com` only. Odlyzko's tables and LMFDB are
unreachable. The cheapest item on the board — *"how close do heights ever come to
sharing?"* — is one afternoon's arithmetic and zero of it can begin until the
files are on the machine. **Joop: either widen the allowlist or drop the tables
in the repo.**


## The slow-convergence recall, tested (SESSION 139)

`135` measured the small-gap constant at `0.71×` GUE and marked slow convergence
`[RECALL, UNVERIFIED]`. Tested across twenty orders of magnitude in height:

| height | `obs/GUE` | gaps below `δ = 0.3` |
|---|---|---|
| `t ~ 10⁴` (`zeros1`) | `0.712 ± 0.016` | 2109 |
| `t ~ 2.7×10¹¹` (`zeros3`) | `0.885 ± 0.055` | 262 |
| `t ~ 1.4×10²⁰` (`zeros4`) | `0.868 ± 0.054` | 257 |

**The rise is real between `10⁴` and `10¹¹` (`3.0σ`)** and **unresolved between
`10¹¹` and `10²⁰` (`0.2σ`)**. So convergence toward GUE is visible in the data and
has largely happened by `t ~ 10¹¹`. Claiming monotonicity across all three would
be reading noise as signal, and the script says so in its own output.

`mean δ = 0.999986 / 1.000109 / 0.999970` in the three regimes — the
normalisation validates itself at each height, which is what makes the constants
comparable.

**The recall is now supported by measurement**, not discharged: I have confirmed
the *behaviour* the literature is said to report, not read the literature.

## Does the whole moment sequence determine `N_sc`? (SESSION 335, open)

> ## **`346`: ANSWERED. Yes.**
> `Riemann.Optimal.Nsc_determined_by_all_moments` — two configurations agreeing on
> `momentK k` at every `k` have equal `N_sc`. The question was mis-stated rather
> than hard: **every `ZeroData` is already capped, by its own `N`** (`Optimal.H_le_N`),
> and `Blindness.momentK_one` reads `N` off the sequence at `k = 1`, so `345`'s
> capped determinacy applies at `b = D.N` with no case split. `Nsc_from_moments_at_N`
> is the formula, every input a moment. Newton's identities were never needed; the
> kill condition below about limit statements was answered by a bound, not a limit.
>
> With `335`'s `single_momentK_not_determine_Nsc` this closes the pair `335`
> declined to close: no single moment determines `N_sc`, the whole sequence always
> does.
>
> **What remains open is narrower and worth naming:** whether a function on
> *arbitrary* sequences computes `N_sc` — `Nsc_from_moments_at_N` reads a length
> (`D.N`) off its input before choosing coefficients, so it is a formula per
> configuration rather than one functional.
>
> **Answered under a cap at `345`; the uncapped question was what remained.**
> `Nsc_from_moments` gives `(−1)^b · b! · N_sc` as a `ℤ`-combination of
> `momentK 0 … momentK b` whenever every mass is at most `b + 1`, and
> `Nsc_determined_by_moments_of_cap` is the determinacy statement this entry asks
> for, with the cap added: two capped configurations agreeing on those moments have
> equal `N_sc`. **Without a cap nothing here applies** — the coefficients depend on
> `b`, and there is no uniform combination. So this entry's question is now exactly
> the uncapped one.
>
> **Partly answered at `336`, and the answer is a cap rather than a limit.**
> Under a multiplicity cap the question is finite and positive: `two_mul_Nsc_eq_iff`
> gives `2·N_sc + 5·N = N⊛ + 6·atomCount` **iff** every mass is at most `3`, and
> `nine_mul_Nstar_add_atomCount_eq_iff` does the same at `4` with the third moment.
> So *three* moments compute `N_sc` on capped configurations, and the general
> uncapped question below is what remains — the limit statement, not the finite one.

`335` proved two things that leave a gap between them. Every `momentK D k` is a
functional of `D.ordinates` (`momentK_ordinate_functional`), and `N_sc` is *also*
an ordinate functional (`Nsc_eq_ordinate_functional`) — so the reduction that
kills `hauntedCount`, `oddAbove`, `evenOnAt`, `offLineOnly` and `NscStd` says
nothing against `N_sc`. And `single_momentK_not_determine_Nsc` shows one moment is
not enough, at any `k`.

**Open: is the full sequence enough?** The mathematical content is whether the
multiset of masses is recovered from its power sums — the classical answer is yes
(Newton's identities), which would give `N_sc` as the count of masses equal to
one. **What is not priced is the Lean route**: the identities are over a ring
while these are `ℕ`-valued sums over a `Multiset`, and no attempt has been made.

**Kill condition for whoever takes it:** *if recovering the mass multiset needs
the sequence at unboundedly many `k` with no `k` sufficing for a given
configuration, the statement is a limit statement and does not belong in the
`ℕ`-linear vocabulary the rest of the file uses — say so and stop.*

## `414` — a `twoAtom_H` lemma, if a mixed witness is ever wanted

`Blindness.momentK_add_mul_Nsc_eq_iff` is attained by any `Blindness.configAt`,
but only trivially: those put all mass on one ordinate. A witness carrying a
simple ordinate **and** a mass-`M` one is `twoAtom γ a 1 0 M 0`, and the register
has `Blindness.twoAtom_ordinates` and `Blindness.twoAtom_profile` but no lemma
giving `H` at each point. Getting it means counting over a sum of
`Multiset.replicate`s. Cheap, and unbuilt because `414`'s kill condition said not
to build a configuration API for one corollary.

**`415`: built.** `Blindness.twoAtom_H` and friends are on disk, and
`Blindness.momentK_cap_bound_attained_mixed` is the witness. This lead is
closed.

## `423` — a Farkas step for `forensics/tightness.py`

The three-term sweep's residue reduces, after basis normalisation and
Pareto-minimality, to about thirty primitives, all of them non-negative
combinations of `Blindness.mass_charges_every_class` and positivity. Deciding
that mechanically is a small LP per candidate: *is `d` a non-negative
combination of the known facts?* With it the sweep would report only genuinely
new shapes; without it the output is a count. Nothing about it is conjectural,
only unbuilt — and `416` is the precedent for how fast that kind of lead closes
once someone takes it as a wildcard.

**`424`: built** (`forensics/farkas.py`), and it produced
`Blindness.Noff_add_onLineOrdinates_le_N` on its first run.

**`425`: closed.** `Blindness.Noff_add_onLine_charges_le_N` took the undecided
residue to `0`. The three-term sweep is now entirely explained by the inventory;
widening the shape again is the only way to ask it for more.

## `426` — let `equiv_check` read quantified statements

`equiv_check.facts()` matches the shape `(D : ZeroData) : …`, so every theorem
with a numeric parameter is invisible to it and to everything downstream —
`forensics/tightness.py`, `forensics/farkas.py`. `426`'s
`Blindness.momentK_add_Noff_le_momentK_succ` is the first find the apparatus
cannot then absorb. Instantiating such theorems at the small values the box
uses (`k = 1, 2, 3, 4`) before adding them to the inventory would fix it, and is
the same shape of work `416` and `424` turned out to be.

**`427`: built.** `farkas.quantified()`; the cone went `38 → 45` and the
undecided residue `35 → 19`. What remains is one theorem: a **sharpened ladder**,
`momentK k + c·N_off ≤ momentK (k+1)` with `c > 1` for `k ≥ 2`. The box says
`c = 3` holds; nothing is conjectural about it, only unproved.

**`428`: proved, and the coefficient is `2^(k−1)`, not `3`** —
`Blindness.momentK_add_pow_mul_Noff_le_momentK_succ`. The `c = 3` guess above was
read off a residue whose coefficients stop at `3`; the true one is exact and
tight at the mass-`2` atom. Undecided residue `19 → 14`.

## `439` — is `onCharge D 1` the five-class charge?

`Blindness.onCharge D 1 = D.Nsc + hauntedCount D + 3·oddAbove D + 2·evenOnAt D`
holds on all `40919` admissible profiles at masses `1..9` and is **unproved**.
Proving it needs the per-class case split `436` wrote, which is what
`Blindness.onCharge` exists to avoid — so the identity is worth having only as a
bridge, letting `430`'s and `437`'s class-form theorems be derived from the
family rather than proved separately. Nothing about it is conjectural, only
unbuilt.

**`440`: built** — `Blindness.onCharge_one_eq_class_charge`. `430`'s bound and
`436`'s equality case are now derived from the family, and their own case splits
are gone. This lead is closed.

## `445` — two leads from the claimed RH proof

Both are filed from a reading of `COMPARISON.md`'s sources, not from a theorem,
and neither is claimed. Grade: **parked, one question each**; no supplier on disk
for either.

**(a) Is M/S the right split?** W28's cold draft split the arithmetic past
`ZeroData` into **M** (free monoid, `Λ ≥ 0`, Euler product, explicit formula) and
**S** (Type I/II, level of distribution, short intervals), and read the Beurling
negative control as *"any route must consume S"*. The half of that reading the
claimed proof bears on held: Beurling systems have all of M, RH fails for them,
and the proof does need more than M. The half it does not bear out is the name of
the second bundle — its extra input is theta lifts, Galois representations and a
weakened Vandiver (`SURPRISES` `S240`), none of which is S. So the split may be
the wrong cut: *automorphic structure or not* separates Beurling systems from
`ζ` as well as *additive structure or not* does, and only one of the two is what
the one candidate proof used. **Kill condition:** if W28's draft or `FAILURES.md`
W32 already names an automorphic field inside M or S, the question is answered on
disk and this lead closes. Searched at `445` for `automorph` and `Galois` in
`forensics/W28_atom_interface_cold.md` and `FAILURES.md`: no hit — a statement
about those two files and those two words (`R28`).

**(b) Can a sign-only Dirichlet-series positivity argument say anything about
multiplicity?** The proof's endgame is Landau's theorem — a one-sided bound on a
weighted prime sum, through a non-negative Mellin integrand, giving a zero-free
half-plane. W16 found the prime side `β`-sensitive (`x^ρ = x^β e^{iγ log x}`);
that was Landau's *formula*, and this is Landau's *theorem*, the same family and
not the same tool. Every output of the theorem is a location statement. The
question is whether any variant — positivity of a weighted sum whose weight sees
`m(ρ)`, not only `β` — could bound `N⊛` or `momentK k`, which is what the
`NscStd` row's wall needs (`MAP.md` §5). **Kill condition:** if every
non-negative-coefficient argument factors through the zero-free region it
produces, so that multiplicity enters only through the residue at a pole, the
answer is no and this closes. Nothing here is conjectural, only unasked.

**`447` annotation on (b).** The readable edition of `lsernau/grh-lean` is an instance of
(b)'s kill shape: multiplicity enters its endgame **only through the residue at a pole**.
The residue is `(n(s) − n′(s)) / (φ(q) s (1 − s))` with `n` a sum of zero orders, it is used
only as `n(s) ≥ 0` and `n(ρ) = 0`, and the twists' `n′` is removed by the choice of `d`
(`COMPARISON.md` §8.5). That is one instance, not "every non-negative-coefficient argument", so
(b) stays open. It is graded **one confirming instance, unchanged otherwise**.

## `447` — borrowing from the shortened editions, compartment by compartment

Read against the compartment map (`COMPARISON.md` §9), at `lsernau/grh-lean`
`72fead10`, Apache-2.0 (a port keeps `NOTICE` and per-file attribution). The pins are Lean
`v4.35.0` and Mathlib `56a00585` against this repository's `v4.33.0-rc2` and `51e6992e`, 1,776
Mathlib commits apart, so every port is a re-check on our pin, never a copy. None is claimed.
Grades: **A** ready to try, closed compartment and a use on the board; **B** useful,
blocked by size or by a missing use; **C** no use here.

| compartment | ~tokens (itself / cone) | what it offers | use in this project | grade |
|---|---|---|---|---|
| endgame · `Lib/Analytic/EntireLFunction` + `Landau` | 56k / 113k for all of `Lib/Analytic` | residues of `L′/L` are zero orders (`tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt`); Landau's lemma for `IsPolar` transforms | **not new here:** `vendor/zeta23` already has the argument principle with zero orders (`Zeta23/Analytic/RectangleLogDeriv.lean`, `rectangleIntegral'_mul_logDeriv`, 21 `analyticOrder` sites), and `Zeta23.zeroMult` is Mathlib's `analyticOrderAt` (`Riemann/Zeta.lean`). The edition adds the same tie for Dirichlet `L(s, χ)` and Landau's lemma, and this project has no Dirichlet-`L` row. **Kill condition for an upgrade:** a row on the board that needs a sign argument on a transform with zero-order residues; none does today, so it stays here | **B** |
| endgame · `Lib/Analytic/PrimeNumberTheorem` | inside the 113k | crude zero-free region `re s ≥ 1 − l⁻²⁵`, a Tauberian step, growth near `re s = 1` | none on the board: no row consumes a zero-free region | **C** |
| endgame · `Lib/Analytic/QuadraticTwist`, `PolyaVinogradov` | inside the 113k | zero density for quadratic twists in a box; Pólya–Vinogradov | none on the board; a candidate supplier for W28's bundle **S** question (`445`(a)), only as an example of an additive input the proof *does* use | **C**, a note for (a) |
| endgame · `New/Reduction/Zeros` | 12k / 119k | the one-sided criterion | the shape of a plucked check: the criterion's one-sided bound left open as a hypothesis, as `Riemann/RH.lean` leaves `h` open. **Done at `447`**: built alone under a `9 GB` cap, the six lemmas on the three standard axioms (`COMPARISON.md` §8.4) | **done**, an audit target, not a borrowing |
| reduction · `MainInequality`, `Data/Existence` | 79k / 7.5M | the two inputs the endgame takes from the rest: `star_inequality` and `eventually_exists_data` | none to borrow; the plucked check cuts below them, at the criterion's hypothesis | — |
| Theorems A, B, C; `Lib` theories | 0.7–4.4M / 1.8–7.1M | theta lifts, Selmer groups, Galois representations, Shimura varieties | none: no row of the ledger is automorphic. Checked one file at a time if at all | **C** |
| Hadamard, `ξ`, `ξ′`, `N(T)`, explicit formula over zeros | — | **absent from both editions**: every hit of a case-insensitive grep over both `src/` trees is accounted for (`COMPARISON.md` §9.4) | `Riemann.xiPrimeFamily` stays an axiom with no construction | — |

**Might-mean (`447`):** the one closed compartment of the proof is the half this project
already owns in another form, the argument principle with zero orders, so the proof and this
project meet at the residue and nowhere else.

## `448` — after the proof: the family, the ladder, and a property ledger

Filed from the orientation in `COMPARISON.md` §10, from the editions on disk, and from Joop's
idea and plan of 2026-11-27. **None is claimed.** Grades: *established* means the classical fact was
checked here or read in a primary or tertiary source named beside it. `[RECALL, UNVERIFIED]` means
from memory, not confirmed in a source this session. *Conjecture* means a mapping put forward to be
tested. Each lead's kill condition was stated before anything was run (`R12`), and a kill is
container-local.

### (a) Reach across the `L`-function family

**Question.** The squeeze needs two things, a **positivity** (a Dirichlet series with non-negative
coefficients whose poles are the zeros in question) and an **integrality** (the theta-side divisibility of
§10.3). Moving from `ζ` and Dirichlet `L` to the wider family, which of the two breaks first?

**What the proof does, read.** The edition's positivity is `λ(n) = Λ(n)(1 − (n/d)) ≥ 0` on
`n ≡ 1 mod q` (`COMPARISON.md` §8.5, **[read]**). **[checked here: arithmetic]** Since
`Σ_{χ mod q} χ(n) = φ(q)·1_{n ≡ 1 (q)}`, `φ(q)λ(n)` is the `n`-th coefficient of
`Σ_χ (−L′/L(s, χ)) − Σ_χ (−L′/L(s, χ·(·/d)))`. This is the log-derivative of a **ratio of norms**: the
product over all `χ` mod `q`, which is the Dedekind zeta of `ℚ(ζ_q)` up to Euler factors at `p | q`,
over its twist by `(·/d)`. That is why the residue is `n − n′` and why `d` is chosen to make `n′ = 0`
in the box. So positivity here is recovered by a norm (the sum over `χ`) and a sign
(`1 − (n/d) ≥ 0`). The reading as norms is **[inferred]**, from the read definitions.

**The family, as positivity tools.**
* The product over `χ` is a Dedekind zeta: `∏_{χ mod q} L(s, χ*) = ζ_{ℚ(ζ_q)}(s)` over the primitive
  characters inducing the `χ`. **[RECALL, standard]**
* Rankin–Selberg: `−L′/L(s, π × π̃)` has non-negative coefficients for unitary cuspidal `π`
  on `GL(n)`, at least at unramified primes. **[RECALL, UNVERIFIED]** Its pole at `s = 1` is simple.
* **The isobaric trick.** Let `Π = 1 ⊞ π`. Then `L(Π × Π̃) = ζ · L(π) · L(π̃) · L(π × π̃)`.
  **[checked here]** This is `(1 ⊞ π) × (1 ⊞ π̃) = 1 ⊞ π̃ ⊞ π ⊞ (π × π̃)`. Its log-derivative has
  `p^k`-coefficient `log p · |1 + Σ_i α_i(p)^k|² ≥ 0` at unramified `p`, because for unitary `π` the parameters of `π̃` are the conjugates `ᾱ_i(p)`,
  and it contains `L(π)` as a factor. That is de la Vallée Poussin's `3 + 4cos θ + cos 2θ` idea grown into a
  product. It is attributed to Goldfeld–Hoffstein–Lieman (appendix to Hoffstein–Lockhart, Ann. of Math.
  140, 1994). **[RECALL, UNVERIFIED]**: the Wikipedia *Siegel zero* page, fetched this session, does not name it.

**The hypothesis to test.** Positivity can always be recovered (by norms, Rankin–Selberg and
isobaric sums), and **integrality breaks first**. That is, the obstruction to GRH for `L(π)` by this method lies on the
theta side and not on the Landau side.

**Kill condition, stated first.** The hypothesis dies, for that container, if some family member
(the first test is `L(f)` for a holomorphic newform on `GL(2)`) fails at the positivity step itself.
That happens if no non-negative combination containing `L(π)` has a twisted part `n′` that can be removed
as the edition removes it, by a zero-density count for twists in a box
(`exists_entireL_quadTwist_ne_zero`, Pólya–Vinogradov). Then positivity breaks first. **First check:**
what that twist step needs, read in the endgame compartment (126k tokens, it fits), and whether
`L(Π × Π̃)` has it. **Grade: parked, one question; no supplier on disk.**

### (b) The Cayley–Dickson ladder of theta squeezes (Joop's idea)

**The established parts.**

| rung | algebra | integral order | norm-form theta (counts `r(n)`, `n ≥ 1`) | `Σ r(n) n^{−s}` | dual pairs |
|---|---|---|---|---|---|
| ℝ | ℝ | ℤ | Jacobi `θ₃ = Σ q^{k²}` | `2ζ(2s)` (that is `ζ`, at `2s`) | type I over ℝ: orthogonal–symplectic |
| ℂ | ℂ | ℤ[i] | `r₂(n) = 4 Σ_{d|n} χ₋₄(d)` | `4ζ(s)L(s, χ₋₄) = 4ζ_{ℚ(i)}(s)` | type I over ℂ: unitary pairs |
| ℍ | ℍ | Hurwitz quaternions (Hurwitz 1919) | `24 σ_odd(n)`; for the Lipschitz order `ℤ⁴`, Jacobi's four-square theorem `8 Σ_{d|n, 4∤d} d` | `24(1 − 2^{1−s})ζ(s)ζ(s−1)`; Lipschitz `8(1 − 4^{1−s})ζ(s)ζ(s−1)` | type I over ℍ: quaternionic pairs |
| 𝕆 | 𝕆 | Coxeter's integral octonions, a rescaled `E₈` | `240 σ₃(n)`, so `Θ = E₄` | `240 ζ(s)ζ(s−3)` | no type I pair; exceptional dual pairs (magic square) |
| 𝕊 | sedenions | — | not a composition algebra | — | — |

*Checks and sources for the table.*
* **[checked here, by brute-force lattice counts]** All the theta columns. `r₂` for `n ≤ 12`. The
  Lipschitz and Hurwitz counts for `n ≤ 12`. The `E₈` counts `240, 2160, 6720` for `n = 1, 2, 3` (norm `2n` in the
  even coordinates, so norm `n` for integral octonions). The two Euler-factor identities, as
  Dirichlet convolutions for `n < 200`.
* The `ζ(s)ζ(s−1)` rows are exact only **with the factor at 2** shown, and the ℤ row is `ζ(2s)`, not `ζ(s)`.
  The theta function of a lattice is a weight-`dim/2` modular form, and Θ(Hurwitz) is a level-2 form of
  weight 2. The source for Θ(Hurwitz) is Wikipedia *Hurwitz quaternion*, rev. `1375286404`: *"24 times the
  sum of the odd divisors"*, `2E₂(2τ) − E₂(τ)`.
* **Hurwitz 1898**, *Über die Composition der quadratischen Formen von beliebig vielen Variabeln*,
  Gött. Nachr. 1898, 309–316: composition only in dimensions 1, 2, 4, 8. The Hurwitz *order* is a
  different work, *Vorlesungen über die Zahlentheorie der Quaternionen* (1919). Both citations come from
  Wikipedia (*Hurwitz's theorem (composition algebras)* rev. `1357759167`; *Hurwitz quaternion*);
  the papers themselves were not opened.
* **The integral octonions are a rescaled `E₈`** (minimum norm 1 against 2): Wikipedia *E8 lattice*,
  rev. `1374879442`. The attribution to Coxeter (*Integral Cayley numbers*, Duke Math. J. 13, 1946) is
  **[RECALL, UNVERIFIED]**: the page fetched does not cite it.
* **Howe's dual pairs.** Introduced in Howe 1979 (Proc. Sympos. Pure Math. 33, Part 1). Type I pairs are
  built from a division algebra `D` with involution and a hermitian and a skew-hermitian form
  (Wikipedia *Reductive dual pair*, rev. `1383895745`). Over ℝ the division algebras are ℝ, ℂ and ℍ
  (Frobenius), which gives the three rows. Howe duality for **quaternionic** dual pairs was completed by Gan–Sun
  (2017), after Gan–Takeda (JAMS 29, 2016) for the orthogonal–symplectic and unitary pairs (Wikipedia *Theta
  correspondence*, rev. `1387914503`). That result is local and says nothing about integrality.
* **The octonions through the Freudenthal–Tits magic square** (Tits 1966; Wikipedia rev. `1351313031`:
  every exceptional Lie algebra except `G₂` appears in it). The **Gan–Savin exceptional theta
  correspondences** (for example the dual pair `G₂ × PU₃(D)`, and minimal representations) are
  **[RECALL, UNVERIFIED]**: the magic-square page fetched does not mention them, and no Gan–Savin paper was opened.
* **The proof sits on the ℂ rung.** Its prototype is `ℤ[i]` theta (`COMPARISON.md` §10.3), its lifts run
  between unitary groups, and its integrality comes from CM. **[secondhand, consistent with the edition's
  node names]**

**The mapping, graded conjecture.** Each step up the ladder loses one property, and the conjecture
matches each loss to a change in the arithmetic.

| step | lost | matched with (conjecture) |
|---|---|---|
| ℝ → ℂ | order | losing positive coefficients (the squeeze's positivity must then be recovered, as in (a)) |
| ℂ → ℍ | commutativity | GL(2), through quaternion algebras: Eichler's theta series of quaternion orders, Jacquet–Langlands (1970, LNM 114, §16; Wikipedia rev. `1292421037`) |
| ℍ → 𝕆 | associativity | the exceptional groups |
| 𝕆 → 𝕊 | composition (Hurwitz) | the end of the method |

**The conjecture.** The squeeze runs on dual pairs over composition algebras, rung by rung. The ℂ rung
gives the claimed proof for Dirichlet `L`. The ℍ rung would reach GL(2) through quaternion algebras, and
the 𝕆 rung the exceptional theta correspondences. It stops at the sedenions, where Hurwitz's theorem
ends composition. **The open crux:** whether the integrality and covolume bookkeeping of §10.3
survives non-commutativity. Over ℍ, ideals are one-sided, class numbers count left (or right) ideal classes,
and a matrix of lifts has entries in a non-commutative order. Divisibility by `p^a` of a product needs a two-sided
ideal to make sense as stated.

**An observation from the edition, [read as docstrings, not traced].** The ℍ rung already appears
*inside* the proof, as a tool:
* `New/Spanning/Multiplicities/EqualMultiplicities.lean`: *"the analogue of the Jacquet–Langlands
  correspondence for a quaternion algebra that is ramified exactly at the real places"*;
* `New/Determinant/Exchange/OneSquare.lean`, which cites Chan, *Period identities of CM forms on
  quaternion algebras* (2020), and Kudla's seesaw pairs;
* `New/Determinant/Exchange/ExplicitMatching.lean`, which cites Böcherer–Schulze-Pillot on theta series of
  quaternion algebras (1991).

A grep for `octonion`, `E8` and `Arakelov` over both editions' `.lean` files returns zero files.

**Kill condition, stated first.** The ladder **stops at ℂ**, in the container of Hurwitz and
maximal quaternion orders, if check (2) finds no integral normalisation of quaternionic theta lifts
with multiplicative `p`-adic divisibility under composition. That would be no analogue of `A_n ∈ ℤ` and
`p^a · p^b → p^{a+b}`. The ladder stops at ℍ if check (3) finds exceptional theta lifts with no
integral structure. Either is a stop at a rung, not a death of the whole idea.

**Three concrete checks.**
1. **Where, in the Lean, the unitary dual pairs and the CM integrality enter.** It must fit one
   compartment plus the map (`COMPARISON.md` §9.3). Starting points: 101 readable files match
   `dual pair`, `DualPair` or `seesaw`, among them `Lib/DiscreteSeries/Theta/LocalCorrespondence`. The CM
   background node is 565k tokens itself and 3.2M with its cone, so this is a file-level read against
   statement-only cones. The property ledger (c) is the tool that answers it.
2. **Quaternionic dual pairs over Hurwitz orders.** Do they have integral theta lifts with the needed
   divisibility? Literature first (Eichler; Böcherer–Schulze-Pillot; Chan 2020, all **[RECALL]** until
   opened). Then a numeric toy: the Hurwitz analogue of `T_n`, with
   `Σ_{λ ∈ Hurwitz} λ^n e^{−π|λ|²}` taken in ℍ, its vanishing pattern and its denominators.
3. **Are exceptional theta lifts integral at all?** Literature only at first (Gan–Savin, minimal
   representations). **[RECALL, UNVERIFIED]**

**Grade: conjecture, with the established rows checked. Not claimed.**

### (c) The property ledger: a planned programme (planning only; the work is the next session's)

**What it is.** For each part of the proof, first each compartment of §9 and then each key
declaration, the **number properties it relies on**, and which **ladder steps it survives**. The parts that
do not survive are then either **substituted** or **checked for need**.

**The properties (columns).**
* commutativity (`CommRing`/`CommMonoid` against `Ring`/`Monoid`);
* order and positivity (`LinearOrder`, `OrderedField`, `StarOrderedRing`, the `positivity` tactic);
* integrality and unique factorisation (`IsDomain`, `IsDedekindDomain`, `UniqueFactorizationMonoid`,
  `IsIntegral`, `IsIntegralClosure`);
* CM structure (`IsCMField`, imaginary quadratic fields, complex conjugation as an automorphism);
* archimedean size bounds (`Archimedean`, norms and absolute values, `IsAbsoluteValue`);
* finiteness of class numbers and of units (`Fintype (ClassGroup _)`, the Dirichlet unit theorem);
* characteristic zero, completeness, and others as they turn up.

**The ladder columns.** For each property, whether it survives ℝ → ℂ (order lost), ℂ → ℍ
(commutativity lost), ℍ → 𝕆 (associativity lost) and 𝕆 → 𝕊 (composition lost).

**Three editions, matched.** Alpöge's release (175,187 files, 17.4M lines, cached in parts here and not
extracted, `COMPARISON.md` §8.3), the readable edition (477k lines) and the compact edition (112,827
lines by `wc -l`, of which 76,149 are code, which is the "76k"; §8.1). Declarations are matched across
editions **by name and by statement**, through a normalised statement hash. Names alone fail, because
Sernau's editions renamed the objects (§9.1). The point of three editions is that a bigger edition may
already hold a substitute proof of the same lemma that uses fewer properties.

**Method, in two passes.**
1. **Source pass, the first approximation, with no build.** Read each declaration's binders for
   typeclass assumptions (`[CommRing R]`, `[LinearOrder α]`, `[IsDomain R]`, …) with the explorer's
   parser (`tools/explorer`, `446`/`447`), and propagate them up the [parsed] cones. **Its limit, stated:**
   it misses every property used through a *concrete* instance. Examples are `mul_comm` on `ℂ`, `ring`,
   `norm_num`, `positivity` and `linarith` on `ℝ`, and instances found by unification. On a tree like this one
   those are most of the uses. The parsed cones also undercount (`447`: dot notation, `-dot k`). So the source
   pass is a lower bound on what each declaration relies on, and it must be labelled as one.
2. **`.olean` pass, the exact one.** Instances are constants, so each declaration's elaborated type
   and value name exactly the instances it depends on (`Complex.commRing`, `Real.linearOrder`, …).
   Read them off per declaration, map each instance constant to the property it provides through its
   class, and close over the declaration graph.

**Tools it needs.**
* **lean-pluck**, `~/Projects/lean-pluck`, its `DESIGN.md` (*"streaming and plucking for big Lean 4
  developments"*, design draft of 2026-11-24, at commit `13fc7ef`). It is the survey this programme builds on.
  It is **local only**: `git remote -v` prints nothing, so this public repository cites it by path and commit
  and cannot link it. Its phase 1 (record, pluck, verify) ran on this repository (`DESIGN.md` §10). **Streaming**
  (refcounted, bounded-disk compilation) is its phase 2, and **unbuilt**. **Instance and attribute
  extraction** (its §11.1 `attribute` relation) is phase-3 extractor work, also **unbuilt**. Both are on
  this programme's critical path.
* The explorer's source parser, extended to emit binder classes per declaration. This is new and small.
* A table that maps classes to properties. It is hand-written, reviewed and versioned like `tools/metric.json`.
* A statement normaliser for matching across editions, the explorer's `-statements` output plus a hash.

**Milestone 1: the first test target of the streaming/plucking engine.** The ledger suits streaming
because each compartment, or each file, is processed on its own. Pluck one declaration and its
dependency cone, read off the typeclass instances, emit one small record, and move on. Memory stays
bounded and the records merge.
* **Target:** the **endgame compartment** of the readable edition. It is closed under imports, 126k
  tokens with its cone, and already plucked and axiom-checked under a `9 GB` cap at `447`.
* **Measure of success:** the property ledger of the endgame, **built by streaming**, declaration by
  declaration, is **identical** to the ledger from a **whole-compartment pass** over the same `.olean`s,
  one environment loaded at once. Identical means the same records, the same instance sets and the same
  property columns.
* **Positive control (`R17`)**, because "stream = whole" tests the engine and not the ledger. Inject one
  declaration whose only use of commutativity is a concrete `mul_comm` on `ℂ`. The `.olean` ledger must
  flag it, and the source pass must miss it (the known limit, shown). Inject one declaration with a
  `[CommRing R]` binder used nowhere. Both passes must show it, and the "really needed?" step must flag it as
  removable. If either control fails, the ledger is not trusted, whatever the stream-against-whole
  comparison says.
* **Then:** Theorems A, B and C, file by file, against statement-only cones (§9.3). Then the three-edition match.
  Then substitution or need checks for every part that does not survive ℂ → ℍ. That last step is check (1)
  of (b), answered mechanically.

**Kill condition for the programme, stated first.** If the `.olean` pass on the endgame shows
that almost every declaration depends on `CommRing ℂ` or `LinearOrder ℝ` through Mathlib's basic analysis,
the commutativity column carries no information at this grain. Then the ledger must run at the grain of the
*arithmetic* objects (the orders, lattices and forms) and not of the scalars, and milestone 1 is redesigned
before it is scaled.

**Grade: planned. Nothing here has been run.**

**Might-mean (`448`):** the proof is the ℂ rung of a ladder whose next rung is already used
inside it as a tool, so the question after the proof is not *what else* but *one floor up*.

## `449` — after the second proof: discharge `h`, cash the RH-conditional literature, and the slice as the borrowing unit

### (a) Discharge `h : RiemannHypothesis` by a build, not an axiom

Install a toolchain, build `~/oai-erh-slice` (`COMPARISON.md` §11.3), and check `#print axioms` and comparator on it.
Then pick **one** route. Route 1: bump this repository to `v4.34.1`/Mathlib `d13f23b` and import the slice, so that
`certified_nsc` under `h` becomes a theorem with three axioms. Route 2: keep `h` and add a separate, pinned
`audit/rh_discharge` package that imports both, so that the main tree's toolchain does not move. Route 2 keeps the cost off
everything else. **Kill condition:** `RiemannHypothesis`'s definition or the closure of `riemannZeta` differs between
`51e6992e` and `d13f23b`. Check that with a `git diff` over the dependency closure first, which §2 did only for five directories.
**Grade:** mechanical; the risk is build time and the Mathlib bump.

### (b) The RH-conditional rows: Bui–Heath-Brown's `19/27`

Under `h`, the literature's simple-zero proportion `19/27 = 0.703704` (arXiv:1302.5018) is a `NscStd` row above
`0.6725`. In this repo it would be a `Gaps.lean` `Prop` carrying the BHB13 constant, conditional on `h`, never an axiom
(`R5`). Before that, `R11`: fetch the displayed theorem and its hypotheses, and confirm that "RH alone" means
`RiemannHypothesis` and not RH plus a pair-correlation input. **Kill condition:** BHB13's statement needs anything
beyond RH. Then it is a `C`-grade row and stops here.

### (c) The missed unconditional row: Knausgård's `0.67353`

arXiv:2610.08965 (2026-10-06), with Lean at `github.com/kristianmk/839` built on Alpöge–Furman's library. Its three
extra axioms each assert that a search program returned `true`. In this project's terms those are garbage rows
(`R5`), and the honest form is three `Prop`s in `Gaps.lean` together with a guard script that reruns the search. **Kill
condition:** the search is not reproducible on this machine in a session's budget, or the axioms say more than "the program
returned `true`". **And the process lesson:** step 1 of the cycle (the arXiv preview) has not run since the RH release. This
paper is two months old and touches the `NscStd` row directly.

### (d) The slice as the unit of borrowing (supersedes the shape of `447`'s plan for this tree)

`tools/oai_slice.py` takes any root module of the OpenAI tree and outputs its Mathlib-only cone. Its four natural roots are
the inputs of `critical_line_of_comparison` (§11.2). The **skeleton** (40 modules, 5.7k lines, about 90k tokens) fits in one
session's context: it is the first compartment to read in full and, after (a), to build. Next is `PrimeTarget` (34k lines).
It is the analytic half, the project's own trade, and the place to check the excess direction against `Blindness`. Mapping
by `tools/explorer` with a `-src` spec for this tree, as `447` did for Sernau's edition, would follow. **Kill condition for
"more manageable":** none needed; the measure is the table in §11.2.

## `450` — bridges still missing between the three trees' headline statements

All of these go in `Riemann/Trees.lean`, on this repository's pin, with nothing imported across pins (`CROSSREF.md` §4–§5).

* **(a) `DirichletLZerosOnLine → DirichletLNonvanishingRightOfHalf`, and back.** Forward: right of `1/2` and left of `1`
  is the strip, and `Re s ≥ 1` is Mathlib's nonvanishing (`LFunction_ne_zero_of_one_le_re`). Backward: it needs the
  functional equation (zeros at `Re s < 1/2` reflect). **Kill condition:** the functional equation for imprimitive `χ` is
  not on this pin in a usable form. Then it costs a primitive reduction first.
* **(b) `CriticalLine → RiemannHypothesis` on this pin.** Port OpenAI's `Rational.lean` (93 lines). It needs
  `NumberField.dedekindZeta ℚ = riemannZeta` on `Re s > 1`, and the trivial-zero bookkeeping. With (b),
  `Trees.lean` shows by its own proof that OpenAI's top statement gives the exact `Prop` that `Riemann/RH.lean` takes as `h`.
  **Kill condition:** none; only cost.
* **(c) `OaiGRH ↔ PrimitiveDirichletLZerosOnLine`.** The reverse direction needs zeros off the strip to be OpenAI's trivial
  zeros exactly. That is the functional equation again, plus their `q = 1` convention, which counts `ζ`'s pole-adjacent
  `0` differently from `χ ≠ 1` even.
* **(d) A guard.** A `forensics/trees_check.py` that re-hashes the three `Statements` and challenge files in
  `~/riemann-trees` and checks them against `Riemann/Trees.lean`'s verbatim copies. Then a moved upstream statement turns a guard
  red instead of silently orphaning a bridge.

## `451` — the toolkit's open edges

* **(a) Prove `Trees.CyclotomicFactorization q` on this pin.** *(2026-12-16, `452`: **done**, as
  `Cyclotomic.cyclotomicFactorization`. The kill condition did not fire: OpenAI's Euler product for `ζ_K` ported in 160 lines.)* Then `oaiGRH_of_erh` needs no hypothesis but ERH. The
  identity is classical (Washington, *Cyclotomic Fields*, Thm 4.3, [RECALL, UNVERIFIED] on the number). The Lean work
  is the Euler product of `NumberField.dedekindZeta` over the primes of `ℚ(ζ_q)` and the splitting of `p` in it (its
  order `f` mod `q` for `p ∤ q`), then matching each local factor `(1 − p^{−fs})^{−g}` with `∏_χ (1 − χ*(p) p^{−s})`.
  **Kill condition:** the Euler product of `dedekindZeta` itself is absent on this pin and costs more than a session. Then
  the route goes through OpenAI's Hecke continuation instead (`exists_heckeLFunction`), by a port at their pin.
* **(b) Hecke and Artin, restated.** Copy `IsLFunction`, `HasHeckeEulerFactors` and `HasArtinEulerFactors` verbatim into
  `Trees.lean`, as the GRH and ERH statements were, so that §1.1's last two rows have a landing pad.
* **(c) `R11` on §1.3.** Fetch the displayed theorems for each [RECALL] row before any of them is used. Start with BHB13,
  whose hypotheses decide `LEADS 449`(b).

## `452` — after the low-hanging fruit

* **(a) Landau, `ζ_K(s) ≠ 0` on `Re s = 1`, general `K`.** *(2026-12-17, `453`: **done**, as `Landau.continuation_ne_zero_of_re_eq_one` in `Riemann/TreesLandau.lean`. The kill condition did not fire: the trivial character needs no Tate's thesis, only `Cyclotomic.euler` and Mathlib's residue.)* This closes T4 for every `K`. Alpöge's tree has the `3-4-1`
  inequality for Hecke L (`GroundTheory.Global.HeckeCharacter.one_le_norm_dedekindZeta_pow_mul`,
  `TateThesis/NonvanishingPrimes.lean`), so a port should start there, not from scratch. A regex search of OpenAI's index
  found no such statement. **Kill condition:** its cone pulls in Tate's thesis beyond a session.
* **(b) T5–T8 and the "proven, not formalised" table** (`TOOLKIT.md` §1.5) are past low-hanging. BHB13 (19/27) is the one
  with a ledger payoff and the one most likely to hide an error.

## `454` — Beal

* **(a) Build OpenAI's abc at their pin.** `Beal.beal_bounded_of_abc` is only as good as `OaiABC`. Slice
  `OAI/NumberTheory/ABC/Main.lean` as `449` sliced ERH, and check its `#print axioms` and the comparator statement.
  **Kill condition:** its cone reaches beyond `OAI/NumberTheory/{ABC,Vojta}` into most of the release, which would cost more than a session.
* **(b) Per-signature finiteness.** Darmon–Granville (Faltings) is out of reach; the abc route above already
  gives the uniform bound conditionally.
* **(c) Build OpenAI's Beal at `d8a83e95`.** *(2026-12-17, `455`: **done**. The slice is 925 modules and 176k lines, Mathlib-only. `lake build` exit 0. The four top theorems print the standard three axioms, and the comparator `def` text is identical. The kill condition did not fire. Next: an independent kernel recheck (`lean4checker` or nanoda) of the built `.olean`s.)* This one comes before (a). `OAI.NumberTheory.Beal.conjecture` is the headline, at Lean
  `v4.34.1` with 655 files. Check its `#print axioms` and that the comparator statement is the one in `Beal.oaiBealConjecture`.
  Then `fermatLastTheorem_of_beal ∘ bealConjecture_iff.1` gives a route to Fermat's Last Theorem that does not go through modularity, checked by the kernel but resting on their Lean.
  **Kill condition:** the cone is most of the release, or the toolchain cannot be installed without root.

## `455` — after the Beal build

* **(a) Recheck with a second kernel.** Their comparator JSON says `"enable_nanoda": false`. Run `lean4checker` (or nanoda) over
  `~/riemann-trees/oai-beal` so the trust rests on two kernels, not one.
* **(b) Read the spectral inequality.** *(2026-12-17, `460`: **first read done** by a delegated reader, `audit/oai_beal_spectral_report.md` [secondhand]. In brief: an effective Diophantine-approximation inequality on `ℙ¹` over Galois CM fields, with p-adic "jets" and a tensor-"price" calculus. It has no modularity and no Baker. It yields an abc-for-powerful-numbers bound (`Cyclic/Rational.c4_lt`: coprime `T = U ± V`, all 4-full, forces max `< 2^74`). That bound is stronger than published mathematics. The next check is a numerical test of `Spectral.inequality` on small inputs.)* `OAI.NumberTheory.Beal.Spectral.inequality` is 150,400 of the cone's 176,129 lines
  and carries every large signature family. Map its sub-lemmas as `450` mapped ERH's; this is where any insight, or any gap, sits.
* **(c) Port the elementary families.** `exclude334` (Eisenstein, ~700 lines) and `exclude344` (QuarticCube, ~600) are free of
  the spectral inequality. Porting them would leave `Route.bealConjecture_of_families` with four hypotheses.
* **(d) Cheapest consequences** (`CONSEQUENCES.md`): Artin via Hooley from ERH; weak Hall and non-Wieferich from abc.

## `456` — Collatz

* **(a) Terras–Everett in full.** *(2026-12-17, `457`: **done**, `Collatz.tendsto_density_drops`. The kill condition did not fire: no Chernoff bound was needed, since the generating function `(1+x)^k` at `x = √3/√2` gives the tail directly.)* Density 1 of finite stopping time. `iterate_T_two_pow_mul_add` and `density_drops` are
  in place. What is missing: parity vectors of length `k` are uniform over residues mod `2^k` (a bijection, Terras), and a
  binomial tail bound, so that the fraction of vectors with `#odd > k · log 2 / log 3` tends to 0. Mathlib's coverage of
  binomial tails decides the cost. **Kill condition:** a usable Chernoff/Hoeffding bound for binomial counts is absent.
* **(b) Tao 2019** is a formalisation project, not a session.

## `457` — after Terras–Everett

* **(a) A rate.** *(2026-12-17, `458`: **done**, `Collatz.card_not_drops_le_rpow` with `δ = log(1/ρ)/log 9 ≈ 0.0158`. This is not optimised: the `8^k` term comes from the crude `T^k r ≤ 2^k r`.)* The proof gives non-dropping `≤ ρ^k X + ρ^k 2^k + 8^k` with `ρ ≈ 0.966`. Optimising `k ≈ c log X` would
  give a power saving, `#{n < X : n does not drop} ≪ X^{1-δ}`, for an explicit `δ`. That would be a short addition.
* **(b) Toward Tao.** Next layers, in order: Allouche/Korec-type bounds (almost all orbits go below `n^θ`, `θ < 1`), then
  Tao's `f(N) → ∞`. Each needs the 3-adic distribution of `Syr^n`. That is a project, not a session.

## `458` — after the rate

* **(a) Almost all orbits go below `n^θ`** *(2026-12-17, `459`: **done** for `θ = log₂(15/8) ≈ 0.907`, `Collatz.tendsto_density_goesBelow`. The affine bound is in, `iterate_T_affine`, and `δ` is now `≈ 0.048`.)* (Allouche 1979, Korec 1994 `θ > log 3/log 4` [RECALL]). The same machinery
  with `k ≈ α log₂ n` gives some `θ < 1` (a heuristic `θ ≈ 0.9`). Its limit is the crude `T^k r ≤ 2^k r`. The exact form
  `2^k T^k r = 3^j r + s` (Terras's affine formula) would sharpen both this and `458`'s `δ`.

## `459` — after orbits below `n^θ`

* **(a) Lower `θ`.** *(2026-12-17, `460`: **done to Korec's exponent**, every `θ > log 3/log 4`, `CollatzTheta.lean`, delegated.)* The tail used the fixed tilt `x = √3`. A free tilt `x = 3^s` with the optimum chosen per `θ` would
  approach Korec's `log 3/log 4 ≈ 0.79` [RECALL, UNVERIFIED]. This is mechanical: the identity `(1+x)^k` already allows any `x`.
* **(b) Tao.** Unchanged from `457`(b). *(2026-12-17, `460`: **started**, see `460` below.)*

## `460` — Tao, layer 1 in; what is next

The chain is `SyracFourierDecay` + Lemma 2.1 + bridge ⇒ `TaoAlmostBounded` (`CONSEQUENCES.md`). In order:
* **(a) Syrac's distribution is consistent.** `Syrac(ℤ/3^n) mod 3^m` has the law of `Syrac(ℤ/3^m)`. This is a reindexing of
  the geometric product, and needs the summability of `syracChar`'s weights first (they sum to `1`; checked numerically only).
* **(b) Fourier decay** (`SyracFourierDecay`). Tao's renewal argument. This is the hard core and will take several sessions. Before attempting it,
  check Tao's exact statement and numbering against the paper; the Props here are [RECALL].
* **(c) Mixing ⇒ the theorem.** Fourier inversion on `ℤ/3^n` gives total-variation mixing, then Tao's stabilisation and
  first-passage arguments. It is long, but elementary given (b).
* **(d) The Syracuse analogue of `457`.** `Syr^n N ≈ (3/4)^n N` for most `N`. This is the first-passage input, and it is cheap:
  the same generating-function trick, with geometric weights in place of fair coins.

## `461` — Fourier decay: the route, as read

The source is Tao arXiv v7, §7. A delegated reader covered §7.1–7.2 directly; §7.3 (holding time) and §7.4 (maximal expression) are **unread**.
* **(a) Pairing and Lemma 7.2.** *(2026-12-17, `462`: **identity done**, `chiT_pair`, `norm_pairSum_one`. Iterating it into Tao's (7.5), `|S_χ| ≤ E Π_j |f_j|`, is still open. In our recursive form that is an induction on `n` with a majorant `Ψ_n(ζ)`, and it is the next step.)* `b_j = a_{2j-1} + a_{2j}`. Conditioned on `b_j = 3`, the pair is `(1,2)` or `(2,1)`, each with probability
  `1/2`, so the factor is `½(χ(5x) + χ(7x))`, whose norm is `|cos πθ|`. Then `|S_χ(n)| ≤ E exp(−ε³ · #white points with b_j = 3)`.
  This is formalisable now. The cosine identity is elementary, and the conditioning is a finite reweighting.
* **(b) The black set is a union of separated triangles** (Lemma 7.4). It rests on the identities `θ(j+1,l) ≡ 9θ(j,l)`,
  `θ(j,l−1) ≡ 2θ(j,l)`, `|θ(j,l)| ≤ |θ(j+1,l)| + 4|θ(j,l−1)|`. The identities are cheap; the proof's Cases 2–3 are unread.
* **(c) Prop 7.3, the renewal estimate.** A two-dimensional renewal walk with mean slope `4 > log 9/log 2`
  leaves black triangles through the horizontal side. This is the hard core and needs a full read of §§7.3–7.4 first.

## `463` — §7 read in full; where the wall is

§7 was read from the arXiv v7 PDF (`pdftotext`, local only; the paper is not committed).
* **(a) Lemma 7.4** (the black set is a disjoint union of separated triangles). It is **deterministic** and all its cases have been read:
  the identities (7.12)–(7.15), "weakly black" rules (i)–(iii), the strip bound (7.16), the corner construction `(j*, l*)`, and Claim (*) in
  three cases. It is formalisable with integer and real inequalities only. **Next.**
* **(b) §7.3**: the holding time `Hold` (first `j` with `b_j = 3`, then `(j, b_{[1,j]})`), Lemma 7.6 (exponential tail, mean
  `(4,16)`, non-degenerate), and Lemma 7.7 (the first-passage location is approximately uniform).
* **(c) §7.4**: `Q(j,l) = E Π exp(−ε³ 1_W(…))`, the recursion (7.35), and an induction on triangle size giving (7.36).
* **The wall.** (b) and (c) use Tao's Lemma 2.2: `P(v_{[1,n]} = L) ≪ n^{−d/2} G_n(c(L − nμ))` for lattice variables with
  exponential tails. That is a local limit theorem with Gaussian-plus-exponential decay, and it is not in Mathlib. The options are to formalise a
  Chernoff-type local bound directly, since the generating-function method of `457` might reach the 1-D case, or to state Lemma 2.2 as a Prop.

## `464` — Lemma 7.4 done for an abstract phase field; two pieces remain before Prop 7.3's probability

* **Done (`464`):** `black_triangle` in `Riemann/CollatzTaoBlack.lean`. Its hypotheses are `IsPhase θ` and a floor `|θ| ≥ δ > 0` on the strip.
* **Next, small: the instance.** Tao's `θ(j,l)` is the signed fractional part of `(ξ · 9^{j−1} · 2^{−(l−1)}).val / 3^n` in `ZMod (3^n)`.
  It is a phase field, and for `ξ ≢ 0 mod 3` it has `|θ| ≥ 3^{−n}` while `2j − 2 < n`. Both follow from `ZMod.val` arithmetic
  and the unit `twoInv`.
* **Next, small: separation as Tao states it.** Two distinct triangles are at box distance `> R`. This follows from `black_triangle`
  applied to a corner of each.
* **Then the wall (unchanged since `463`):** Lemma 2.2, the 2-D local limit theorem.

## `465` — the instance is done

* `tao_black_triangle`: Lemma 7.4 for Tao's `θ`. The "instance" item of `LEADS 464` is closed. `IsPhase` now asks for its two
  congruences only at `j ≥ 1`, because `×9` cannot be inverted mod `ℤ`. Tao uses `1 ≤ j ≤ n/2` only.
* Open: the separation bookkeeping, and the link from the pairing variable `u` of `norm_pairSum_one_le_of_white` to the
  grid point `(j, l)` (§7.4's change of variables). After that comes Lemma 2.2.

## `466` — `Q` as a frequency recursion

* `pairMaj_le_pairQ` gives Tao's `Q` in recursive form. At depth `k` the frequency is `red²ᵏ(ξ 2^{−B_k})`. By `sfr_red_red`, applied `k` times,
  its phase is that of `9^k ξ 2^{−B_k}`, the grid point `(k+1, B_k + 3)`. `white_iff_taoθ` covers depth 0.
* Next: the depth-`k` version of `white_iff_taoθ`. It says `pairQ` unrolled `K` levels equals `E Π_k (1 − (ε²/2)·1[b_{k+1} = 3, (k+1, B_k+3) white])`.
  That is Tao's (7.34) over the random walk `(j, B_j)`. Then Prop 7.3 needs: a walk crossing `≥ c·n` triangles hits a white
  `b = 3` point with positive probability at each crossing (Lemmas 7.6/7.7). Those use Lemma 2.2.

## `467` — the deterministic and algebraic parts of §7 are complete up to (7.35)

`norm_chiT_le_QG`: `|χ_n(ζ)| ≤ QG ε (taoθ n ζ) (n/2) 1 3`, where `QG` is Tao's grid recursion. All of §7 that does not involve probability is now in Lean:
pairing, Lemma 7.2, the black triangles, and `Q`. **What remains is Prop 7.3's induction (7.36)**: `QG ≤ exp(−ε³·(#triangles crossed))`-type
bounds. These need the walk `(j, B_j)` to hit a white `b = 3` point near each triangle with probability bounded below
(Lemmas 7.6/7.7), and through them Lemma 2.2. Two possible routes:
* (A) Prove Lemma 2.2 in the 1-D special case needed for `B_j` (sum of i.i.d. Pascal(b) variables). This is a local limit theorem
  `P(B_j = L) ≪ j^{−1/2}`, and the tilting machinery of `457`–`459` may reach the Chernoff half of it.
* (B) A weaker, non-Tao decay: any white `b = 3` point along the walk gives a factor `1 − ε²/2`, so counting white points
  deterministically for small `n` gives explicit decay (compare `tao/char.py`).

## `468` — Lemma 7.6 done; Lemma 7.7 is the next target, through a 2-D local bound

* `Riemann/CollatzTaoHold.lean` holds the law of `Hold`, proved with generating functions. The technique: `hasSum_antidiagonal`, a Cauchy product for
  nonnegative series, and slice generating functions `(y³/4)R(y)^j`. It should carry over to the `k`-fold convolution `hold^{∗k}`.
* **Next: Lemma 7.7's input.** `Σ_k P(v_{[1,k]} = (j', s')) ≪ (1+s')^{−1/2} G(c(j' − s'/4))`. This is a Green's-function bound for
  the renewal process. The generating function of `hold^{∗k}` is `G(x,y)^k`, and `Σ_k G^k = G/(1−G)`, so the Green's function is a ratio of
  explicit rational functions in `(x, y)`. The `(1+s')^{−1/2}` decay is a saddle-point or local-limit statement. A Chernoff
  (exponential-tilt) bound would give the `G(c(j' − s'/4))` factor without the `(1+s')^{−1/2}`. That might be enough for a weaker
  Prop 7.3 (a power saving `n^{−c}` in place of `n^{−A}`).

## `469` — (7.35) proved; the analytic core of Prop 7.3 is what remains

The chain `|χ_n| ≤ QG = renewal over Hold` is formal, and so are the black triangles and the law of `Hold`. What remains of Tao's Prop 7.3 is Prop 7.8
(monotonicity of `Q_m`). It uses Lemma 7.7 (first passage) to get a white `b = 3` hit with probability `≫ 1` when the walk exits a triangle,
and Lemma 7.7 rests on Lemma 2.2. The `tsum_mul_tsum_conv` / `pk` machinery is the convolution calculus that a Chernoff version of 2.2
would need: `Σ_L pk m L y^L = R(y)^m` follows from `hasSum_antidiagonal`, and Markov gives `P(B ≥ t) ≤ R(y)^m y^{−t}`.

## `470` — the 2-D Green's function is 1-D, and its uniform bound is proved

* The `Hold` renewal's Green's function at `(j, s)` is `P(b_j = 3, B_j = s) = ¼ P(B_{j−1} = s−3)`, by independence of `b_j`. So Tao's
  Lemma 7.7 input (`Σ_k P(v_{[1,k]} = (j,s)) ≪ (1+s)^{−1/2} G(c(j − s/4))`) is a statement about the negative binomial
  `C(s−4, 2j−3)/2^{s−3}` alone. `pc_succ` gives the closed form, and `pc_succ_le` the `m^{−1/2}` factor.
* **Next: the Gaussian factor** `exp(−c(s − 4j)²/j) + exp(−c|s − 4j|)`. The ratio `C(n+1,k)/2^{n+1} : C(n,k)/2^n = (n+1)/(2(n+1−k))`
  is explicit. A product-of-ratios argument gives Gaussian decay away from the mode `n ≈ 2k`, and exponential decay beyond.

## `471` — Lemma 7.7's analytic input is proved

* Combined with `LEADS 470`, the `Hold` Green's function at `(j, s)` is `¼ P(B_{j−1} = s−3)`. By `pc_succ_le_gauss` this is
  `≪ j^{−1/2}(e^{−c(s−4j)²/j} + e^{−c|s−4j|})`. Tao states it as `(1+s)^{−1/2} G_{1+s}(c(j − s/4))`. The two are equivalent up to constants, because
  `j ≍ s` wherever the Gaussian term is not already exponentially small.
* **Next:** state the Green's-function bound literally (`hold`-renewal mass at `(j, s)`), then Lemma 7.7, the first-passage location. Its proof is the
  union bound plus the exponential tail of `Hold` (`summable_hold_mul_exp`), summed against this Green's bound. After that comes Prop 7.8 (the
  triangle-by-triangle induction). That is the last and longest piece.

## `472` — the walk has a probability space; next, connect `QG` and do the stopping-time step

* `Riemann/CollatzTaoWalk.lean`: `P = infinitePi Pascal` on `ℕ^ℕ`. `law_B`, `green`, `green_le`.
* **Next (a):** `QG = E_P[Π_{k<K} f(b_{k+1}, …)]`. The integral of a function of the first `K` coordinates is an iterated sum
  (`integral_restrict_infinitePi` / `lintegral_infinitePi_of_piFinset`). This identifies the recursions with Tao's expectations.
* **Next (b):** Lemma 7.7 proper, for the first `j` with `B_j > s` (a stopping time). Tao's (7.45) iterates `Q` along it; on `P` it is
  a strong-Markov statement for i.i.d. coordinates, provable from `indep` with a sum over the stopping value.

## `473` — (a) of `LEADS 472` done

`integral_wprod` closes the chain `|χ_n(ζ)| ≤ QG = E_P[Π c]`. Tao's (7.10) now holds literally on a probability space, at horizon
`K = n/2`. The remaining item is (b): the first-passage stopping time and Lemma 7.7, followed by the three-case induction of Prop 7.8.

## `474` — the union-bound pieces of Lemma 7.7

`P_run` and `P_holdBlock` give the laws of the blocks in Tao's union bound. Next is the bound itself: the first renewal point above level `s`
lies at `(j, l)` only if there is a renewal point (or the origin) at some `(j'', l'')` with `l'' ≤ s` followed by a `Hold` block of shape
`(j − j'', l − l'')`. So `P(first passage at (j,l)) ≤ Σ_{j'' < j, l'' ≤ s} green(j'', l'') · hold(j − j'', l − l'')`. Then
`green_le` and the `hold` exponential tail (`summable_hold_mul_exp`) give Tao's (7.32)–(7.33).

## `475` — union bound placed; next, the numeric Lemma 7.7

`P_FP_le` reduces first passage to `P(A(i,l''))` times `hold`. For `i ≥ 1`, `P(A(i,l''))` is the Green's function (`green`, `green_le`).
Next, sum this against the `hold` tail `summable_hold_mul_exp` (base `21/20`) to get Tao's (7.32): `P(FP s j l) ≪ s^{−1/2} G(j − s/4) e^{−c(l−s)}`.
This is a calculus estimate on the bounds already in hand.

## `476` — overshoot done; the time-localization half of (7.32) remains

`tsum_FP_le` gives the exponential overshoot in `l − s`, summed over `j`. Tao's (7.32) also localizes `j` near `s/4` with Gaussian width
`√s`. That needs `green_le` in place of `tsum_P_B_le` inside the same calculation, with the time shift `j − i` controlled by the
`hold` exponential moment in `m`. After that comes Prop 7.8's induction, which iterates `QG` along the first-passage decomposition.

## `477` — Chernoff placed; what Prop 7.8 needs from Lemma 7.7, read again

[read] `taopdf/tao.txt` 2380–2560. Case 2 uses Lemma 7.7 for two things:
* an exponential moment of the first-passage time `j`. [inferred] This follows without the Gaussian, from `B_j ≥ 2j` (`B_add_le`) and
  `l − s` having an exponential tail (`tsum_FP_le`): `j ≤ l/2 = s/2 + (l−s)/2`.
* (7.51): first passage lands near `j ≈ s/4` with probability `≫ 1`. This one needs concentration.

Case 3 needs `P(j ≥ 0.8m) ≪ e^{−cm}` for `s ≤ (log 9/log 2) m`. That is the Chernoff lower tail at ratio `≈ 3.96 < 4`
(`P_B_le_chernoff`, `y = 2(c−2)/c`), with a split at the last renewal point.

## `478` — Case 2's moment bound placed; next is (7.51) or the induction skeleton

`tsum_FP_exp_le` gives Tao's `E exp(O(A log m/m) j) ≤ 1 + O(A/log m)` once `η = O(A log m/m)` and `s ≤ m/log² m`, because `η(s+1) = O(A/log m)`.
Still open for Case 2 is (7.51): first passage lands at a white point with probability `≫ 1`. That needs `j_FP ≈ s/4 ± O(√s)` with positive
probability, which is a second-moment statement. An alternative is to formalize the Prop 7.8 skeleton first, as an abstract downward induction
on `m` with the three cases as hypotheses.

## `479` — Case 3's tail placed; instantiating it at Tao's constants is arithmetic

`tsum_FP_late_le` with `J = ⌈0.8m⌉`, `i₀ = J − ⌈δJ⌉`, `s ≤ (log 9/log 2) m`, and `y = 2(c−2)/c` for `c = s/i₀ < 4` gives
`P(j_FP ≥ 0.8m) ≪ e^{−cm}`. This needs `δ < 0.0094`. [inferred] The rate is small but positive, and choosing a rational `y` is routine.
Open items: (7.51) for Case 2, Case 3's `P` white points, and the Prop 7.8 induction itself.

## `480` — (7.45) holds as an inequality

`QG_le_FP` is the form Tao uses in Case 3 (`Q(j,l) ≤ E Q((j,l) + v[1,k])`). Case 2 also keeps the penalty at the first-passage point.
That variant is `wpath_split` with one extra `cw` factor retained at step `j'`. The same proof applies with `wpath (K−j')` replaced by its
first factor times the rest.
With `tsum_FP_exp_le` and `tsum_FP_late_le`, the parts of Prop 7.8 that use the walk are in place. The induction itself, over the triangles
`T` and the white set, remains.

## `481` — the penalty at the first-passage step is kept

`QG_le_FP` now carries `c(j+j'−1, l+l'−3)`, the white-point factor of the `b = 3` step into the first-passage point. Case 2's
`E[exp(−ε³ 1_W(first passage)) …]` is therefore available. [inferred] Our penalties sit at the departure point of each `b = 3` step, Tao's at
the renewal point. `pairQ_eq_QG` (`467`) already absorbed that index shift.

## `482` — first passage is a.s.; lower bounds are now possible

With `tsum_FP_eq_one`, `P(first passage in window) = 1 − P(outside)`, so the upper bounds `tsum_FP_le` and `tsum_FP_late_le` turn into
lower bounds on windows. This is the shape of Tao's (7.51). Still missing is an early-passage tail (`j_FP ≤ s/4 − C√s`). That is an upper
tail of `B` (Chernoff with `y > 1`, `y < 2`, by the same generating function).

## `483` — both tails of the first-passage time are in place

`tsum_FP_early_le` (`y > 1`) and `tsum_FP_late_le` (`y < 1`) bound `j_FP` from both sides at linear deviations, and `tsum_FP_eq_one`
makes their complement a lower bound. Tao's (7.51) needs the `√s` window. [inferred] At linear windows (`|j − s/4| ≤ δs`) the Chernoff pair
already gives `P ≥ 1 − e^{−c(δ)s}`. For Case 2 (`s ≤ log² m`), the triangle geometry has to tolerate an `O(δ s)` offset in `j`. Whether
it does needs Lemma 7.4's spacing, which is the next thing to read.

## `484` — Case 1 arithmetic placed; how Tao's `Q` matches ours

[inferred] Tao's `Q(p)` corresponds to our `cw(p−(1,3)) · QG(p)`. Our penalties sit at the departure of each `b = 3` step, i.e. at the renewal
point minus `(1,3)`. `QG_le_FP` at level `s = 0` (first renewal) is then Tao's (7.35) in this convention. With `case1_average`, Case 1
(`Q(p) ≤ e^{−ε³/2} m^{−A} Q_{m−1}` at a white `p`, for large `m`) is a combination of existing theorems once `Q_m` (7.38) is defined
over our grid. Defining `Q_m` and stating Prop 7.8 as a `Prop` is the next step.

## `485` — Case 1 is a theorem; Cases 2–3 need the triangle family

`Qt_case1` holds at every point, white or not. The factor `cw(N−m−1, l−3)` equals `1 − 2ε²` exactly when `(N−m, l)` is white in Tao's sense
(our `ε < |φ(j−1, l−3)|`). Then `(1 − 2ε²)/(1 − 4t) ≤ 1` once `4t ≤ 2ε²`, and `(3/4)^m ≤ 2(3/4)^m M` because `M ≥ ½` (take `j' = N`). That gives
`Qt ≤ m^{−A} M`, which is (7.41). Cases 2–3 need Tao's triangle family `T` from Lemma 7.4 (`tao_black_triangle`, `464`–`465`) in `Qt` coordinates,
plus the white point near each triangle's top (Case 2, (7.51)) and the `P` white points inside (Case 3).

## `486` — Case 1 closed in (7.41) form

`Qt_case1_white` takes Tao's "`m ≥ C_{A,ε}`" as two explicit hypotheses: `4A log m/(m−1) ≤ ε²` and `2(3/4)^m m^A ≤ ε²`. `M ≥ ½` comes from
`j' = N` (`QG 0 = 1`, `cw ≥ 1 − 2ε²`). Next is Case 2: `(j,l)` in a black triangle within `log² m` of its top. It needs the triangle family
in `Qt` coordinates, and (7.51), first passage landing white with probability `≫ 1`.

## `487` — Case 2 plan, with the window in hand

[inferred] Case 2 needs no Gaussian localization. Write `(j,l) ∈ ∆` with `s = l∆ − l`. Then the top row of `∆` reaches column
`j + ⌊s log 2/log 9⌋`, and points outside `∆` within box distance `R` are white (third conjunct of `tao_black_triangle`). So first passage
at `(j + j', l + l')` lands white once `j' ≤ R + ⌊s log 2/log 9⌋` and `l + l' ≤ l∆ + R`. Take `J ≈ 0.3s + R`, `i₀ ≈ 0.29s + R/2`, `y = 9/10`
(`ρ^{0.29}/y ≤ 1`). The window then holds with probability `≥ ½` for a fixed large `R`, uniformly in `s`.
After that comes the combination: one more renewal past first passage (`Qt_case1` at the landing point), then `tsum_FP_exp_le` for
`E[e^{ηj'}]`.

## `488` — the probabilistic half of (7.51) is formal

`window_half` gives probability `≥ 1/2` that first passage over `s` lands in the window. What remains for (7.51) is geometric: a window point
`(j + j', l + l')` is outside the triangle and within box distance `R` of it, so white by `tao_black_triangle`. This uses
`9^{⌊3s/10⌋} ≤ 2^s` and `InTri`. It is a statement about `InTri` alone and needs no probability.

## `489` — both halves of (7.51) are formal; assembling Case 2 is next

`window_half` (probability) and `tao_window_white` (geometry) together give: from a black `(j,l)` in a triangle with apex `ls`, first passage
over `s = ls − l` lands white with probability `≥ 1/2`, once `R ≥ R₀` and `18^R ε ≤ 1/100`. Assembling Case 2 needs three more things:
the coordinate change between `taoθ` and `Qt`'s `φ` (`white_red2_iff` and the `(1,3)` shift), `QG_le_FP` at level `s`, `Qt_case1` at each
landing point, and `tsum_FP_exp_le`. There is also a horizon constraint: first passage must happen before `N`. In Case 2, `s ≤ log² m` keeps it
inside with high probability.

## `490` — Case 1 keeps its gain; the Case 2 recipe

`Qt_case1_white` now gives `(1 − ε²/2) m^{−A} M`. Case 2 recipe (in our coordinates; Tao's white `p` is our `ε < |φ(p − (1,3))|`):
`Qt(j,l) ≤ QG ≤ Σ P(FP s p) Qt(p) + P(no FP by m)`. At window points (white) use `Qt_case1_white` at `m − j'`. Elsewhere use the hypothesis `M`.
Then `(m/(m−j'))^A ≤ e^{ηj'}` (`inv_max_sub_le`), `E e^{ηj'} ≤ 1 + ηK(s)` (`tsum_FP_exp_le`), and `P(window) ≥ 1/2` (`window_half`).
The result is `≤ M m^{−A}(1 + ηK(s) − ε²/4) + P(j_FP > m)`. That is `≤ M m^{−A}` once `ηK(s) ≤ ε²/8` and `P(j_FP > m) ≤ ε² m^{−A}/16`.

## `491` — Case 2 is assembled; its hypotheses are next

`Qt_case2` takes five hypotheses. Three are already discharged elsewhere: `hwin` from `tao_window_white` plus a coordinate change, `hhalf` from
`window_half`, and `hη` for small `η`. Two remain. `hK` needs `η (s+1) e^{ηs/2} ≲ ε²`; with `η ~ A log m/m` that means `s ≲ m/log m`. Tao's Case 2
has `s ≤ log² m`, so it fits. `hlate` needs `P(j_FP > m) ≤ ε² m^{−A}/16`; `tsum_FP_late_le` gives roughly `(s+1)(3/4)^{m−i₀}`, also fine for
`s ≤ log² m`. Next: an explicit large-`m` theorem that discharges `hK`, `hη`, `hlate` and the window largeness from `s ≤ log² m`.

## `492` — late passage in Case 2's form

`P_no_FP_by_le` turns `Qt_case2`'s late-passage hypothesis into a numeric inequality. Next: for `s ≤ log² m` and `y = 9/10`, `i₀ = ⌈m/2⌉`, both
terms decay like `c^m` with `c < 1`, so they beat `ε² m^{−A}/16` for `m ≥ m₀(ε, A)`.

## `493` — `hlate` is discharged for `10s ≤ m`

`P_no_FP_by_small` at `c = ε²/16` gives `Qt_case2`'s `hlate` for `m ≥ m₀(A, ε)`. What remains of Case 2: `hK` (`η(s+1)e^{ηs/2}` small),
`hη`, and the window's largeness and `m − j' ≥ 2` conditions. With `s ≤ log² m`, all of these are eventually-true statements in `m`.

## `494` — Case 2's numeric hypotheses hold for large `m`

`case1_params` and `case2_params` discharge Case 2's numeric hypotheses (`hη`, `hK`, `10s ≤ m`) for large `m`, and `P_no_FP_by_small`
discharges `hlate`. Two inputs remain open. First, the window's `m − j'` must be large: `j' ≤ ⌊3s/10⌋ + R ≤ m/2` gives `m − j' ≥ m/2 ≥ m₁`.
Second, coordinates: `tao_window_white` speaks of `taoθ n ξ`, and `Qt_case2` of `φ` at `(N−m+j'−1, l+l'−3)`. After that comes the
unconditional Case 2 for `s ≤ log² m`, then Case 3 (`s > log² m`, Tao's (7.52)) and the induction on `m`.

## `495` — Case 2 holds for large `m`; Case 3 is next

`tao_Qt_case2` gives (7.41) at black points whose triangle top is within `log² m` rows. Smallness is now a hypothesis, not a choice:
`R₀` from `window_half` is absolute, and `18^R ε ≤ 1/100` then forces `ε ≤ 18^{−R₀}/100`. Tao's proof also takes `ε` small.

Case 3 (`ls − (l−3) > log² m`, Tao's (7.52)): the point is deep inside a triangle. First passage over the top takes
`≳ log² m / log 9` steps, so `Qt` picks up the factor `(1 − 2ε²)` many times, once at each b=3 step inside the black region, and is beaten
by `m^{−A}`. Inputs: the `InTri` interior (black, `tao_black_triangle`'s second part), `tsum_FP_early_le` (early passage is rare), and the
per-step penalty `cw`.

## `496` — Case 3 read again; (7.52) placed

[read] `taopdf/tao.txt` 2481–2680 (re-extracted). Case 3 is `s > log² m` inside a triangle. It has three layers:
* (7.54)'s split at `j[1,k+P] ≥ 0.9m`. This needs `P(j_FP ≥ 0.8m) ≪ e^{−cm}` for `s ≤ 3.17m` (from `tao_tri_depth` and `tsum_FP_late_le`;
  the Chernoff margin is thin), plus a tail for `P` further renewals.
* (7.53): `QG_le_FP` iterated `P` more renewals past first passage. Penalties from the `P` landing points multiply.
* (7.56): at least `10A/ε³` white points among those `P` renewals, except with probability `≤ 10^{−A−2}`. This is Lemma 7.9 (many triangles
  imply many white points: induction on `R`, using (7.51) at each triangle exit) and Lemma 7.10 (large triangles are rare shortly after a long
  crossing).
This replaces the Case 3 sketch in `LEADS 495`. Tao counts white points, not penalties inside the black region.

## `497` — the first half of (7.54)'s split

`late_08_small` is Tao's `P(j[1,k] ≥ 0.8m) ≪ e^{−cm}`, in "beats every power" form. The margin is real but thin. At `y = 997/1000` the
Chernoff exponent per step is about `(2−c)log y − 2 log(2−y)`, which is negative for `c < 3.994`. Our depth ratio is
`317/100 / (0.8 − 0.004) ≈ 3.982`. The other half is `P(j[k+1,k+P] ≥ 0.1m)`: `P` further renewal gaps, each geometric, so union-bound by
`P · (3/4)^{0.1m/P}`. That needs the renewal times after first passage as a process, which `QG_le_FP` at level `0` iterated would give.

## `498` — (7.53) as a recursion

`QG_le_Vit` at `ss = s :: replicate P 0` is Tao's (7.53). `Vit_mono` lets the terminal `QG` be replaced by the inductive bound
`M·max(N−j',1)^{−A}`, which is Tao's step to (7.54). Next: in `Vit`, bound each `cw` by `1 − 2ε²·1_W` and drop the white set at
non-white points, then split the terminal on `j ≥ 0.9m` (from `late_08_small` plus a `P`-gap tail at level `0`). The (7.56) counting
(Lemmas 7.9 and 7.10) is the remaining large piece.

## `499` — Tao's case threshold is `m/log² m`, not `log² m`

[read] `taopdf/tao.txt` 2446–2462 and 2481–2497. The extracted text prints "logm2 m". From (7.49)
(`E exp(O(A log m/m · m/log² m)) = 1 + O(A/log m)`) and from Lemma 7.10 (`exp(−c s^{0.2}) ≪ m^{−0.4}` needs `s ≳ m^{c}`), it is the fraction
`m/log² m`. `LEADS 491`, `494`, and `495` (and SESSION `494`–`495`) read it as `log² m`. Those statements were true but covered less than
Tao's Case 2, and Tao's Case 3 would not have covered the gap. Session 499 widened them.

Case 3 (`s > m/log² m`) after reading 2675–2925 needs:
* Lemma 7.10's local first-passage bound in time. `green_le` gives the `s^{−1/2}` Gaussian for `P(A(i, l''))`; with `P_FP_le` and the joint decay
  of `hold` (`L ≥ 2m`, `(21/20)^L` moment), this gives Tao's (7.48) in time. It still needs to be written.
* uniqueness of the triangle through a black point (Tao's "Δ and Δ' intersect forces Δ = Δ'"). `black_triangle` builds a canonical corner,
  but sameness of triangles that meet is not proved.
* Lemma 7.9's induction (`Vit`-style recursion over triangle exits, `(7.51)` at each exit), and the deterministic counting (7.68).

## `500` — anti-concentration of the first-passage time

`tsum_FP_time_le` bounds the mass of any single first-passage step by `C/√(j+1)`, uniformly in the level. With the early tail
(`tsum_FP_early_le`: steps `j ≤ s/8` have mass `e^{−cs}`), this gives `sup_j P(j_FP = j) ≪ s^{−1/2}`, which is what Lemma 7.10 uses to
bound the chance of landing near an `s'`-separated set. [inferred] Tao's sum over the separated set also uses the Gaussian shape (summability
over `j` of `s^{−1/2} G`). A sup bound times the number of separated points inside the `s^{0.6}` window gives `≪ D (1/s' + s^{−1/2}·…)`.
Whether that suffices for `s' ≤ m^{0.4}`, `s > m/log² m` should be checked before formalizing Lemma 7.10. Here `s^{−1/2} ≤ (log m)/√m ≪ 1/s'`
holds when `s' ≤ m^{0.4}`, so the sup bound appears enough.

## `501` — triangle uniqueness is formal

`tri_unique` closes item 1 of `LEADS 499`. With it, the family of triangles (one per black point via `tao_black_triangle`) is well defined:
the corner `c(p)` of a black point's triangle does not depend on which black point of that triangle produced it. Next is Lemma 7.10's
geometric core, Tao's "outside `E'`, a landing point inside a large triangle `Δ'` sits within `O(A²(1+p))` of `(j_{Δ'}, l_Δ)`, and those points are
`≫ s'`-separated". That separation is the disjointness of `tri_unique` applied at the row `l_Δ + ⌊s'/2⌋`.

## `502` — the shape is kept; `LEADS 500`'s inference corrected

`LEADS 500` guessed that a sup bound `C/√s` on `P(j_FP = j)` suffices for Lemma 7.10. It does not. Counting `s'`-separated triangle tips across
a linear window of width `≍ s` gives `√s/s'`, which is not small. Tao's `1/s'` comes from summing the Gaussian profile over a separated set:
`Σ_σ s^{−1/2} G(σ − s/4) ≲ s^{−1/2} + 1/s'`, and `s^{−1/2} ≤ log m/√m ≤ 1/s'` for `s > m/log² m` and `s' ≤ m^{0.4}`. `tsum_FP_time_gauss` is that profile.
A linear window does suffice for Tao's `(j', l_Δ) ∈ Δ` step, since the margin `log 2 − ¼ log 9 ≈ 0.144` absorbs deviations up to `0.06 s`.

Next is the separated-set sum `Σ_{σ ∈ Σ} sup_{|x−σ| ≤ D} G(x − s/4, s)/√s ≤ C D (1/√s + 1/s')` for an `s'`-separated `Σ ⊆ ℤ`. This is
deterministic real analysis: compare the sum to an integral of a unimodal profile.

## `503` — the late tail without `1/(1−ρ)`

[inferred] Concentration of `j_FP` at scale `T√s` follows from Chernoff at `y = 1 ∓ T/√s`: `log ρ(1−u) = 2log(1−u) − 2log(1+u) ≤ −4u`, and
`−log(1−u) ≤ u + 2u²` for `u ≤ ½`, give `ρ^{i₀}/y^s ≤ e^{−u(4i₀−s) + 2su²} = e^{−2T²}` at `4i₀ − s = 4T√s`. `tsum_FP_late_le`'s `1/(1−ρ) ≈ √s/(4T)`
would cost a `log m` factor in Lemma 7.10's union bound, and that bound must be uniform in `m`. `tsum_FP_late_sharp` removes it. Next: the
two concentration inequalities, the late one via `tsum_FP_late_sharp` and `P_B_le_chernoff`, and the early one via `tsum_FP_early_le`. Then
Lemma 7.10's counting uses `tsum_FP_time_le` (sup) on a window of width `T√s`.

## `504` — concentration at scale `√s` is formal

`fp_conc_late` and `fp_conc_early` with `u = T/√(s+1)` give `P(|4 j_FP − s| ≥ 4T√(s+1) + O(1)) ≤ 2e^{−2T²} + (run tail)`. Lemma 7.10's
counting is next: for an `s'`-separated set `Σ ⊆ ℤ` and radius `D`, combine `tsum_FP_time_le` (each step has mass `≤ C/√j`, and `j ≳ s/8` inside
the window) with at most `(2T√(s+1)/s' + 1)(2D+1)` window steps near `Σ`. The result is `P(dist(j_FP, Σ) ≤ D) ≤ 2e^{−2T²} + C D (T/s' + 1/√s) + tails`,
taking `T = √(log s')`.

## `505` — Lemma 7.10's counting step

`sum_FP_near_sep` with `J₀, J₁ = (s ∓ 4T√(s+1))/4` and `fp_conc_early`/`fp_conc_late` at `u = T/√(s+1)` gives
`P(j_FP within D of S) ≲ (2D+1)(T/s' + 1/√s)·C' + 2e^{−2T²} + run tail`. Next is the geometric side of Lemma 7.10: when the walk lands
in a large triangle `Δ'`, the first-passage time is within `D` of its corner time `j_{Δ'}`. The corner times of distinct large triangles
form a separated set: by `tri_unique`, distinct triangles do not share points, and `tao_tri_depth` bounds their size from below.

## `506` — Lemma 7.10's geometry, stated over abstract triangles

`tri_land_corner` and `tri_corner_sep` take uniqueness as a hypothesis (`huniq`). For Tao's black triangles, `tri_unique` supplies it, given
`1 ≤ js`, all-black interiors and white near-outsides from `tao_black_triangle`. Lemma 7.10 is assembled from:
the landing point `(j + j_FP + p', l + l_FP + l_p)`, which on the complement of `E'` satisfies `l_Δ < l₁ ≤ l_Δ + a` and `|j₁ − j − s/4| ≤ 2s^{0.6}`.
Then `9^{j₁−j₀} ≤ 2^{s}` holds because `317(s/4 + 2s^{0.6}) ≤ 100 s` for large `s`.
The corner times `{js' : Δ' of size ≥ s', 2^{ls'−ls−a}t' ≤ ε}` form an `x`-separated set with `x ≈ 0.158 s' − 0.32 a` (`h = ⌊s'/2⌋`).
`sum_FP_near_sep` with `D = a` then bounds the probability. One gap remains: the walk's `p` extra steps after first passage (`v[k+1,k+p]`)
need an upper tail `P(B_p ≥ x) ≤ e^{−c x}` for `x ≥ C p`. `P_B_le_chernoff` is the lower tail, and `summable_hold_mul_exp` covers one renewal
block. The upper tail for `B_p` is not yet in the repo, so it is the next piece. It follows from the Pascal mgf at `y > 1` (`E y^{ω} = y/(2−y)`).

## `507` — correction to `LEADS 506`; fresh walk after first passage

**Correction.** `LEADS 506` says the upper tail `P(B_p ≥ x)` "is not yet in the repo". That is wrong: `P_B_ge_chernoff` (session `483`) is
the upper tail for `1 ≤ y < 2`, and `P_FP_inc_ge` (this session) uses it after first passage.

`P_FP_inter_Rb` is the conditioning step Tao uses twice. Lemma 7.9 relies on "conditioning to this event, `(j',l') + v[1,k₁]` has the same
distribution as a fresh walk". Lemma 7.10 relies on the `p` extra blocks after first passage. Tao's `p` counts renewal blocks. On the walk,
`p` blocks after first passage end at the `p`-th later time with `ω = 3`. Their duration `T_p` exceeds `τ` only if fewer than `p` of the
`τ` steps are `3`. Next: that binomial lower tail (`P(#3 in τ steps < p) ≤ e^{−cτ}` for `τ ≥ 8p`), and then Lemma 7.10 assembled.

## `508` — `p` blocks end by time `8p` (up to `0.954^τ`)

`P_N3_lt` with `τ ≥ 8p` gives `(7/8)^τ 2^p ≤ (7/8 · 2^{1/8})^τ ≤ 0.955^τ`. With `P_FP_inter_Rb`, the `p` blocks after first passage
span `≤ τ` steps and add `≤ x` to `l` except with probability `0.955^τ + (y²/(2−y)²)^τ/y^x` (`P_FP_inc_ge`). For Lemma 7.10, take
`τ = 8p + A²(1+p)` and `x ≍ A²(1+p)`. Then the landing point is `(j + j_FP + τ', l + l_FP + x')` with `τ' ≤ τ` and `x' ≤ x`, which
meets `tri_land_corner`'s hypotheses with `a = l_FP − s + x`. Next is Lemma 7.10's event assembled. The landing set is
`{(j₁,l₁) ∈ ⋃ Δ' of size ≥ s'}`, and its probability is bounded by `sum_FP_near_sep` over the corner times plus the tails above.

## `509` — the triangle family as an object

Tao applies Lemma 7.10 only with `p < P = O_{A,ε}(1)` and `s' = 4^A(1+p)³`. A window version therefore suffices: "the walk is in a member of
size `≥ s'` at some time in `[j_FP, j_FP + τ]`" contains Tao's `E_{p,s'}` whenever the `p` blocks end within `τ` steps (`P_N3_lt`).
At each such time, `land_near_corner` gives a corner time `σ` with `σ ≤ j + i < σ + a`, so `j_FP` is within `D = τ + a` of the shifted corner set.
That set is separated by `corner_times_sep`. Not yet checked: that `tao_black_triangle`'s output lies in `BlackTris (taoθ n ξ) ε R`. Its
statement has the same black and white clauses, but the coordinate match needs a look. Next is the window event's probability, with
`sum_FP_near_sep`, `fp_conc_early`/`fp_conc_late`, `tsum_FP_overshoot_le`, and `P_FP_inc_ge`.

## `510` — the window split

`window_split` reduces the window event to five sums. Four are already bounded: early (`fp_conc_early`), late (`fp_conc_late`),
overshoot (`tsum_FP_overshoot_le`), and increment (`P_FP_inc_ge` with `tsum_FP_eq_one`). The fifth is the near term. Its condition depends
only on `j'`, and the set of `j'` satisfying it is the `τ + a` neighbourhood of the shifted `BigNear` corner times. `corner_times_sep` makes
those times `x`-separated, so `card_near_sep` and `tsum_FP_time_le` bound it as in `sum_FP_near_sep`. Next: convert the near term to
`sum_FP_near_sep`'s form. The corner times are integers `js' − j`; the near condition forces `js' − j ≥ j' − a > J₀ − a ≥ 0`, so they are
natural numbers there.

## `511` — all five sums of the window split have bounds

Near term: `near_term_le`. With `J₁ − J₀ ≍ T√s`, `x ≍ 0.158 s'` and `D = a + τ`, it is `≲ (T√s/s' + 1)·D·C'/√s ≍ C' D (T/s' + 1/√s)`.
Lemma 7.10 in window form follows by adding `fp_conc_early`, `fp_conc_late`, `tsum_FP_overshoot_le`, and `P_FP_inc_ge` (summed with
`tsum_FP_eq_one`). Two conversions remain. `window_split` writes the early and late terms as `tsum`s of `ite`, while `fp_conc_*` use a
`range` sum and an `if J ≤ j` `tsum`. The overshoot term needs `tsum_comm` to match `tsum_FP_overshoot_le`. Next is that assembly, with
explicit parameters.

## `512` — Lemma 7.10 (window form) is proved with explicit parameters

[inferred] Parameter choice for the endgame (`p < P`, `s' = 4^A(1+p)³`, `s > m/log² m`): `a = A²(1+p)`, `b = c = a/2`, `τ = 8p + a`,
`h = ⌊s'/2⌋`, `x = ⌊(h−a)/3.17⌋`, `J₀ = ⌊(s+1)/4 − T√s⌋`, `J₁ = ⌈s/4 + T√s⌉`, `i₀ = J₁ − ⌈T√s⌉`, `u = u' = T/√s`, `y = 1 + 1/10`.
The tails are then `2e^{−cT²} + (overshoot e^{−ca}) + (increment e^{−ca})`, and the near term is `≲ D(T/s' + 1/√s)`. As `m → ∞`, `s → ∞`,
leaving `≲ A²(1+p)·T/s' + e^{−cA²(1+p)}` plus `e^{−cT²}`. With `T = A`, this is Tao's bound up to the factor `T`, and still summable over `p`
against `s' = 4^A(1+p)³`. Next: an asymptotic corollary (∃ m₀, ∀ s ≥ s₀, …) with these choices. Then Lemma 7.9, and the deterministic (7.68).

## `513` — Lemma 7.10 for large `s`

`lemma710_large` removes `s` from the bound. With `a = A²(1+p)`, `b = c = a/2`, `τ = 8p + a`, `h = ⌊s'/2⌋` and `x ≈ (h − a)/3.17`, the bound is
`2e^{−2T²} + δ + O(e^{−c a}) + O(T·D/s')`, where `D = a + τ ≍ A²(1+p)`. That matches Tao's `A²(1+p)/s' + e^{−cA²(1+p)}` up to the factor `T`
and the `e^{−2T²} + δ` slack. In the endgame, `s > m/log² m → ∞`, so "large `s`" holds for large `m`.

Next is Lemma 7.9 (many triangles usually implies many white points). Its formal shape needs the stopping times `t_i` on the walk's renewal
points and the induction on `R`. Each step uses Case 2's input: from any point of a triangle, first passage over its top lands white with
probability `≥ c`. That input is `tao_window_white` plus `window_half`.

## `514` — plan for Case 3 of Prop 7.8 in this framework

[inferred] Route, with `Qt = cw · QG` and the induction hypothesis `hM` as in `Qt_case2`:
* **P1** (`514`, done): `QG ≤ P(few white renewal steps) + (1−2ε²)^{K₀+1}` (`QG_le_few_white`).
* **P2**: split `QG(m, j, l)` at time `j_FP + τ`. On `FP s j' l'`, the steps before `j'` are dropped (`cwb ≤ 1`). The steps in `[j', j'+τ)` depend
  on `Rb j' τ`, and the rest is `QG(m − j' − τ, ·)` from a point at time `j + j' + τ`. Independence (`indepFun_R_Rb`, three blocks) gives
  `QG ≤ Σ_{j',l'} P(FP s j' l') · E_fresh[(1−2ε²)^{W_τ}] · Bnd(j + j' + τ) + P(no FP by m − τ)`.
* **P3**: `Bnd(t)`, a bound on `QG(K', ·)` at time `t` that is uniform in `l`. It comes from `QG_le_FP` with `s = 0` (the next renewal) and
  `hM`. When `t ≤ N − 0.1m` it is `≲ 10^A m^{−A} M`, and in all cases `≤ M`.
* **P4**: Tao's (7.56) in window form: `Σ P(FP)·P_fresh(W_τ ≤ K₀) ≤ 10^{−A−2}`. Its pieces are:
  1. Exit landings from a triangle are white with probability `≥ 1/2` (Case 2's `tao_window_white` and `window_half`, uniform over the family).
  2. Lemma 7.9 via an exponential-moment induction over exits.
  3. Lemma 7.10 (`lemma710_large`, done) with `s'_p = 4^A(1+p)³` and a union bound over `p`.
  4. The deterministic count (7.68): `l` rises by `≥ 3` per renewal, so a triangle of size `< s'_p` is exited within `O(s'_p)` renewals.
* **P5**: Case 3, `Qt ≤ m^{−A} M`, from P2–P4 and `late_08_small`.
* **P6**: the induction on `m` that closes Prop 7.8.
Next is P2.

## `515` — P2 without a stopping time

`LEADS 514`'s P2 planned a three-block split at `j_FP + τ`. A deterministic split is enough: `QG_le_mul_sup` splits at time `τ` itself.
This works because the white-count event then runs over the first `τ` steps from `(j,l)`, which include first passage and the window after it.
P4 must therefore bound `P(wcount_τ ≤ K₀)` for the walk from the black start `(j,l) ∈ Δ`, with `τ ≈ 0.8m + P'`, where `P' = O_{A,ε}(1)`
covers the post-crossing renewals. Before first passage the walk is inside `Δ`, which is all black, so those steps contribute no whites. The
whites come from the window after first passage, as in Tao. Next is P3: `Bnd` from `hM` via `QG_le_FP` at level `0` (the next renewal),
uniform in `l''`.

## `516` — P3 done; what Case 3 needs from P4

Take `τ = m − K` with `K = ⌊m/10⌋` in `QG_le_few_white_mul`, and `Bnd` from `QG_rest_le`. Then `j'' = N − m + τ = N − K`, and
`Bnd = M(2/K)^A + M(3/4)^{K/2} + (3/4)^K ≤ M·20^A m^{−A}·(1 + o(1))`, using `M ≥ 1/2` (`half_le_of_hM`). So
`Qt(N−m, l) ≤ QG(m, N−m, l) ≤ (P(wcount_τ ≤ K₀) + (1−2ε²)^{K₀+1}) · 21^A m^{−A} M` for large `m`. Case 3 follows once
`P(wcount_τ ≤ K₀) + (1−2ε²)^{K₀+1} ≤ 21^{−A}`. The constant is `21^{−A}` rather than Tao's `10^{−A−1}`, because `K = m/10` gives `(2/K)^A = 20^A m^{−A}`.
Choose `K₀ ≍ A/ε²` so that `(1−2ε²)^{K₀+1} ≤ 21^{−A}/2`. P4 must then give `P(wcount_τ ≤ K₀) ≤ 21^{−A}/2` for the walk from a black
`(j,l) ∈ Δ` with `s > m/log² m`. Next: P4's first input, a uniform (7.51). From any point of a family triangle, first passage over its top
lands white with probability `≥ 1/2`.

## `517` — the exit input of Lemma 7.9

`exit_black_le_half` is stated in θ-coordinates at renewal points. Through `φ(a, b) = θ(a+1, b+3)`, `wcount`'s white test at a `b = 3` step
from `(j+t, l+B_t)` is θ's test at the renewal point `(j+t+1, l+B_t+3)`, so whites and triangles live on the same points.
[inferred] Design for Lemma 7.9:
* Count trials. A trial is an exit from the canonical triangle of a black renewal point.
* By strong Markov at the trial's start (events determined by `R t`, factored with `indepFun_R_Rb`), each trial succeeds (white landing) with
  conditional probability `≥ 1/2`.
* Then `E[λ^{#successes among the first R trials}] ≤ ((1+λ)/2)^R`, so `P(≤ K₀ successes) ≤ λ^{−K₀}((1+λ)/2)^R` (at `λ = 1/2`: `2^{K₀}(3/4)^R`).
* The event "fewer than `R` trials within the first `P` renewals" is the deterministic (7.68) part. Outside Lemma 7.10's events, each black
  point sits in a triangle of size `< s'_p`, and `l` rises by `≥ 3` per renewal, so each exit takes `O(s'_p)` renewals.
Next is the trial structure on `ω`.

## `518` — the trial chain

`chainS θ ε tri R n x ω` builds the shift into its recursion. After the first trial ends at `t₁ + e`, the remaining trials run on
`shiftω (t₁+e) ω` from the landing point. With `chainS_congr`, that part is a function of `Rb (t₁+e) (n−t₁−e) ω`. The first trial's data
`(t₁, B_{t₁}, e, B_e ∘ shift)` is determined by `R (t₁+e) ω`. Next is the exponential moment
`∫ λ^{chainS}·1(finished) ≤ ((1+λ)/2)^R`, by induction on `R`. Each step decomposes over the first trial's data (`indepFun_R_Rb`,
`P_Rb_preimage`/`lintegral_Rb`) and uses `exit_black_le_half` for the first passage from the black point `y`. Its hypothesis on `tri` is
`tri y ∈ BlackTris θ ε R`, `y ∈ tri y`, and `1 ≤ y.1` for every black `y` reached.

## `519` — strong Markov for local data

`lintegral_local_markov` is the tool for `chainS`'s exponential moment. With `gλ(none) = 0` and `gλ(some k) = λ^k`, the induction step
applies it twice:
1. With `D = (t₁, B_{t₁}, e, B_e∘shift)`, `τ = t₁ + e`, `F = λ^{1[z white]}`, `G = gλ ∘ chainS R (n−t₁−e) z`. Locality comes from
   `chainS_congr`. The IH bounds `∫ G ≤ ((1+λ)/2)^R`.
2. With `D = (t₁, B_{t₁})`, `τ = t₁`, `G = Σ_{e,b} 1[fpT … = some e, B_e = b]·λ^{1[z white]}`. Here `∫ G ≤ λ·1 + (1−λ)·(1/2)` by
   `fpT_eq_some_iff`, `tsum_FP_eq_one` and `exit_black_le_half`.

## `520` — one trial's moment

`lintegral_exit_moment` takes the black-mass bound as a hypothesis `hhalf`. `exit_black_le_half` supplies it at each black renewal point `y`
with `tri y ∈ BlackTris θ ε R`, `y ∈ tri y`, `1 ≤ y.1`. Next is `chainS`'s moment `∫ gλ(chainS R n x) ≤ (λ + (1−λ)/2)^R`, by induction
on `R` using `lintegral_local_markov` twice.

## `521` — Lemma 7.9's moment bound

`lintegral_gL_chainS` gives `E[λ^{S_R}; finished] ≤ (λ + (1−λ)/2)^R`. Markov then gives
`P(finished ∧ S_R ≤ K₀) ≤ λ^{−K₀}·(λ + (1−λ)/2)^R`; at `λ = 1/2` that is `2^{K₀}(3/4)^R`. Two pieces remain:
1. **Discharging `hhalf`.** Take `tri y` to be a member of `BlackTris θ ε R'` containing `y`. Then `exit_black_le_half` gives `hhalf`,
   using `(s : ℤ) = ls − y.2`, which follows from `y ∈ tri y` (`q.2 ≤ ls`).
2. **Unfinished chains.** "Fewer than `R` trials finish within `n` steps" is the event to bound by (7.68) together with Lemma 7.10's
   complement: outside the bad events, each triangle is small and each exit is fast.
Then compare `S_R` with `wcount`: each white landing is a white renewal step of the walk.

## `522` — Lemma 7.9 in tail form

`P_chainS_few_white` + `hhalf_of_blackTris` complete the probabilistic half of Lemma 7.9 for any triangle assignment drawn from `BlackTris`.
For P4 two links remain:
1. **`chainS` → `wcount`.** A finished chain with `k` white landings forces `≥ k` white renewal steps among the first `n` steps.
   The landing points are distinct renewal points at increasing times. Their whiteness in θ-coordinates is `wcount`'s test through
   `φ(a, b) = θ(a+1, b+3)`.
2. **Unfinished chains ((7.68) + Lemma 7.10).** Bound `P(chainS … = none)`. Outside Lemma 7.10's events each trial's triangle has
   `s' ≤ s'_p`, so each trial ends within `O(s'_p)` renewals. `R` trials then fit in the time budget except with small probability.

## `523` — from `chainS` to `wcount`

`P_wcount_le_chain` reduces P4 to one remaining estimate: `P(chainS R n (j,l) = none)` is small for `R ≍ A`, `n = τ = m − ⌊m/10⌋`,
starting at a black point of a large triangle. This is Tao's (7.68) together with Lemma 7.10. A chain fails to finish only if some trial's
first black point or exit falls past the horizon. Outside Lemma 7.10's bad events, every triangle met has `s' ≤ s'_p`, so each exit
takes at most `O(s'_p)` renewals. After that, finishing `R` trials needs only that renewals keep arriving (`P_N3_lt`, 508).
[inferred] The gap: the `s'` bound must hold for every trial, not only the first. Tao handles this with the union over `p` in (7.68).

## `524` — block plan for unfinished chains (correcting `LEADS 523`)

A single size bound `s'` over the whole window does not work. In `lemma710_large` the near term is about
`(a + τ)/(x + 1)` with `x ≈ 0.3(s' − a)`. The window has to be about `R·s'` long, because each exit takes about `s'/2` steps, so the near
term stays of order `R`. Tao's growing `s'_p` is needed for this reason.
Finite block version:
* Blocks `p = 0..R`, window lengths `τ_0 < τ_1 < …` measured from the first passage time `j'`.
* `τ_{p+1} = τ_p + (K₀+1)G + s'_p/2 + 1 + G`, from `firstBlackT_fast` + `fpT_fast`.
* Each block gets its own `a_p ≥ b + c_p`, `c_p ≈ 6τ_p` (so that `(y²/(2−y)²)^{τ_p}/y^{c_p}` is small at `y = 3/2`), and `s'_p ≫ a_p + τ_p`
  (so the near term is small).
* `T`, `δ`, `b` are shared. `lemma710_large` is applied once per block, and `s₀` is the max over blocks.
Bad events after `j'`:
1. `lemma710_large`'s window event for some block `p`.
2. `Gaps G` fails within `τ_R` steps: probability `≤ τ_R·(3/4)^G`, independent of the first-passage past.
3. Late first passage.
Off these, induction over trials gives `chainS` finished.
[inferred] Restricting `hhalf` to the strip `y.1 ≤ J` may need a horizon-bounded variant of `lintegral_gL_chainS`.

## `525` — deterministic (7.68)

`chainS_finishes` turns "chain unfinished" into one of these bad events:
1. `ω ∉ G2` (null).
2. `Gaps G n₀` fails.
3. `cntW n₀ > K₀` (the event we are already on the complement of).
4. A black point at time `t ≤ τ q + M` sits in a triangle of level `≥ s' q`.
`hsize` asks about every black point at those times, measured from the chain start `x₀`. Two ways to feed it from `lemma710_large`:
* Start the chain at the first-passage landing point. Its first trial then starts at offset `u = 0`.
* Start it at `(j,l)` itself. Its first trial exits `Δ`, and that trial's black point is `(j,l)` at `t = 0`, with level `s` ≫ `s' 0`, so
  `hsize` fails at `q = 0`.
So the chain must start at the landing point, and `P4` needs the strong Markov step at the first passage time. That step is
`P_FP_inter_Rb` / `lintegral_local_markov` with `D = FP data`.
Next: the gap event's probability, `P(¬Gaps G W) ≤ W·(3/4)^G`.

## `526` — gap event

`P_not_Gaps` handles bad event 2 of `LEADS 525`. The next step is the P4 assembly at a first-passage point. On `FP s j' l'`, run the chain
from the landing point `(j + j', l + l')` on `shiftω j' ω`, with horizon `n₀`. Its unfinished event is contained in:
1. the shifted path is outside `G2` or has a gap;
2. some black point at offset `t ≤ τ q + M` has level `≥ s' q`, which is `lemma710_large`'s window event for block `q`;
3. `cntW > K₀`.
The first two are bounded after `Σ_{j',l'}`: item 1 via `P_FP_inter_Rb` (or `lintegral_local_markov`), item 2 via `lemma710_large`.
[inferred] For item 2, a black point `y` at offset `t` has `tri y ∈ BlackTris` with `y ∈ tri y`. If its level `ls − y.2 ≥ s' q`, then
`2^{s' q}·t' ≤ 2^{ls − y.2}·t' ≤ ε`, which is the window event with `s' = s' q`.

## `527` — the case split after first passage

`fp_few_white_cases` + `P_FP_inter_shift` give, per `(j', l')` with `j' + n₀ ≤ K`:
`P(FP ∩ {cntW K ≤ K₀} ∩ G2) ≤ P(FP)·n₀(3/4)^G + P(FP)·2^{K₀}(3/4)^{Rr} + Σ_{q<Rr} P(FP ∩ Win_q)`.
The gap and chain events are determined by `n₀` steps of the shifted path. The chain event uses `P_chainS_few_white` at
`x₀ = (j+j', l+l')`, which needs `hhalf`.
Next: sum over `(j', l')` (`Σ P(FP) = 1`, `tsum_FP_eq_one`), with late first passages (`K < j' + n₀`) as a separate term. That gives
P4 in explicit form; then choose parameters with `lemma710_large` per block.

## `528` — P4 in explicit form

`P_cntW_few` holds for any family `𝒯` and assignment `tri`, under `htri` + `hhalf`. To make it small:
1. Choose `K₀` from the Case 3 target and `Rr` with `2^{K₀}(3/4)^{Rr}` small.
2. Choose `G` with `n₀(3/4)^G` small. `n₀ > τ Rr` depends on `G` and the `s'_q`, but only linearly in `G`, so `n₀(3/4)^G → 0` still holds.
3. For each block `q < Rr`, bound `Σ_p P(FP ∩ Win_q)` with `lemma710_large`, using window `τ q + M` and size `s' q`. The parameters
   `a_q, c_q, x_q` must be fixed before `s' q`, and `s' q` must be large enough that its near term is small. This is a finite recursion over
   `q`, and the threshold `s₀` is the max over blocks.
4. The late term `Σ 1[K < j' + n₀] P(FP)` uses `tsum_FP_late_sharp` with `K − n₀ ≥ 0.8m`-type room.
[inferred] Step 2's ordering needs care: `τ` depends on `G` through `M = (K₀+1)G` and the `+G` per block, and `s' q` must be chosen after
`τ q`. So fix `G` first, then pick the `s'` recursively, and bound `n₀(3/4)^G` with `n₀ = τ Rr + 1`. This can only work if the `s'_q` are
chosen independently of `G`. They are not, so pick `G` last: `n₀ ≤ C(K₀, Rr, s')·G`. That needs `s'` to be independent of `G`, which fails
because `τ q` (and therefore `s' q`) grows with `G`. To resolve: either accept `G ≍ log(τ Rr)` with `τ Rr` bounded independently of `G`
through a gap-free bound, or bound gaps blockwise.

## `529` — the ordering issue of `LEADS 528` resolved

`LEADS 528`'s closing paragraph went in circles. Here is the resolution. `win_block_small` needs only `s'_q ≥ L·(w_q + 1)` with `L` depending
on `η` alone, and `w_q = τ q + M`. Take `s'_q = L·(τ q + M + 1)`. Then `τ (q+1) = τ q + M + s'_q/2 + 1 + G ≤ (1 + L)(τ q + M + 1) + G`, so
`τ Rr ≤ C(L, K₀, Rr)·G` is linear in `G`. Then `n₀(3/4)^G = (τ Rr + 1)(3/4)^G → 0` as `G → ∞`, with `η`, `L`, `K₀`, `Rr` fixed first.
Choice order: `K₀`, then `Rr`, then `η` per block, then `L`, then `G`, then `s₀` (max over the `Rr` blocks from `win_block_small`).
Next: package this as `∃ params, P(cntW K ≤ K₀) ≤ late + small` for all large `s`.

## `530` — P4 in asymptotic form

`P4_small` closes the probabilistic core of Case 3 for any `SameCorner` family with `htri` + `hhalf`. To use it for Prop 7.8's Case 3:
1. **`htri` + `hhalf` for Tao's phase.** Set `tri y` = the `BlackTris θ ε R` member containing `y` (`tao_black_triangle`), with
   `hhalf` from `hhalf_of_blackTris`. These need the strip `1 ≤ y.1 ≤ J` with `2(J−1) < n`. Points outside the strip are not covered, so
   either restrict `htri`/`hhalf` to a strip and carry a horizon bound through 521–530, or modify `θ` outside the strip (white).
2. **The θ/φ link.** `wcount ε φ = cntW θ ε` for `φ a b = θ(a+1, b+3)` (`wcount_eq_cntW`).
3. **The late term.** `K = N − j''` and `n₀` fixed. `Σ 1[K < j' + n₀] P(FP)` is first passage after `K − n₀ ≥ 0.8m`, which
   `late_08_small` handles.
4. **The Case 3 assembly (P5).** `QG ≤ P(wcount ≤ K₀) + (1−2ε²)^{K₀+1}` (`QG_le_few_white`), combined with `QG_le_mul_sup` and
   `QG_rest_le`, then `half_le_of_hM`.

## `531` — P4 for Tao's phase

`P4_tao` resolves `LEADS 530` item 1 without refactoring the chain lemmas. The cut phase `stripθ` is white past `J`. Its black points lie in
the strip, where `tao_black_triangle` supplies triangles, and its black landings are a subset of `taoθ`'s. Remaining for Case 3 (P5):
1. **θ/φ.** `Qt` uses `φ` and `wcount ε φ`. `wcount_eq_cntW` needs `φ a b = θ(a+1, b+3)`. Check that this is the 495 coordinate change
   (`Qt_case2_tao` / `taoθ`).
2. **Late term.** `Σ_p 1[K < p₁ + n₀] P(FP s p)` with `K = N − j''`, by `late_08_small`-type tails. `s ≤ m`-type depth comes from
   (7.52)/496.
3. **Combine** with `QG_le_few_white`, `QG_le_mul_sup`, `QG_rest_le`, and `half_le_of_hM` to get `Qt ≤ m^{−A}·M` in Case 3.

## `532` — Case 3 first factor

`case3_first` turns P4 into a statement about `QG`. The proof chains together:
- `QG_le_few_white` and `wcount_eq_cntW`;
- `P4_tao` with strip `J = N`;
- `late_08_small` at `A = 0`, with depth `100s ≤ 317(m+1)` from `tao_tri_depth` (this uses `(n+1)/2 ≤ N`).
Next (P5 proper):
1. Split `QG(m) ≤ QG(τ)·Bnd` at `τ = m − ⌊m/10⌋` (`QG_le_mul_sup`). `Bnd` comes from `QG_rest_le` at `j'' = N − m + τ`, with
   `K'' = ⌊m/10⌋`.
2. Choose `β ≤ 22^{−A}/2`. Then `β·M(2/K'')^A ≤ m^{−A}M/2`, and the exponentially small terms of `Bnd` fit in the other `m^{−A}M/2`,
   using `M ≥ 1/2` (`half_le_of_hM`).
3. `Qt ≤ QG` since `cw ≤ 1`.

## `533` — Case 3 of Proposition 7.8

`Qt_case3` is proved. All three cases now hold for large `m`:
* Case 1 (white point): `Qt_case1`-family.
* Case 2 (black, depth `≤ m/log² m`): `Qt_case2_large`, `Qt_case2_tao`.
* Case 3 (black, depth `> m/log² m`): `Qt_case3`.
Next (P6), the induction on `m` that closes Prop 7.8 (Tao's (7.41)):
* Define `Q_m = sup over N − m < j ≤ N, l` of `max(N−j, 1)^A·Qt`.
* Show `Q_m ≤ max(Q_{m−1}, C_A)` from the three cases (for `m ≥ m₀`). Small `m` are bounded by `Qt ≤ 1`.
* Check that the case statements' hypotheses line up:
  - `φ` is Tao's in all three, using Case 2's `_tao` form;
  - the strip conditions `2(N−1) < n ≤ 2N`;
  - `R ≥ max R₀`, with `ε` small depending on `R` (`18^R ε ≤ 1/100`).

## `534` — one convention for all three cases

`tao_Qt_case2` uses `φ = taoθ` with θ-point `(N−m−1, l−3)`. `Qt_case3` (533) used the shifted `φ` with θ-point `(N−m, l)`. `Qt_case3_tao`
restates Case 3 in Case 2's convention, and `Qt_case1_white` works for any `φ`. So all three cases now hold with `φ = taoθ n ξ`.
For P6 at a black θ-point `y₀ = (N−m−1, l−3)` with `1 ≤ y₀.1 ≤ N`:
* take `Δ` from `tao_black_triangle` (a `BlackTris` member containing `y₀`);
* if depth `≤ m/log² m`, use Case 2 via `Qt_case2_large`, with `hw` from `window_near_tri` + `BlackTris`'s near-outside clause (as in
  `exit_black_le_half`);
* otherwise use `Qt_case3_tao`.

## `535` — the step of Prop 7.8

`Qt_step_tao` gives: `hM` on `(N−m, N]` implies `Qt(N−m, l) ≤ m^{−A}M`, for `m ≥ m₀`, `N − m ≥ 2`, `2(N−1) < n ≤ 2N`.
P6, the induction on `m` that closes (7.41):
* Let `M₀ := max(1, max_{m' < m₀} m'^A)`. For `m < m₀`, `max(N−j,1)^A·Qt ≤ m₀^A` since `Qt ≤ 1`.
* By strong induction on `m ≥ m₀`, `∀ j' ∈ (N−m, N], max(N−j',1)^A·Qt(j', l') ≤ M₀`. At `j' = N − m`, `Qt_step_tao` with
  `M = M₀` gives `m^A·Qt ≤ M₀`.
* `j' = 1` (`N − m = 1`) is outside the step's range (`N − m ≥ 2`). The final statement can stop at `j ≥ 2`, or treat that edge
  separately.

## `536` — Proposition 7.8, (7.41), for Tao's phase

`prop78_tao` closes the induction. Its scope:
* `φ = taoθ n ξ`, with `3 ∤ ξ.val`.
* The strip is `2(N−1) < n ≤ 2N`.
* Rows run over `2 ≤ j ≤ N`; the row `j = 1` is outside `Qt_step_tao`'s range.
* Constants: `R ≥ R₀`, `1 ≤ R`, `0 < ε ≤ 1/2`, `18^R ε ≤ 1/100`.
Next:
1. Compare with Tao's own statement of Prop 7.8: his (7.41) quantifies over `j ∈ [1, n/2]`, his `Q` normalization, and the role of `A`.
2. Derive the Fourier decay bound (Prop 7.3/7.1) from (7.41), as in Tao §7.1. That step connects back to the characteristic-function
   decay work earlier in this project.

## `537` — row `1`

`prop78_tao_all` covers `1 ≤ j ≤ N`; row `1` costs a factor `2^{A+1}` (`Qt_row_one`). Next:
1. (7.36): `E Q(Hold) ≪ n^{−A}`. Tao takes `j ~ Geom(4)` and uses `max(⌊n/2⌋ − j, 1)^{−A} ≪ n^{−A} j^A` with the exponential tail of
   `j`. In our grid, the first step's `j`-coordinate is fixed at `+1`, so the matching quantity is `QG ε (taoθ n ξ) N 1 l` at
   `N = ⌈n/2⌉`. The question to settle first is how Tao's `Hold` (with its own first coordinate) maps to our grid's `cw`/`QG`
   recursion, which was set up in `CollatzTaoHold` (sessions ~455–470).
2. Weights: our white factor `1 − 2ε²` against Tao's `exp(−ε³)`. Since `1 − 2ε² ≤ exp(−ε³)` for `0 ≤ ε ≤ 1/2`, our `Qt` dominates
   Tao's `Q` termwise only in the other direction, so the comparison must be read off the CollatzTaoHold derivation of (7.10).

## `538` — Prop 1.17 proved; what is next

`syracFourierDecay : SyracFourierDecay`. The `RECALL` edge `→ collatz.fourierDecay` (since `460`) is now a Lean edge from
`collatz.prop78all`. The weight question in `LEADS 537` item 2 is moot: `norm_chiT_le_QG` bounds `χ_n` by our own `QG`, so Tao's
`exp(−ε³)` normalization does not enter.

Remaining for `TaoAlmostBounded` (`LEADS 460`, items (a), (c), (d)):
* **(a) Consistency.** `Syrac(ℤ/3^n) mod 3^m` has the law of `Syrac(ℤ/3^m)`.
* **(c) Mixing ⇒ the theorem.** Fourier inversion on `ℤ/3^n` turns 1.17 into total-variation closeness to uniform (Tao Prop 1.14).
  Then Tao §5: stabilisation (Prop 1.11) and the first-passage argument with logarithmic density (§§3–5). This part is long. First
  step: read Tao §§1.3–5 and list the propositions in order, as was done for §7.
* **(d) The Syracuse first-passage estimate**, `Syr^n N ≈ (3/4)^n N` for most `N`.

## `539` — Tao §6 opened: the map to Prop 1.14

Tao's chain after 1.17 (read from the paper, v7): Thm 1.3 ⇐ Thm 1.6 (Syracuse form) ⇐ Prop 1.11 (stabilisation of first passage,
§§3–5, with Prop 1.9 and Lemma 4.1) ⇐ Prop 1.14 (fine-scale mixing, §6) ⇐ Prop 1.17 (done, `538`).

§6, Prop 1.14 from 1.17, in pieces:
* **M1** (`539`, done): orthogonality and Plancherel on `ℤ/3^n`.
* **M2**: the projection identity. `g − avg_m g` has transform `ĝ·1[ξ ∉ 3^{n−m}ℤ]`, with `avg_m g(Y) = 3^{m−n} Σ_{Y' ≡ Y (3^m)} g(Y')`.
  Then Cauchy–Schwarz gives `Osc_{m,n}(g)² ≤ Σ_{ξ ∉ 3^{n−m}ℤ} |ĝ(ξ)|²` (Tao (6.10)).
* **M3**: the law `syracLaw n Y` of `Syrac(ℤ/3^n)` and its consistency (1.23) under reduction mod `3^m`, which gives the
  reduction to `0.9n ≤ m ≤ n` by telescoping.
* **M4**: Chernoff for `a_{[i,j]}` with `a_i ~ Geom(2)` (event `E`, (6.2)–(6.3)), the stopping time `k` (6.6) and `l = a_{[1,k+1]}` (6.8).
* **M5**: Lemma 6.2 (`F_n` injective; we have `F` on lists) and Corollary 6.3 (3-adic separation under (6.12)–(6.13)).
* **M6**: the split `X_n = F_{k+1}(a_{k+1..1}) + 3^{k+1}2^{−l}F_{n−k−1}(…)`, independence, Prop 1.17 on the second factor, and the
  collision bound `3^n Σ_Y P(·)² ≤ n^{O(C_A²)}` on the first.

## `540` — M2 done

`osc_sq_le`: `Osc_{m,n}(g)² ≤ Σ_{ξ·3^m ≠ 0} |ĝ(ξ)|²` for any `g : ℤ/3^n → ℝ`. The high-frequency condition `ξ ∉ 3^{n−m}ℤ` is written
`ξ·3^m ≠ 0`. Next, M3: `syracLaw n Y`, the relation `ĝ = chiT` for `g = syracLaw` (or a restricted version `g = P(X_n = Y ∧ event)`),
and consistency (1.23). Tao applies (6.10) to `g = P((X_n = Y) ∧ E_k ∧ B_k ∧ C_{k,l})`, not to the full law, so M3 should define the
law of `X_n` jointly with an event on `a_1..a_{k+1}`.

## `541` — M3, first half

`xsN` puts Tao's `X_n` on sequences `ℕ → ℕ` in forward order, and `chiT_eq_xsN` connects it to `χ_n`. Next (M3, second half):
* the restricted law `g(Y) = Σ'_{a : Fin n → ℕ} w(a)·[X_n(a) = Y ∧ Ev(a)]` and `ĝ(ξ) = Σ'_a w(a) 1_{Ev}(a) e(ξ X_n(a))`
  (the swap of `Σ_Y` and `Σ'_a` needs summability, from `hasSum_weight`);
* the factorization over `a = append u v` for `Ev` depending on `u` only: `ĝ(ξ) = (Σ'_u w(u) 1_{Ev}(u) e(ξ X_{k+1}(u)) …)` times
  `χ_{n−k−1}` at a reduced frequency. That uses `xsN_add`, `redm_xsN`, and `eChar_three_mul` iterated `k + 1` times.

## `542` — M3 done; M5/M6 next

`fhat_glaw_split` is Tao's factorization with `p = k + 1`, `q = n − k − 1`. For M6:
* **High frequencies hit `χ_q` at a nonzero argument coprime to 3 after removing powers of 3.** For `ξ·3^m ≠ 0` with `m ≥ 0.9n`, write
  `ξ mod 3^q = 3^j ξ'` with `3 ∤ ξ'` and `j < n − m`. Then `χ_q(3^j ξ' 2^{−l}) = χ_{q−j}(ξ' 2^{−l} mod 3^{q−j})` (through
  `eChar_pow_mul` and `xsN` consistency), and `chiT_decay` bounds it by `C (q − j + 1)^{−A}`. Here `q − j ≥ 0.9n − (k+1) ≫ n` needs
  `k ≈ n log 3/(2 log 2) ≈ 0.79n`. This is why `0.9 > 0.7925`.
* **Collision bound (M5):** `Σ_ξ |Σ_u w(u) 1_{Ev}(u) e(ξX_p(u))|² = 3^n Σ_Y (Σ_{u: X_p(u)=Y, Ev} w(u))²` (`plancherel` applied to
  `Y ↦ P(X_p(u) = Y ∧ Ev)` on `ℤ/3^n`), and injectivity on `Ev` (Cor 6.3) makes each inner sum a single term `2^{−l}`.

## `543` — M5 done (abstract form)

`xsN_inj` takes `F_l < 3^N` as a hypothesis. Tao derives it from (6.12) and (6.8): `F_l ≪ n^{−c C_A²} 3^n`. That numeric bound
belongs with M4 (Chernoff), where the event `E_k` is defined. With `xsN_inj`, the collision sum
`Σ_Y P(X_{k+1} = Y ∧ Ev)² ≤ 2^{−l}·P(Ev)` on `Ev ⊆ {S_k = l, F_l < 3^n}` follows: each `Y` has at most one tuple, of weight `2^{−l}`.
Next: that collision bound (Plancherel on `u ↦ X_{k+1}(u)` restricted to `Ev`), then the high-frequency `χ_q` bound from `chiT_decay`.

## `544` — (6.11) in Lean; the remaining §6 inputs

`high_mass_le` with `osc_sq_le` gives `Osc(g)² ≤ B²·3^n·2^{−l}` for each restricted law `g = P(X_n = · ∧ E_k ∧ B_k ∧ C_{k,l})`.
Still needed for Prop 1.14:
* **B (high-frequency χ bound).** For `ξ·3^m ≠ 0`, `ξ mod 3^q = 3^j ξ'` with `3 ∤ ξ'` and `j < n − m`. Then
  `χ_q(3^j y) = χ_{q−j}(y mod 3^{q−j})` by consistency: `X_q ≡ X_{q−j}` mod `3^{q−j}` (from `xsN_add`), plus marginalising the last
  `j` coordinates. `chiT_decay` then gives `B ≤ C (q − j + 1)^{−A}`.
* **Numbers.** `3^n 2^{−l} ≤ n^{O(C_A²)}` from (6.8); `F_l < 3^n` from (6.12); `q − j ≫ n` from (6.5) and `m ≥ 0.9n`.
* **Chernoff (M4)** for `E^c`, and the decomposition over `k, l`, with `osc` subadditive (`osc(g₁+g₂) ≤ osc g₁ + osc g₂`).
* **Telescoping** from `0.9n ≤ m ≤ n` to all `m`, via consistency (1.23).

## `545` — the `B` input done

Combining `chi_high_le`, `high_mass_le` and `osc_sq_le`, each restricted law has
`Osc(g)² ≤ C²·(q − (n−m) + 1)^{−2A}·3^n·2^{−l}`, with `q = n − k − 1`. The rest is bookkeeping:
* **Event algebra:** `g = P(X_n = · ∧ E_k ∧ B_k ∧ C_{k,l})` is `glaw` of an event on `a_1..a_{k+1}`. Its pieces need
  `S_k = l` (`C_{k,l}`), the bound `F_l < 3^n` (from (6.12) via Tao's sum estimate), and `3^n 2^{−l} ≤ n^{C_A²}` (from (6.8)).
* **Osc algebra:** `osc` is subadditive and `osc g ≤ 2 Σ|g|`. The full law splits as `Σ_{k,l} g_{k,l} + (rest on E^c)`.
* **Chernoff (M4)** for `P(E^c) ≤ n^{−A−1}`, for sums of `Geom(2)` over all windows `i ≤ j`.
* **Telescoping** from `0.9n ≤ m` to general `m`.
Possible simplification: choose `E` to encode `F_l < 3^n` and `3^n 2^{−l} ≤ n^{K}` directly, and bound `P(E^c)` by Chernoff on the
needed windows only.

## `546` — the plan for the rest of Prop 1.14 (simplified events)

These are Tao's events with logarithms replaced by integer thresholds. Fix `c, K`, put `M = n^{c+2+2K}`, and reduce to `m ≥ 0.95n`
(any constant in `(0.7925, 1)` works; `0.95` leaves room for `p ≤ 0.9n`).
* **Crossing.** `p` is the first index with `M·2^{S_p} ≥ 3^n`. The event `G_{p,l}` reads `a_0..a_p`:
  `∀ j < p, M·2^{S_j} < 3^n`, `M·2^{S_p} ≥ 3^n`, `S_p = l`, `∀ j ≤ p, 3^{j+1} ≤ n^c·2^{S_j}` (E1), and `∀ i ≤ p, (3/2)^{a_i+1} ≤ n^K` (E3).
* **On `G_{p,l}`.** `2^{a_p+1} ≤ (9/4)^{a_p+1} ≤ n^{2K}`, so `2^l < 3^n·n^{−c−2}`. Then `F_l = 2^l Σ_j 3^j 2^{−S_j} ≤ 2^l (p+1) n^c < 3^n`.
  Also `3^n 2^{−l} ≤ M`.
* **Bad events.** E1 fails with probability `≤ Σ_j n^{−c}`, by Markov with `t = 1/2` (`E 2^{−S_j} = 3^{−(j+1)}`). E3 fails with
  probability `≤ n·3·n^{−K}`, by Markov with `t = 3/2` (`E (3/2)^{a+1} = 3`). No crossing by `p₀ = ⌈0.9n⌉` means `5 S_{p₀} < 8n`;
  Markov with `t = 5/6` (`t/(2−t) = 5/7`) gives `P^{50} ≤ ((6/5)^{80}(5/7)^{45})^n ≤ 0.6^n`.
* **Assembly.** `osc(L) ≤ Σ_{p ≤ p₀, l} osc(g_{p,l}) + 2·P(bad)`. There are `≤ n·2n` pairs, and each
  `osc(g_{p,l}) ≤ C (0.05n)^{−A'} M^{1/2}` (by `osc_sq_le`, `high_mass_le`, `chi_high_le`).

## `547` — the three tail bounds are in

`Pr_E1_fail` (E1 per index, `t = 1/2`), `Pr_gap_large` (E3 per index, `t = 3/2`) and `Pr_Ssum_le` (no-crossing, any `0 < u ≤ 1`;
`u = 5/6` gives the `0.6^{n/50}`-type bound once `L = ⌊8n/5⌋` and `j + 1 = ⌈0.9n⌉` are fixed). Next:
* **Crossing decomposition.** For a tuple of length `n` and threshold `T`, take the first `p` with `T ≤ M·2^{S_p}`. The event
  `G_{p,l}` reads only `a_0..a_p`, so `Pr_castAdd`/`fhat_glaw_split` apply with `p + 1 + q = n`.
* **Osc algebra.** `osc (Σ g_i) ≤ Σ osc g_i` and `osc g ≤ 2 Σ |g|`. Then assemble `osc(law) ≤ Σ_{p,l} osc(g_{p,l}) + 2·P(bad)`.
* **Number facts on `G_{p,l}`**: `Fsum < 3^n` and `3^n 2^{−l} ≤ M`.

## `548` — decomposition in place

`osc_decomp` reduces Prop 1.14 (at `m ≥ 0.95n`) to choosing the family `G_{p,l}` and then bounding (i) each `osc(g_{p,l})` via
`osc_sq_le`, `high_mass_le` and `chi_high_le`, and (ii) `P(no G_{p,l})` via the 547 tails plus a union bound. Remaining:
* **Glue `glaw n` to `glaw (p+1+q)` with a `castAdd` event.** `high_mass_le` is stated for `glaw (p+1+q) (Ev ∘ castAdd)`, so the
  family must be indexed with `n = p + 1 + q`. Use a cast lemma, or define `G` on `Fin n` reading `i ≤ p`.
* **The crossing event and its number facts.**
* **Final constants.**

## `549` — per-piece bound in final form

`piece_osc_le` takes the event on `Fin (p+1)` and reads it through `a ⟨i, _⟩` on `Fin n`, so it plugs straight into `osc_decomp`
(index set `(p, l) ∈ range P × range L`). Remaining for Prop 1.14 at `m ≥ 0.95n`:
* **The events `G_{p,l}`** (crossing at `p`, `S_p = l`, E1 and E3 up to `p`). Pairwise disjoint, because `p` is the first crossing
  and `l = S_p`.
* **Number facts on `G_{p,l}`**: `Fsum (p+1) (ext u) l < 3^n` and `3^n 2^{−l} ≤ M`.
* **The complement**: no `G_{p,l}` with `p < P`, `l < L` means E1 fails somewhere, E3 fails somewhere, no crossing by `P`, or
  `l ≥ L` (impossible once `L` is large, since crossing forces `2^l ≤ 3^n`).
* **Final arithmetic**: `Σ_{p,l} ≤ P·L·C·(0.05n)^{−A}·√M` with `P, L ≤ 2n` and `M = n^{c+2+2K}`. Choose `A` large relative to
  `c + K`, and the bad probability `≤ n·n^{−c} + 3n·n^{−K} + 0.6^{n/50}`.

## `550` — crossing events done; next is assembly

All deterministic inputs are in place. The assembly (Prop 1.14 at `m ≥ 0.95n`, for fixed `A`) goes:
1. `osc_decomp` with index set `range P ×ˢ range L` and `Ev (p,l) a := Gev n M D K p l (ext a)`. Disjointness comes from
   `Gev_disjoint`.
2. Each piece: `Gev_congr` turns it into an event on `Fin (p+1)` read through `a ⟨i, _⟩`, so `piece_osc_le` applies with
   `q = n − p − 1`. The hypotheses come from `Gev_Fsum_lt` and `Gev_mass_le`, and `√(3^n 2^{−l}) ≤ √M`.
3. Complement: `not_Gev_imp`, then `Pr_or_le`/`Pr_exists_le` with `Pr_E1_fail` (`D` in place of `M`), `Pr_gap_large` and
   `Pr_Ssum_le` (`u = 5/6`), all needing `P ≤ n`.
4. Parameters: `P = ⌈0.9n⌉`, `D = n^{A+1}`, `K = n^{A+1}`, `M = (P+1)·D·K²`, and `L` with `K²3^n < M 2^L`. Since `M ≥ K²`, `L = 2n`
   works. Each piece costs `C(0.05n)^{−A'}√M` with `√M ~ n^{(3A+4)/2}`, over `2n²` pieces, so `A' = A + 3(A+2)` makes the total
   `O(n^{−A})`.

## `551` — parametric Prop 1.14 done; parameters next

`osc_law_le` plus `Pr_bad_le` give, for any admissible `(P, L, L₀, M, D, K, u)`,
`Osc_{m,n} ≤ P L C √M/(m−P+1)^{A'} + 2(P/D + 3P/K + (u/(2−u))^P/u^{L₀})`. To get Tao's (1.28), `Osc ≪_A n^{−A}` for `m ≥ 0.95n`:
* `P = ⌈0.9n⌉`, so `m − P + 1 ≥ 0.05n`.
* `D = K = n^{A+1}` and `M = (P+1)DK²`, so `M ≤ 2n·n^{3A+3}`.
* `L = 2n + 1`, giving `K²3^n < M·2^L` because `M ≥ K²` and `3^n < 2^{2n+1}`.
* `L₀`: least with `3^n ≤ M·2^{L₀+1}`. `L₀ ≤ ⌈n log₂ 3⌉ ≤ 8n/5 + 1`, and taking `L₀ ≤ 1.6n` suffices.
* `u = 5/6`: `(5/7)^P (6/5)^{L₀} ≤ (5/7)^{0.9n}(6/5)^{1.6n+1} = 1.2·(0.7389·1.3388)^n`, where `0.7389 = (5/7)^{0.9}` and
  `1.3388 = 1.2^{1.6}`. The product is `0.989^n`. This works but the margin is thin; a smaller `u` is better: `u = 1/2` gives
  `(1/3)^{0.9n}·2^{1.6n} = (0.372·3.03)^n = 1.13^n`, which fails. `u = 0.7`: `(0.7/1.3)^{0.9}=0.5726`, `(1/0.7)^{1.6}=1.770`,
  product `1.013`, which fails. `u = 0.9`: `(0.9/1.1)^{0.9}=0.8347`, `(1/0.9)^{1.6}=1.1838`, product `0.988`. So `u ∈ [0.83, 0.9]`
  gives `≈ 0.988^n`. Either pick `P` closer to `n` (`m ≥ 0.99n`, `P = ⌈0.98n⌉`) or use exact `log₂ 3 = 1.585`. With `L₀ ≤ 1.585n+1`
  and `P = 0.9n`, `u = 5/6`: `0.7389·1.2^{1.585}=0.7389·1.3348=0.9863`.
* Constants: `A' = A + 2 + (3A+4)/2` makes `PLC√M/(0.05n)^{A'} ≪ n^{−A}`.
Getting these asymptotics into Lean is the next session. Plan: state the result for `n ≥ n₀(A)` with `m ≥ 0.95n` and fix the
parameters as natural numbers.

## `552` — Prop 1.14 for `0.99n ≤ m ≤ n` proved

`prop114_high` covers the range `0.99n ≤ m ≤ n`; LEADS 551's margin worry is resolved by taking `P = m − ⌊n/100⌋` and
`u = √2/2`, giving the base `(3/10)^{49}3^{50} ≈ 0.017` for the `T^{100}` bound. Next:
* **Telescoping to all `m`** (Tao's step from (1.28) to Prop 1.14). Consistency (1.23): `Syrac(ℤ/3^n) mod 3^{n'}` has the law of
  `Syrac(ℤ/3^{n'})`. Then `Osc_{m,n}` is controlled by a chain `m = n_0 < n_1 < … < n_k = n` with `99 n_{i+1} ≤ 100 n_i`. The
  oscillations add along the chain (triangle inequality through pushforwards), and the geometric growth keeps the sum `≪ m^{−A}`.
  Needed lemmas: (a) the pushforward of `glaw n True` under `redm` is `glaw n' True` (law consistency, a marginal statement on
  `xsN`), and (b) `Osc_{m,n}(g) ≤ Osc_{m,n'}(push g) + Osc_{n',n}(g)`.
* Then §5 (Prop 1.11) and §§3–4.

## `553` — telescoping inputs done

`osc_chain` and `push_glaw` give `Φ(m,n) ≤ Φ(n',n) + Φ(m,n')` for `Φ(m,n) := Osc_{m,n}(law of X_n)`. Plan for Prop 1.14 at all
`1 ≤ m ≤ n`:
* Take `n' = n − ⌊n/100⌋`, so `99n ≤ 100n'` and `prop114_high` bounds `Φ(n', n) ≤ C n^{−A}`.
* Strong induction on `n` for the claim `Φ(m,n) ≤ K m^{−A} − K' n^{−A}` (with `K = C + K'` for the base case `99n ≤ 100m`).
  For `n ≥ 200`, `n' ≤ (199/200)n`, so `K'(n'^{−A} − n^{−A}) ≥ K'((200/199)^A − 1) n^{−A} ≥ C n^{−A}` once
  `K' ≥ 199C` (`A ≥ 1`).
* For `n < 200`, use `Φ ≤ 2` directly.
State it as `m^A Φ(m,n) ≤ C'` to avoid negative exponents.

## `554` — Tao's Prop 1.14 proved

`prop114` is stated for `glaw n True`, the law of `xsN n n (ext a)` on `Geom(2)` tuples. By `xsN_eq_tval` and
`syracChar_eq_chiT` this is Tao's `Syrac(ℤ/3^n)`, read with reversed indices. One check before the §5 step: is `glaw n True`
literally the pushforward of the project's `Syrac` distribution, or only equal through the Fourier side? If §5 needs it as a
measure on `ℤ/3^n`, a bridge lemma `glaw n True Y = P(Syrac n = Y)` (via `tval` and `Fin.rev`) is required.

Next is §5: Prop 1.11 from Prop 1.14 and Prop 1.9. That needs reading Tao's §5 and listing its steps, in the same way as
`LEADS 538` did for §6.

## `555` — Prop 1.9 plan (§4), ℓ¹ route

`sum_abs_matches_le` is the main step. To finish Prop 1.9:
* **Geometric tail**: `P(|Geom(2)^n| ≥ n') ≤ (3/3.375)^n` for `n' ≥ 3n` (Markov at `t = 3/2`: `E t^{S} = (t/(2−t))^n = 3^n`).
  This is the upper-tail analogue of `Pr_Ssum_le`; Tao's `a_i` is our `b_i + 1`, so `|a| = Σ(b_i + 1)`.
* **N-side tail**: `P_N(|a| ≥ n') = 1 − Σ_{|a|<n'} P_N(a) ≤ P_G(|a| ≥ n') + δ`, by `sum_abs_matches_le` and `Σ_a P_N(a) ≤ 1`.
* **Total variation**: `Σ_a |P_N(a) − 2^{−|a|}| ≤ 2δ + 2·P_G(tail)`. This needs a finite-set formulation, for example summing over
  `L = {vectors with |a| < n'}`, which is finite, plus the two tails.
* Use in §5: `N_y` logarithmic on odd `[y, y^α]` has `N mod 2^{3n₀}` near uniform (integral test). That is still a separate
  analytic lemma.

## `556` — Prop 1.9 proved (finite TV form); next is §5

`prop19` gives `Σ_{b∈F} |P_N(b) − 2^{−|b|}| ≤ 2δ + 2·3^n(2/3)^k` for every finite `F`. Taking `k = 3n` and `δ ≪ 2^{−k}` recovers
Tao's (1.12) with `c₁ = log₂(9/8)`. §5 needs:
1. **`N_y` and its residues**: `N_y` is logarithmic on odd `N ∈ [y, y^α]`, with `μ(N) ∝ 1/N`. Its TV error mod `2^k` is
   `≪ 2^k/y` (integral test). This is an elementary but analytic estimate.
2. **The Syracuse affine formula** `Syr^n(N) = Aff_a(N)` on `Matches a N`, and its 3-adic reduction `Aff_a(N) ≡ F_n(a)·2^{−|a|}`
   mod `3^n`. This links `glaw` to the Syracuse iterates.
3. **Prop 5.2 and Lemma 5.3**, then (1.19) and (1.20), then Prop 1.11.
4. **§3**: Thm 1.6 ⇒ Thm 1.3 (`TaoAlmostBounded`).
Next session: read Prop 5.2 in full and decide the formal shape of `Pass_x` and `N_y`.

## `557` — §3 from Prop 1.11 (hypothesis form); route to `TaoAlmostBounded`

Strategy: carry out §3 against the hypothesis `Prop111 α`, then prove `Prop111` (§5) separately. Steps for §3:
1. **Telescoping (Thm 3.1, first part).** `B_step` iterated along `y α^j`, starting from `y ≈ N₀^{1/α²}`, where the start has
   `B ≥ 1 − O(y^{−c})` because `N_y ≤ y^α ≤ N₀`. Up to `x^{1/α}`, this gives `P(Syr_min(N_x) > N₀) ≪ log^{−c} N₀`. The error sum
   `Σ_j (α^j log y)^{−c}` is geometric in `j`, `≪ log^{−c} y`.
2. **Covering**: `Σ_{N≤x odd, Syr_min(N)>N₀} 1/N ≪ log x/log^c N₀` by covering `[1,x]` with `[y, y^α]` blocks. Each block has
   logarithmic mass `≍ (α−1) log y`.
3. **Thm 1.6 ⇒ Thm 1.3 (`TaoAlmostBounded`)**. Use `f̃(x) = inf_{N≥x} f(N)`, the zero-density conclusion, and then Collatz versus
   Syracuse (`syr_eq_iterate_collatz`), including even `N` via their odd parts.
The harmonic-sum estimates (`Σ_{odd N∈[a,b]} 1/N = ½ log(b/a) + O(1/a)`) are needed in steps 1–2 and in §5.

## `558` — chain done; next is the start and the choice of `k`

Remaining for Thm 3.1, first part (`P(Syr_min(N_x) > N₀) ≪ log^{−c} N₀`, `N_x` on `[x, x^α]`):
* **Trivial case** `x^α ≤ N₀`: every `N ≤ N₀`.
* **Otherwise** let `k` be least with `x^{α^{−k}} ≤ N₀^{α^{−2}}`, and put `z = x^{α^{−k}}`. Minimality gives `k ≥ 2` and
  `z > N₀^{α^{−3}}`. Also `z^{α²} ≤ N₀`.
* **Start**: `B(z) ≥ 1 − C z^{−c}` by `Prop111` (1.19), since `Pass_z ≤ z ≤ N₀` is automatically `Low`.
* **End**: `z^{α^{k−1}} = x^{1/α}`, and `B(x^{1/α})` is a statement about `N_x`. `Reach ∧ Low(Pass)` implies `Low N₀ N`.
* **Errors**: `log z ≥ α^{−3} log N₀`, so `C log^{−c} z ≪ log^{−c} N₀`, and `z^{−c} ≤ log^{−c} z`.
* Small `N₀` (where `z < x₀`) is trivial with a large constant.

## `559` — Thm 3.1 per block done (from `Prop111`); next is the covering and Thm 1.6

* **Covering (Thm 3.1, second part):** cover odd `N ≤ x` by blocks `[y, y^α]`, `y = 2^{α^j}`. Then
  `Σ_{N≤x odd, Syr_min(N)>N₀} 1/N ≤ Σ_j (mass of block j)·C log^{−c} N₀`. Each block's mass is `Σ_{odd N∈[y,y^α]} 1/N ≤ 1 + (α−1) log y`,
  which needs a harmonic upper bound `Σ_{N∈[a,b]} 1/N ≤ 1/a + log(b/a)`. The number of blocks up to `x` is `≪ log log x`, and the
  masses sum to `≪ log x`.
* **Thm 1.6 ⇒ Thm 1.3**: needs a check of `TaoAlmostBounded`'s exact form at `CollatzTao.lean:297` (Collatz versus Syracuse, even
  `N`, log density). Read it before planning.
* §5 (`Prop111`) still to do.

## `560` — Thm 3.1 for odd `m` done (from `Prop111`); next is `TaoAlmostBounded` from `Prop111`

`TaoAlmostBounded` (`CollatzTao.lean:297`): for `f → ∞`,
`(Σ_{N ≤ X, ∃k collatz^[k] N ≤ f N} 1/N)/log X → 1`. Plan:
1. **Even `N`**: for `N = 2^v·m` with `m` odd, `m` is on the Collatz orbit of `N`, and the Syracuse orbit of `m` lies inside its
   Collatz orbit (`syr_eq_iterate_collatz`). So Collatz-bad `N ≤ X` gives Syracuse-bad odd part `m ≤ X/2^v`, and
   `Σ_{bad N≤X} 1/N ≤ Σ_v 2^{−v} Σ_{bad odd m≤X} 1/m ≤ 2·thm31_odd`.
2. **Limit**: for `N₀` fixed, `f N ≥ N₀` for `N ≥ M`. So the bad weight is `≤ H(M) + 2C log^{−c} N₀ (1 + log X)`. Since
   `H(X)/log X → 1` (`harmonic_le_one_add_log`, `log_add_one_le_harmonic`), the ratio has liminf `≥ 1 − 2C log^{−c} N₀`.
   It is also `≤ H(X)/log X → 1`. Let `N₀ → ∞`.
Result: `Prop111 α → TaoAlmostBounded` for any fixed `α > 1`. Then §5 discharges `Prop111 1.001`.

## `561` — `TaoAlmostBounded` reduced to `Prop111`; §5 is the remaining piece

`tao_of_prop111 : 1 < α → Prop111 α → TaoAlmostBounded`. **Faithfulness of `Prop111`:** (1.19) matches Tao directly
(`N_y` on odd `[y, y^α]`, `y = x^α, x^{α²}`). For (1.20), our `Pass` sends non-passage to `1`, while Tao's is undefined there. For any
event `E`, the two event probabilities differ from Tao's by at most the (1.19) terms, so Tao's (1.19)+(1.20) imply `Prop111 α` with
`C` enlarged. The event form is implied by `d_TV`.

**§5 plan (Prop 1.11 from Props 1.9, 1.14):**
1. Syracuse affine formula on `Matches`: `Syr^n N = (3^n N + F l)/2^{Σl}`, linked to `xsN`/`syracValue` mod `3^n`.
2. `N_y mod 2^k`: TV distance from uniform on odd residues `≪ 2^k/y`, via the harmonic estimates above. Feeds `prop19`.
3. (1.19): a first-passage time is `≈ log(y/x)/log(4/3)` steps; use `Pr_E1_fail`-type bounds on `Ssum`.
4. Prop 5.2 (approximate formula for `P(Pass_x(N_y) = M)`) and Lemma 5.3; then (1.20) through `prop114`.

## `562` — (1.19): deterministic half done; remaining are the Chernoff tail and `N_y mod 2^k`

(1.19) with threshold `1.7·n₀` in place of Tao's `1.9` (`α = 1.001`):
* **Deterministic**: `|a| ≥ 1.7 n₀`, `N ≤ x^{α³}` and `n₀ ≈ log x/(10 log 2)` give `Syr^{n₀} N ≤ 3^{n₀}(x^{α³}2^{−1.7n₀} + 1) ≤ x` for large
  `x`. `3·2^{−1.7} ≈ 0.923`, so `3^{n₀}2^{−1.7n₀} ≈ x^{−0.0115}`, and `α³ < 1.0115`.
* **Chernoff**: `Pr_Ssum_le` with `u = 7/10` and `L ≤ 17n/10`. Raise to the 10th power: `(7/13)^{10}(10/7)^{17} = 10^{17}/(13^{10}·7^7) < 0.89`.
* **Prop 1.9**: `sum_PN_eq` turns `Plog(|vvec| < k)` into `Σ_{b ∈ smallSet} PN`, then `prop19` gives `≤ Pr(small) + 2δ + 2(8/9)^{n₀}`
  with `k = 3n₀`.
* **`δ` for `N_y mod 2^k`**: `Plog` mass per odd residue class versus `2^{1−k}`, error `≪ 2^k/(y log y)` (comparison of sums of
  `1/N` along a progression).

## `563` — Chernoff tail done; next is `δ` for `N_y mod 2^k`, then (1.19)

`δ = Σ_{odd c<2^k} |Plog(N ≡ c) − 2^{1−k}|`. Per class, the sum `Σ_{N≡c, N∈[y,y^α]} 1/N` and the average over classes differ by at
most `≪ 1/y`: consecutive terms of a progression interlace with the full odd sum. Divide by the block mass `W ≥ c log y`:
`δ ≪ 2^k/(y log y)`. With `k = 3n₀` and `2^{n₀} ≤ x^{0.1}`, `δ ≪ x^{0.3−α} → 0`. A cruder route may suffice: compare each class sum
with `(1/2^{k−1})·W` through `Σ_{N∈[a,b], N≡c (2^k)} 1/N ∈ [W_lo, W_hi]`, using monotonicity of `1/N`.

## `564` — class sums done; next is `δ` and (1.19)

With `M = 2^k`, `L = log(b/a)`, `s_c` the class sum, and `W = Σ_{odd c} s_c`: `|M s_c − L| ≤ M/a` and `|2W − L| ≤ M/a`, so
`|s_c/W − 2/M| ≤ 2/(aW)` and `δ ≤ M/(aW)`. For (1.19), take `a = x^α`, `b = x^{α²}`, `M = 2^{3n₀} ≤ x^{0.3}`. Then `W ≥ L/2 − M/(2a)`
is about `(α²−α) log x/2`, and `δ ≪ x^{0.3−α}`.

## `565` — `δ` done; next is the (1.19) assembly

Inputs: `syr_iterate_le` (562), `sum_PN_eq` (562), `Pr_vsum_lt_rho` (563), `prop19` with `μ N = (1/N)/W` and `S = oddSet a b`,
`sum_smallSet_weight` (`Σ_{smallSet} weight = 1 − Pr(≥)`, so `= Pr(<)`), and `delta_le`. With `n = n₀`, `k = 3n₀` and threshold
`κ = ⌈17n₀/10⌉`... (take `10κ ≤ 17n₀`, e.g. `κ = 17n₀/10` in ℕ):
`Plog(¬Reach x) ≤ Plog(|vvec| < κ) = Σ_{b∈smallSet n₀ κ} PN ≤ Σ weight + Σ|PN − weight| ≤ ρ^{n₀} + 2δ + 2(8/9)^{n₀}`.
On `|vvec| ≥ κ`: `Syr^{n₀} N ≤ 3^{n₀}(N 2^{−κ} + 1) ≤ x`. Needs `x^{α³}·3^{n₀}2^{−κ} + 3^{n₀} ≤ x` for large `x`. Parametrize
`n₀ = ⌊log x/(10 log 2)⌋`. Then convert `ρ^{n₀}`, `(8/9)^{n₀}` and `δ` to `C x^{−c}`, which needs `n₀ ≥ log x/(10 log 2) − 1`.

## `566` — (1.19) steps done; next is the asymptotic choice of `n`

`W` lower bound: `class_sum_bounds` with `M = 2`, `c = 1` (every odd `N` is in the class) gives `W ≥ log(b/a)/2 − 1/a`. For blocks
`[y, y^α]` with `y ≥ x`, `log(b/a) = (α−1) log y`. Asymptotics in `P = 2^n`, with `n = ⌊log₂ x/10⌋` (so `x^{0.1}/2 < P ≤ x^{0.1}`):
* `3^n ≤ P^{1.6}`, from `3^{10} ≤ 2^{16}`.
* `3^n 2^{−κ} ≤ 2^{0.9} P^{−0.115}`, from `3^{10}/2^{17} ≤ 2^{−1.15}`.
Condition `α³ − 1 < 0.0115·`(margin); `α = 1.001` has `α³ − 1 ≈ 0.003`. Errors: `ρ^n`, `(8/9)^n` are `≤ P^{−c'}`, and
`2^{3n}/(aW) ≤ x^{0.3}/x`.

## `567` — (1.19) done; `Prop111` now needs (1.20) only

`eq119` discharges the first two clauses of `Prop111 α` for `1 < α`, `α³ ≤ 201/200` (Tao's `α = 1.001` qualifies). Remaining:
(1.20), the event-form `|P(Pass_x(N_{x^α}) ∈ E) − P(Pass_x(N_{x^{α²}}) ∈ E)| ≤ C log^{−c} x`. This is Prop 5.2, Lemma 5.3,
(5.18)–(5.23) and `prop114`. Next session: read Prop 5.2's proof (tao.txt lines 1131–1350) and fix the formal statement of the
approximate formula (5.8), including `I_y`, `E′` and `A^{(n′)}`.

## `568` — (1.20) plan, after reading Prop 5.2, (5.18)–(5.23) and Lemma 5.3 in full

Steps:
1. **(5.12)**: `P(∃ n ≤ n₀, |a[1,n] − 2n| ≥ log^{0.6} x) ≪ log^{−10} x`. `Pr_Ssum_dev` (568) with `λ = log^{0.6} x`, then a union over
   `n ≤ n₀`, then transfer to `N_y` by `prop19`/`plog` as in 566. For small `n` (`λ > 4n`) the event is empty, since
   `S_j ≥ j + 1` and `S_j ≤ 2(j+1) + λ` is all that is needed. The upper tail needs a separate check there.
2. **(5.13)–(5.15)**: on `A^{(n₀)}`, `Syr^n N = exp(O(log^{0.6} x))(3/4)^n N`. This uses the affine formula and `F_le`.
3. **(5.16)**: `P(T_x ∈ I_y) = 1 − O(log^{−c})`, by the integral test near the ends of `[y, y^α]` (`class_sum_bounds`-type
   estimates).
4. **Event identity**: for `n ∈ I_y`, `{T_x = n, Pass ∈ E, A} = {Syr^{n−m₀} ∈ E′, A}` (deterministic).
5. **(5.18)–(5.19)**: `P(Aff_a(N_y) = M)` in closed form. This is a single `N` determined by `(a, M)`, via `card_affine_mod_eq_one`.
6. **Lemma 5.3**: `c_n(X) ≪ 1`. This needs (5.25), harmonic sums over residue classes with modulus `q ≤ M₀`, which is
   `class_sum_bounds`-like.
7. **(5.20)** via `prop114` and Lemma 5.3, then `#I_y` counting gives (5.7) and hence (1.20).

## `569` — step 1 of the (1.20) plan done in pieces; (5.12) for `N_y` is a corollary

(5.12) for `N_y`: apply `plog_event_le` with `Ev` the deviation event at `λ = log^{0.6} x`, `n = n₀` and `k = 3n₀`. Its complement
lies in `piFinset (range (2n₀ + λ + 1))`, since no deviation means every `b_i + 1 ≤ S_{n₀−1} ≤ 2n₀ + λ`. The error is
`2n₀ e^{−λ²/(32n₀)} + 2·2^{3n₀}/(aW) + 2(8/9)^{n₀}`. With `n₀ ≍ log x`, `e^{−c log^{0.2} x}` beats any `log^{−A}`. Next is step 2
(deterministic): on no deviation, `Syr^n N` is within a factor `2^{±λ}·(1 + O(3^n/N))` of `3^n 2^{−2n} N`.

## `570` — tracking and (5.12) done; next is the first-passage window (5.15)/(5.16)

On `¬DevEv λ (vvec n₀ N)` with `j + 1 ≤ n₀`: `s_{j+1} = Ssum j ∈ (2(j+1) − λ, 2(j+1) + λ)`, so
`Syr^{j+1} N ∈ [(3/4)^{j+1} 2^{−λ} N, (3/4)^{j+1} 2^{λ} N + 3^{j+1}]`. The first passage time `T_x(N)` therefore satisfies
`|T_x(N) − log(N/x)/log(4/3)| ≤ O(λ)` once `3^{n₀} ≪ x 2^{−λ}`. (5.16) needs `T_x(N) ∈ I_y` for `N` away from the ends of
`[y, y^α]` by a factor `2^{O(λ)}`, plus the logarithmic mass of those ends: `≤ log(2^{O(λ)})/W ≪ λ/log y`. Then comes the event
identity of Prop 5.2 (steps 4–5).

## `571` — step 5 (pointwise) done; the mass `P(vvec = a, Syr^n = M)` comes next

`vvec_syr_iff` turns the event into one linear equation, so under `Plog` its mass is `(1/N_{a,M})/W` when
`N_{a,M} = (2^{|a|}M − F(a))/3^n` is an integer in the block, and `0` otherwise. Tao's (5.18) then sums this over `M ∈ E'` and
compares with `2^{−|a|} 3^n ... /M`. The step-3 window (5.15)/(5.16) is still open and can go in either order.

## `572` — the event identity is in place; Prop 5.2 now reduces to counting

`window_iff` needs only `1 ≤ m₀ ≤ n` and tracking up to `n`. Tao's `n ∈ I_y` matters only for which `n` carry mass. With
`Γ = 2^{λ+1}` from `track_of_not_dev` and `λ = log^{0.6} x`, take `Λ = (4/3)·Γ²`. Then `ΛΓ² = (4/3)·2^{4λ+4} < (4/3)^{m₀}` once
`m₀ ≍ (α−1) log x` is large. Next:
1. **Sum over `n`**: `Plog(Reach ∧ Pass ∈ E ∧ ¬Dev) = Σ_{m₀ ≤ n ≤ n₀} Plog(Syr^{n−m₀} ∈ E' ∧ ¬Dev)`, plus the masses of
   `T_x < m₀` and `T_x > n₀` off `Dev`. Tracking makes these empty for `N ∈ [y, y^α]` away from the block ends.
2. **Sum over `a`**: `{Syr^{n−m₀} N = M, vvec = a}` is one `N` (`vvec_syr_iff`), with mass `(1/N)/W`. Then Lemma 5.3 and
   `prop114`.
The `Dev` restriction in step 1 sits on `vvec n₀`, while step 2 wants `vvec (n−m₀)`. Tao drops to the weaker event at a cost
of `O(log^{−10})` by (5.12). The same move works here, since both are deviation events on prefixes.

## `573` — step 1 of `LEADS 572` done; the block-end issue goes away

Off `Dev`, tracking forces `T_x ∈ [m₀, n₀]` for the whole block, given `2^{λ+1}(4/3)^{m₀}x < y` and
`2^{λ+1} y^α ≤ (4/3)^{n₀}x`. So Tao's (5.16) is not needed as a separate step. Its role moves into the sum over `n`: for
`n` near the ends of `[log(y/x), log(y^α/x)]/log(4/3)`, the per-`n` mass is bounded above, not evaluated. Next is the sum over
`a` for a fixed `n`. Write `Plog(Syr^{k} ∈ E' ∧ ¬Dev_{n₀})`, `k = n − m₀`, and drop to `¬Dev_k` (`dev_prefix`, error
`≤ Plog(Dev_{n₀})` per `n`). Then use `vvec_syr_iff` and split over `(a, M)` with `Plog_eq_sum`.

## `574` — the per-`n` mass is an explicit finite sum; next is the preimage window and (5.20)

`P_n := P(Syr^k ∈ E' ∧ ¬Dev_k) = W^{−1} Σ_{(v,M)} [hit] 3^k/(2^{|v|}M − F(v))`, with `k = n − m₀`. Remaining for (5.8)/(5.20):
1. **Hit condition.** For `2^{|v|}M ≡ F(v) mod 3^k`, the preimage `(2^{|v|}M − F)/3^k` is an odd integer (`F` is odd for
   `k ≥ 1`). It lies in `[y, y^α]` once `n` is `O(λ + log Λ)` inside `I_y`. For all `n`, `[hit] ≤ [congruence]`.
2. **`3^k/(2^{|v|}M − F) = (1 + O(3^{n₀}Λ/((4/3)^{m₀}x))) 3^k 2^{−|v|}/M`**, using `F(v) ≤ 3^k 2^{|v|}`-type bounds
   (`F_le`).
3. **Lemma 5.3** (`c_n(X) ≪ 1`), then `prop114` and the sum over `n` (`#I_y`).

## `575` — (5.18)/(5.19) in place; next is the `1/M` approximation and Tao's `c_n`

`P_n ≤ W^{−1} Σ_{v ∉ Dev} Σ_{M ∈ E', M ≡ syracValue k v} 3^k/(2^{|v|}M − F(v))`, with equality for `n` inside `I_y`. Next:
1. **`3^k/(2^{|v|}M − F) ≤ (1 + δ) 3^k 2^{−|v|}/M`**, from `F(v) ≤ 3^k 2^{|v|}` (`F_le`) and `M ≥ Λ^{−1}(4/3)^{m₀}x`. Here
   `δ` is about `2·3^{n₀}Λ/((4/3)^{m₀}x)`, and the matching lower bound needs `δ ≤ 1/2`.
2. Then `Σ_v 2^{−|v|} c(syracValue k v)` with `c(X) = 3^k Σ_{M∈E', M≡X} 1/M`, where `2^{−|v|}` is the `Geom(2)` weight
   (`weight k v`). This is Tao's (5.22). Before `prop114` applies, the `glaw` orientation (`xsN` versus `syracValue`, `a ∘ rev`)
   must be aligned. `syracValue_eq_tval` and `xsN_eq_tval` do it, since `weight` is invariant under `rev`.

## `576` — upper half of (5.20) in place; the lower half and the `glaw` orientation come next

1. **Lower half**: for `n` with every preimage inside the block, `P_n ≥ W^{−1} Σ_{v∉Dev} weight(v) c(syracValue k v)`
   (`plog_point_eq` with the left half of `inv_affine_bounds`). Window condition: `3^k a ≤ 2^{|v|}M − F` and
   `2^{|v|}M ≤ 3^k b` for `v ∉ Dev` and `M ∈ E'`.
2. **Dropping `¬Dev`**: `|Σ_{v∉Dev} − Σ_v| ≤ sup c · Pr(Dev_k)`, which needs Lemma 5.3 (`c ≪ 1`).
3. **Orientation**: `Σ_v weight(v) c(syracValue k v) = Σ_X c(X) P(Syrac = X)`. `glaw` uses `xsN k k (ext a)` =
   `tval k (a ∘ rev)` = `syracValue k (a ∘ rev)`, and `weight` is invariant under `rev`.

## `577` — both halves of (5.20) in place; Lemma 5.3 is next

`Σ_{v∉Dev} weight(v) c(sv v)` sits between `Σ_v weight(v) c(sv v) − sup c · Pr(Dev_k)` and `Σ_v weight(v) c(sv v)`, and the
full sum is `Σ_X c(X) glaw_k(X)` (`tsum_weight_syrac`). Next:
1. **Lemma 5.3**, `sup_X c(X) ≪ 1`. Tao's proof splits `E'` by the first `m₀` valuations of `M`, combines two congruences
   with CRT, and uses the harmonic sum bound (5.25) over an arithmetic progression.
2. **`prop114`**: `Σ_X c(X)(glaw_k(X) − 3^{m₀−k} glaw_{m₀}(X mod 3^{m₀}))` is at most `sup c · osc`, and the averaged term
   is Tao's `Z` (5.21). Check `osc`/`avgm` against this form before relying on it.

## `578` — Lemma 5.3 is replaced by a polylog sup bound

The two places Tao uses `c_n ≪ 1` multiply `sup c` by `P(Dev_k) ≤ 2k e^{−λ²/(32k)} + ...` and by `osc ≤ K m₀^{−A}`. Both are
`O(log^{−B} x)` for any `B`, so `sup c ≤ 3^kΛ/((4/3)^{m₀}x) + 2 log Λ = O(log^{0.6} x)` (`cfun_le`, with `Λ = (4/3)2^{2λ+2}`)
suffices. This drops the first-passage condition from the bound, and with it the 2-adic splitting and CRT step of Tao's proof.

Reading note on Tao's printed proof of Lemma 5.3. The final display sums `2^{−a[1,m₀]/2}` over `(a_1, …, a_{m₀})`, and taken
literally that sum is `(√2 − 1)^{−m₀}`, which grows with `x`. The per-case bounds just before it, `2^{−a[1,m₀]} a_{m₀}` and
`3^n 2^{−a[1,m₀]}` (on `2^{a[1,m₀]} > x^{0.5}`), do sum to `O(1)` and `o(1)`. So the lemma stands, and only the last line
compresses too far. The route here does not depend on it.

Next: Tao's `Z` (5.21) via `prop114`. Write `Σ_X c(X) glaw_k(X) = Σ_X c(X) avg_{m₀}(glaw_k)(X) + O(sup c · osc)`, then identify
the averaged term with `Σ_{M∈E'} 3^{m₀} P(Syrac_{m₀} ≡ M)/M`. `avgm` from `CollatzTaoMix` is the averaging operator.

## `579` — (5.20) holds with explicit errors; what remains is assembly

For each `n` with `k = n − m₀ ≥ m₀`:
`P_n ∈ [W^{−1}(Z − ε_k), (1 + δ)W^{−1}(Z + ε_k)]`, with `ε_k = B(P(Dev_k) + Osc_{m₀,k})`, `B` from `cfun_le` and `δ = 2·3^kΛ/((4/3)^{m₀}x)`.
The lower end holds when the preimages lie in the block (`plog_window_ge`), the upper end for every `n` (`plog_window_le`).
Then:
1. **Sum over `n ∈ [m₀, n₀]`** (`plog_pass_window`). Interior `n` (preimage window satisfied) give `≈ #interior·Z/W`. The upper
   bound covers the other `n`, and `Z` is `O(1)` because the total is at most `1`.
2. **Concrete parameters**: `n₀ = ⌊log₂ x/10⌋`, `m₀ ≍ (α−1) log x/100`, `λ = log^{0.6} x`, `Λ = (4/3)2^{2λ+2}`, `y ∈ {x^α, x^{α²}}`.
   Check the size hypotheses of `plog_pass_window` and `plog_window_ge`, compute `#interior/W ≈ 2/log(4/3)`, and bound the
   number of edge `n` by `O(λ)`.
3. **(1.20)**: both blocks give `P(Pass ∈ E) = (2/log(4/3))Z + O(log^{−c} x)`, hence their difference. Combined with `eq119`,
   this gives `Prop111`, and `tao_of_prop111` then gives `TaoAlmostBounded`.

## `580` — the abstract assembly holds; the concrete parameters come next

`pass_assembly` leaves these to discharge for `y ∈ {x^α, x^{α²}}`, `[a, b] = [y, y^α]`:
1. Size: `4^{n₀} ≤ y`, `Γ(4/3)^{m₀}x < y`, `Γy^α ≤ (4/3)^{n₀}x`, `ΛΓ² < (4/3)^{m₀}`, `2·3^{n₀} ≤ (4/3)^{m₀}x/Λ`.
2. `R := {n ∈ [2m₀, n₀] : y/(ΛΓ) ≤ (4/3)^n x ≤ ΛΓy^α}`. Vanishing off `R` comes from tracking plus the window of `E'`, with
   `#R ≤ log(Λ²Γ²y^{α−1})/log(4/3) + 1`.
3. `I := {n : ΛΓ'y ≤ (4/3)^n x ≤ y^α/(ΛΓ')}`, where `Γ'` absorbs `2^{±λ}` and `F ≤ 3^k2^s`. The preimage window then holds, and
   `#I ≥ log(y^{α−1}/(Λ²Γ'²))/log(4/3) − 1`.
4. `W = Σ_{odd N∈[y,y^α]} 1/N = ((α−1)/2) log y + O(1)` (`class_sum_bounds` or `oddSet_mass_le`), so
   `#R/W, #I/W → 2/log(4/3)` with error `O(λ/log y)`.
5. `ε`: `B ≤ 1 + 2 log Λ = O(λ)`, `Pr(Dev_k) ≤ 2k e^{−λ²/(32k)}` (`Pr_dev_uniform`), and `osc ≤ K m₀^{−A}` (`prop114`). So
   `ε = O(λ(log x · e^{−c log^{0.2} x} + m₀^{−A}))`. `P(Dev_{n₀})` on the block comes from `plog_dev_le`.

## `581` — `hvan` and `hwin` of `pass_assembly` are discharged deterministically

With `Γ = 2^{λ+1}` and `t_n = (4/3)^n x`:
* `R := {n ∈ [2m₀, n₀] : a ≤ ΓΛt_n ∧ t_n ≤ ΓΛb}`. Off `R`, `window_location` rules out window events. For `m₀ ≤ n < 2m₀` this needs
  the extra size condition `ΓΛ(4/3)^{2m₀}x < a`.
* `I := {n ∈ [2m₀, n₀] : ΓΛa ≤ t_n ∧ ΓΛt_n ≤ b}`, which lies inside `R` since `ΓΛ ≥ 1`. `preimage_window` gives `hwin`.
Next: the concrete instance. Counting `R` and `I` reduces to counting `n` with `t_n` in an interval. `#{n : A ≤ (4/3)^n ≤ B}` lies
within `1` of `log(B/A)/log(4/3)`. Then come `W`, `ε` and the final comparison of the two blocks.

## `582` — `pass_block` leaves only sizes and errors

`#R ≤ log(Γ²Λ²b/a)/log(4/3) + 1` and `#I ≥ log(b/(Γ²Λ²a))/log(4/3) − 1` follow from `card_le_of_mem_Icc_real`,
`card_ge_of_Icc_real`, `le_pow43_iff` and `pow43_le_iff` (the endpoint conditions need `[2m₀, n₀]` to contain the real interval).
Next:
1. `#R/W` and `#I/W` against `2/log(4/3)`: `W = Σ_{odd N ∈ [y, y^α]} 1/N`, with `|W − ((α−1)/2) log y| ≤ C`. Check which
   harmonic-sum lemma in `CollatzTaoPass` gives this (`oddSet` mass bounds were used in `eq119`).
2. The block comparison for `y = x^α` and `y = x^{α²}`: both give `(2/log(4/3))Z + O((λ + log Λ)/log x + ε log x + P(Dev))`.
3. Instantiate `λ`, `Λ`, `m₀`, `n₀` and check every size hypothesis of `pass_block`.

## `583` — every piece of the per-block approximation is in place

With `κ = 2/log(4/3)` and `G = ΓΛ`, `oddSet_mass_near` together with `card_inner_ge` and `card_outer_le` give
`D = (2 log G)/log(4/3) + 1 + κ/a`. `Z ≤ B` holds because `Z = Σ_X c(X)·avgm(X)` with `Σ avgm = 1` (`sum_cfun_avgm` and
`cfun_le`). Next, one theorem per block, `|P_block(Pass ∈ E) − κZ| ≤ err(x)`, with `Z` independent of the block. Then (1.20)
follows from the triangle inequality, once the parameters are chosen so that `err(x) ≤ C log^{−c} x`:
`λ ≍ log^{0.6} x`, `Λ = (4/3)Γ²·2`, `m₀ ≍ (α−1) log x/100`, `n₀ = ⌊log x/(10 log 2)⌋`.

## `584` — the per-block theorem holds; the parameters remain

`pass_block_approx` is stated for a general block `[a, b]`. For (1.20), apply it to `[x^α, x^{α²}]` and `[x^{α²}, x^{α³}]` with
the same `λ, Λ, m₀, n₀` (so the same `Z`), then use the triangle inequality. What is left is real analysis on the parameters:
* `λ = log^{0.6} x`, `Λ = (8/3)·4^{λ+1}` (so `hΛ` holds with room), `G = 2^{λ+1}Λ = exp(O(log^{0.6} x))`.
* `m₀ = ⌊(α−1) log x/100⌋` and `n₀ = ⌊log x/(10 log 2)⌋`. Check `hm`, `ha4`, `h2m`, `hb`, `hMlo`, `hlo`, `hhi`, `hW0` for
  large `x`. The binding pair is `h2m`, which needs `G(4/3)^{2m₀} < x^{α−1}`, and `hb`, which needs `Gx^{α³} ≤ (4/3)^{n₀}x`
  (`α³ − 1 < log(4/3)/(10 log 2) ≈ 0.0415`).
* Errors: `B = 1 + 2 log Λ` (`cfun_le`, first term `≤ 1`), `ε` from `Pr_dev_uniform` and `prop114`,
  `δ ≤ 2·3^{n₀}Λ/x`, `D/W₀ = O(log^{0.6} x/log x)`, `(n₀ + 2)P(Dev)` from `plog_dev_le`. All are `O(log^{−c} x)`.

## `585` — correction to `584`: `Z ≤ B` was too lossy

`LEADS 584` said all error terms are `O(log^{−c} x)`. That was wrong for `D(1 + δ)(B + ε)/W₀`. With `B ≍ log Λ ≍ λ` and
`D ≍ λ`, the term is `≍ λ²/log x`. `P(Dev) ≤ 2n₀e^{−λ²/(32n₀)}` needs `λ² ≫ log x · log log x`, so the two requirements
conflict. The fix, now in `pass_block_approx`: bound `Z` through the block, using `#I ≥ κW/2` (when `2D ≤ κW₀`) and `P ≤ 1`, so
`Z ≤ log(4/3) + W·P(Dev) + ε = O(1)`. The `D` term becomes `O(λ/log x)`, and `λ = log^{0.6} x` works:
`D/W₀ = O(log^{−0.4} x)`, `ε = B(P(Dev_k) + Osc) = O(λ(e^{−c log^{0.2} x} + 1/m₀))` (`prop114` with `A = 1`), and
`(n₀ + 2)P(Dev) = O(log² x · e^{−c log^{0.2} x})`.

## `586` — the size hypotheses hold in the regime `TaoBig`

Every size hypothesis of `pass_block_approx` holds on both blocks (`β = α` and `β = α²`) under `TaoBig α x`. The crude
constants suffice: `log 2 < 7/10`, `1/4 ≤ log(4/3) ≤ 1/3` and `log 3 ≤ (8/5) log 2` (from `3⁵ ≤ 2⁸`). Remaining for (1.20):
1. `TaoBig α x` holds eventually: `λ + 1 = log^{3/5} x + 1 ≤ (α − 1) log x/10⁴` for large `x`.
2. The error terms, with `B = 1 + 2 log Λ` (`cfun_le`, using `sz_hMlo` for the first term),
   `ε = B(2n₀e^{−λ²/(32n₀)} + K/m₀)` (`Pr_dev_uniform` with `k·e^{−λ²/(32k)}` increasing in `k`, which needs `λ ≤ 4m₀`; then
   `prop114` with `A = 1`), and `P(Dev)` from `plog_dev_le` with `k' = ⌊log x/2⌋`. Each should be `O(log^{−1/5} x)`.
3. The triangle inequality between the blocks, then `Prop111` for `α` with `α³ ≤ 201/200`.

## `587` — all error inputs are explicit; asymptotics remain

What is left is real analysis in `u = log x`:
1. Plug `tao_hB`, `tao_hε`, `tao_Pd` and `sz_*` into `pass_block_approx` to get `|P_block − κZ| ≤ err(α, x)`, explicit.
2. Bound `err ≤ C(α)·u^{−2/5}`. The dominant terms are `D/W₀ ≍ (λ + 1)/((α − 1)u)` and `B·K/m₀ ≍ (λ + 1)/((α − 1)u)`. The rest
   are `e^{−(3/16)u^{1/5}}` (since `λ²/(32n₀) ≥ (3/16)u^{1/5}` from `n₀ ≤ u/6`), `(16/27)^{n₀}`, `16^{n₀}/x^β` and `δ`, each
   below `u^{−3}` eventually.
3. `TaoBig α x` eventually. Then (1.20) with `c = 2/5`, and `Prop111` together with `eq119`.

## `588` — one block with an explicit rate; regime conditions remain

`tao_block` needs, for large `x` (with `u = log x`):
1. `TaoBig α x`: `1000 ≤ (α − 1)u` and `u^{3/5} + 1 ≤ (α − 1)u/10⁴`.
2. `2n₀e^{−λ²/(32n₀)} ≤ 1/(3u²)`. Use `λ²/(32n₀) ≥ (3/16)u^{1/5}` and `e^{−t} ≤ N!/t^N`.
3. `2·16^{n₀}/x + 2(16/27)^{n₀} ≤ 1/(3u²)`. Here `16^{n₀} ≤ x^{2/5}` and `(16/27)^{n₀} ≤ e^{−n₀/2}`, with `n₀ ≥ u/7 − 1`.
4. `δ = 2·3^{n₀}Λ/((4/3)^{m₀}x) ≤ 1/u`. Here `3^{n₀} ≤ x^{4/25}` and `Λ = exp(O(u^{3/5}))`.
5. `(λ + 2)(1/u² + 200K/((α − 1)u)) ≤ 1/9`.
Then `(λ + 2)/((α − 1)u) ≤ 3u^{−2/5}/(α − 1)`, and the triangle inequality gives (1.20) with `c = 2/5`.
