# OpenAI Beal proof: the `Spectral.inequality` core (openai/math @ d8a83e95)

Tags: [read] means I saw the Lean source or ran the check. [inferred] means my interpretation.

## 0. Soundness baseline
- [read] I ran `lake env lean BealAxiomCheck.lean` on the built slice. `Beal.conjecture`, `BealConjecture.beal_conjecture`, `fermatLastTheorem` and `Spectral.inequality` all depend only on `[propext, Classical.choice, Quot.sound]`.
- [read] There is no `sorry`, `axiom`, `native_decide`, `implemented_by` or `extern` anywhere in the slice. The only `set_option`s are `maxHeartbeats`, `exponentiation.threshold`, `Elab.async` and `maxRecDepth`.
- [read] The target is checked against Formal Conjectures' `bealConjecture` with `Iff.rfl`.
- So if Lean's kernel is sound, the theorem is proved. Questions about whether the mathematics is "suspicious" come down to understanding it, not to trusting it.

## 1. The statement (`OAI/NumberTheory/Beal/Spectral.lean`, 240 lines) [read]
```lean
def SpectralInequality : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (s : Input K), s.Bound
-- Input.Bound:
∑ᶠ v, v.place.weight *
    ((s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v) ≤
  s.band.width * (s.j + 2 * s.band.len + 4 * theta s.band)
```
An `Input K` consists of:
- a band `[lo,hi)` with `width = 1/lo − 1/hi` and `len = log(hi/lo)`;
- a nonzero `x ∈ (𝓞 K)²`;
- at each finite place v, a `Flag`: a matrix in SL₂(ℤ) with rows α, β, plus reals `w ≥ 0`, `c ≥ 0` and `d ≤ c`. All but finitely many flags must be null (w = c = d = 0).

Each flag must **fit** x:
- `pivot x ≠ 0`, where pivot is x's coordinate along α.
- The slope `cross(α,x)/pivot` has v-adic size ≤ e^{−c}. This says x lies v-adically close to the rational line ℚα.
- `D(slope)` has size ≤ e^{−d` for **every** `Jet`. A Jet is an approximate derivation `D : 𝒪̄_p → ℂ_p` with `‖D(x+y)−Dx−Dy‖ ≤ max` and `‖D(xy)−xDy−yDx‖ ≤ ‖x‖‖y‖`. This is a Fontaine-style p-adic differential (the modules are `Jets/FontaineDual`, `FontaineWitt` and `PrismLift`).

The flags must also be **Stable**: there is some ρ > width such that for every z ≠ 0, Σ_v weight_v·(±w_v/2) ≥ ρ. The sign is − if z lies on α_v's line and + otherwise.

There are also padding rows L containing all Galois conjugates τ(x). From these:
- `j` = average over σ of ½·log det(1 + TᴴT). This is the archimedean height of x's conjugates.
- `S_v` = average over σ of [¼·log det Ξ + ½·log(α Ξ⁻¹ α)]. This is the archimedean size of α_v in the metric Ξ that x defines.
- `δ_v` = −log max|x_i|_v. This is the non-archimedean content.
- `ψ` = ∫_band min(w, 2c/u − w, d/u) du/u.
- `θ` is an explicit Gaussian constant involving γ and log(2πe).

Place weights are deg_v/[K:ℚ], and |p|_v = 1/p. This is the standard normalised Weil height setup.

**What it means [inferred].** It is an explicit, effective Diophantine-approximation inequality on ℙ¹. Take an algebraic point x and a configuration of rational points α_v at finite places, weighted and semistable in the Hilbert–Mumford sense (that is exactly what `Stable` says). The total weighted v-adic "approximation gain" of x toward the α_v is bounded by x's height plus explicit constants. The gain is refined by jets: closeness of derivatives as well as of values.

The vocabulary is that of Faltings–Wüstholz, Evertse–Ferretti, and the Bost/Chen slope method: flags, weights, semistability, Gaussian (theta) normalisation. But this is a height bound for every x, not a bound on the number of solutions. So it is not Roth-type ineffectivity; it is effective. I know of no such inequality with jets in the classical literature.

## 2. How the bulk case follows [read]
`Main.conjecture`:
```
height := global_of_spectral @Spectral.inequality localBridge   -- Cyclic/Bridge.lean
rationalBounds height ; degreeSix_of_global ; degreeTwelve_of_global
conjecture_of_signature_families (Pair.exclude …) (exclude33k height) (Edwards.exclude345 …) (Mordell.exclude34 … Klein.finite347)
```
- **`Cyclic.Global Shape.Local`** applies the inequality in K = Galois closure of ℚ(i) (`square`, n = 2) or ℚ(ζ₃) (`hex`, n = 3). It takes z = (a/b)^{1/n} and x = `row w z` = (1−z, w − w̄z).
  - Local gain at p comes in three cases (`Cyclic/Local.lean`): `inactive`, `active` and `light`. The active case uses jet depth m−1 when t = z^n ≡ ±1 mod p^m. It feeds a `score` of the form 2(e^{−σ/2}√q·√(d(2c−d)) − c)/(q−1).
  - The conclusion is `primeSum g ≤ A + s.delta + max 0 (log(n|R|/2) + budget q)`, with A the archimedean height.
- **`localBridge : LocalBridge`** (`Cyclic/LocalEstimate.lean` and the Bridge* files, about 1.5k lines) builds the fitting flags from p-adic data.
- **`Cyclic/Rational.lean` → `RationalBounds`.** It takes a coprime T = U ± V with T, U, V k-full (ν_p ≥ k whenever p divides them). The key is `pays_int`: an integer with exact valuation ν has jet depth ν−1. The results are:
  - `c4_lt`: if T, U, V are all 4-full and pairwise coprime, then `max T U V < 2^74`.
  - `c3_lt`: for (7,3,3)-full triples with max U V ≤ 2T, the bound is 2^112.
  - `c6`: for (3,5,6)-full triples, 0.40026·log T ≤ ⅓-height + 3.002 + log U/30.
- **`Pair.exclude`** handles the bulk (i ≥ 4 or j ≥ 5):
  - (4,4,4) uses Mathlib's `fermatLastTheoremFour`.
  - Otherwise `c4_lt`, `bound357`, `bound375` or `bound355` caps all terms below 2^74 to 2^129. This caps exponents at 73 or 103.
  - Then `Pair.Verify.verified` (`decide +kernel`, 331 s) sieves away every remaining case using power residues and exact root tests.
- `Signatures.conjecture_of_sorted_exclusions` reduces exponents to 4 or an odd prime and sorts them.

**Note.** `c4_lt` alone is an unconditional, effective "abc for 4-full numbers": there are no large coprime triples of 4-full numbers. That is open classically; abc implies it. Beal for exponents ≥ 4 follows at once from it.

## 3. Architecture of the inequality proof
The import cone is 774 modules and 150,400 lines [read, computed]. `SpectralBound/Inequality.lean` [read] chains these steps:
1. Instances `Cone.costs`, `bose`, `univBose`, `profiles` and `Degree.penaltyTheory`.
2. `WindowPrice.from_inputs Gauss.existence sensorFormula` builds a pricing `System`.
3. `Jets.jets`.
4. `SpectralBound.source P s (NeutralSubstitution.rule PrimeEstimate.result P s)`.
5. `SpectralBound.bound PrimeEstimate.result h (Calibration.calibrate s P)`.

[read] `GlobalEstimate.bound` is a **limit argument**. Rate parameters r, g go to ∞, and the comparison uses primes with log p ∈ [r^48000, r^71000] (`Echo.primes`). The error terms vanish in the limit. [inferred] This looks like a tensor-power or amplification trick: you average over ever more auxiliary primes, which is why it needs PNT.

What the modules contain (line counts inside the cone):

| Directory | Lines | Content [mostly inferred from names, docstrings and structures] |
|---|---:|---|
| Transcendence/Tensor (Diagonal 24k, Tropical 3.7k, Robust 2.7k, Flat, WireGeometry, Price) | 37,354 | "Prices": tensor log-norms on planar site layouts with a soft-max direct-sum law. Main result `NoCrossing`, proved by a **diagonalisation/simulation argument** (`Diagonal/Final.diagonal_impossible`: a host network on a hypercube, panels, genus control, "stabilizer rank" techniques). |
| Transcendence/Arith | 11,112 | Places, adelic and local fields, Minkowski geometry of numbers, lattice counts |
| Transcendence/Schanuel (TensorPrice, TensorHeight, Cube, ThermalPrice) | 10,382 | Tensor heights and "thermal" prices |
| Beal/ProbeCalculus | 10,676 | "Reading calculus" (worlds, probes, taps) on top of prices |
| Transcendence/Shared (SpectralBooks: Wick, Fermion, Kernel, Energy) | 7,240 | Gaussian, Wick and fermionic spectral identities, probably for the θ constant |
| ExtendedRiemannHypothesis/Price | 7,230 | Definitions of `Price`, `FlexPrice` and `ColdPrice`; product formula for prices |
| Beal/JetBounds, Jets | 6.1k + 3.2k | Fontaine/Witt/prismatic approximate derivations; local jet estimates |
| Beal/Calibration | 6,022 | "Entropy calibration" (`Calibrated`): the packet and state construction |
| Profile, Cone, Bose, Degree, Sensor, Gauss, Width, WindowPrice, Segre, SectorTap | 2–5k each | Local p-adic "lab" models, measure laws (log-Haar), Gaussian systems, weak-composition penalties |
| Beal/PrimeEstimate | 1,436 | **PNT with de la Vallée Poussin error**, Mertens, primes in short intervals, built from scratch |
| Beal/SpectralBound | 1,904 | Final assembly: comparisons, total cost, markers |

- **Not used:** no modular forms, Frey curves or Galois representations, and no Baker theory or linear forms in logarithms (no such modules appear).
- **The route:** an adelic, entropy-style auxiliary construction (Siegel-lemma-like tensor "prices" with a product formula), jet refinements at p, and PNT-driven averaging.
- **Certificates [read]:** there is **no** `decide +kernel` certificate anywhere in the inequality cone. The decide uses there are small, and the slowest cone file builds in under 40 s.
- **Large certificates elsewhere:** `Pair.Verify` (331 s, the bulk sieve below the 2^74 to 2^129 caps), `Mordell.Certificate` (131 s), `Klein.Verify` (88 s), `Klein.SieveVerify*` and `Edwards.Verify`. These handle the small signatures (3,4,·) and (3,4,5).

## 4. Notes for a reviewer
1. **The strength of the claim is the main red flag [inferred].** `RationalBounds.c4_lt` is an explicit, effective abc-type theorem for powerful numbers, far beyond published mathematics. It also re-proves FLT (`Beal.fermatLastTheorem`). Kernel-checked does not mean well understood.
2. **The interfaces are props, and all are discharged [read].** `Costs`, `Bose`, `UnivBose`, `Profiles`, `PenaltyTheory`, `JetAPI`, `SensorFormula`, `Gauss.Existence`, `PrimeEstimate.Result` and `Calibrated` are classes or Props supplied as hypotheses and then proved, not assumed. The axiom check confirms none is left open.
3. **The jets condition [inferred].** It quantifies over *all* approximate derivations. That makes `fits` harder to satisfy, not easier, so it can only weaken the hypothesis side. Whether nonzero Jets exist does not affect soundness.
4. **`Stable` is a genuine GIT semistability condition [read].** It is satisfiable, for example with ≥ 3 spread-out flags. The `Null` / finiteness side conditions look standard.
5. **The vocabulary is idiosyncratic** (prices, labs, taps, thermal and cold, sensors, Bose, "neutral substitution") and has almost no docstrings. That makes human mapping to the literature hard. Expect a long paper-level write-up to be needed.
6. **`Classical.choice` is used ordinarily** (choose, `.choose` in taps, `open scoped Classical`). I saw no trick that trivialises a definition.

## 5. Verdict
- **Novelty [inferred]:** yes, this is a novel route. It is not Wiles/Frey/Ribet, not Darmon–Granville, and not Baker. It is an effective Diophantine-approximation method on ℙ¹ over CM fields (ℚ(i), ℚ(ζ₃) and Galois closures). It is powered by a new tensor-"price" calculus with its own diagonalisation lemma, Fontaine-type p-adic derivations and an asymptotic PNT averaging step. Its output is an explicit abc-for-powerful-numbers bound, followed by finite computation.
- **The crux to check first:** `OAI.NumberTheory.Beal.Spectral.inequality`, i.e. `SpectralInequality` in `Beal/Spectral.lean`. A mathematician should:
  1. test it numerically on CRT-built x ∈ ℤ² with three or more stable flags, checking that it does not contradict Liouville-sharp examples;
  2. then read `SpectralBound/GlobalEstimate.bound` and the `NeutralSubstitution.Rule` "product-formula inequality", the step where the real gain is produced.

  Below that, the most exotic ingredient is `Transcendence.Tensor.Diagonal` (`NoCrossing`, about 24k lines). Downstream, `Cyclic/Rational.c4_lt` is the cleanest checkable consequence to scrutinise.
