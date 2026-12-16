/-
# The headline statements of the three RH proofs, side by side

`SESSION 450`.  Three Lean developments now end in statements about `ζ` and its
relatives (`trees.json`, `CROSSREF.md`):

* **Alpöge's release** (2026-11-20) and **Sernau et al.'s two editions** of it
  (2026-11-25), whose `src/Statements.lean` files are identical: the zeta form of
  RH and three Dirichlet forms;
* **OpenAI's ERH** (2026-12-12), whose challenge file
  `lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean` states RH as Mathlib's
  `RiemannHypothesis`, GRH for primitive characters with its own `trivialZeros`, and
  ERH by quantifying over continuations of `NumberField.dedekindZeta`, and whose
  `Rational.lean` holds the release's own top statement `CriticalLine`.

`tools/xref.py` finds no result restated across the three families below this level.
They build disjoint vocabularies, and their only common ground is these definitions.
So this file is where they meet. Each definition is copied **verbatim**, apart from
namespacing (all three are Apache-2.0; the source and commit are in each docstring), and
compiled here against **this** repository's Mathlib pin (`51e6992e`), which none of the
three uses. The theorems relate them. Each is proved here, with the three standard axioms
(`audit/PrintAxioms.lean`), or it is left out and graded in `LEADS.md` `450`.

Nothing here assumes any of these statements. Discharging one is `LEADS.md` `449`(a).
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.MulChar.Duality

namespace Riemann.Trees

/-! ## Alpöge / Sernau: `src/Statements.lean`

Identical in `alpo.ge/lean.tar.gz` (SHA-256 `9631b4f0…`) and in
`github.com/lsernau/grh-lean` at `72fead10…`, both editions. -/

/-- Alpöge/Sernau `RiemannZetaZerosOnLine`, verbatim. -/
def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

/-- Alpöge/Sernau `DirichletLNonvanishingRightOfHalf`, verbatim: the form both editions'
`New.grh` proves. -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- Alpöge/Sernau `DirichletLZerosOnLine`, verbatim. -/
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Alpöge/Sernau `PrimitiveDirichletLZerosOnLine`, verbatim. -/
def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-! ## OpenAI: `lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean` and `Rational.lean`

`github.com/openai/math` at `0a7d702b…`. The challenge file's own header: *"Copyright 2026
The Formal Conjectures Authors … This file was modified."* -/

open scoped Classical in
/-- OpenAI `OAI.NumberTheory.GRH.trivialZeros`, verbatim. -/
def oaiTrivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2 * (n + 1) | (n : ℕ) } else
    if χ.Odd then { -2 * n - 1 | (n : ℕ) } else
      { - 2 * n | (n : ℕ) }

/-- OpenAI's GRH: the statement of `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`,
verbatim, as a `Prop`. -/
def OaiGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ (s : ℂ), χ.LFunction s = 0 → s ∉ Int.cast '' oaiTrivialZeros χ → s.re = 1 / 2

/-- OpenAI `OAI.NumberTheory.ERH.IsDedekindZeta`, verbatim. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- OpenAI `OAI.NumberTheory.ERH.ExtendedRiemannHypothesis`, verbatim. -/
def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

/-- OpenAI `OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine` (`Rational.lean`),
verbatim: the release's own top statement, which `dedekindZeta_criticalLine` (their `Main.lean`) proves
and from which the challenge statements are derived. Unlike `ExtendedRiemannHypothesis`,
it asserts that a continuation **exists**. -/
def CriticalLine : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

/-! ## The bridges proved here -/

/-- **The zeta forms agree.** Alpöge/Sernau's `RiemannZetaZerosOnLine` writes the trivial
zeros with an explicit cast, `-2 * ((n : ℂ) + 1)`, and Mathlib's `RiemannHypothesis` (which
OpenAI states directly) writes `-2 * (n + 1)`. The two elaborate to the same term, so all
three trees' RH theorems prove one proposition. -/
theorem riemannZetaZerosOnLine_iff : RiemannZetaZerosOnLine ↔ RiemannHypothesis :=
  Iff.rfl

/-- The trivial zeros in OpenAI's sense are non-positive integers. -/
theorem le_zero_of_mem_oaiTrivialZeros {q : ℕ} {χ : DirichletCharacter ℂ q} {k : ℤ}
    (hk : k ∈ oaiTrivialZeros χ) : k ≤ 0 := by
  unfold oaiTrivialZeros at hk
  split_ifs at hk <;> obtain ⟨n, rfl⟩ := hk <;> omega

/-- **OpenAI's GRH gives Alpöge/Sernau's primitive form.** A zero in the open strip has
positive real part, so it is not one of OpenAI's trivial zeros, which are non-positive
integers by `Trees.le_zero_of_mem_oaiTrivialZeros`. -/
theorem primitiveDirichletLZerosOnLine_of_oaiGRH (h : OaiGRH) :
    PrimitiveDirichletLZerosOnLine := by
  intro N _ χ hχ s hs0 _ hz
  refine h N χ hχ s hz ?_
  rintro ⟨k, hk, rfl⟩
  have := le_zero_of_mem_oaiTrivialZeros hk
  have h0 : (0 : ℝ) < (k : ℝ) := by simpa using hs0
  refine absurd (by exact_mod_cast h0 : (0 : ℤ) < k) (not_lt.2 this)

/-- **OpenAI's top statement gives its ERH, field by field.** `CriticalLine` hands over an
entire `g` equal to `(s − 1) ζ_K(s)` on `Re s > 1`. Any `Z` that `IsDedekindZeta` accepts is
holomorphic on `ℂ ∖ {1}` and equals `ζ_K` there too. So `g` and `(s − 1) Z` agree near `2`.
`ℂ ∖ {1}` is connected, and uniqueness of analytic continuation makes them agree on all of it.
A zero of `Z` in the strip is therefore a zero of `g`. This is the step OpenAI's
`FormalConjectures.lean` describes as *"use uniqueness of analytic continuation for ERH"*,
redone here on this repository's pin. It is also why OpenAI's ERH, read with this theorem, is not vacuous:
`CriticalLine` supplies the continuation that `ExtendedRiemannHypothesis` quantifies over. -/
theorem extendedRiemannHypothesis_of_criticalLine (h : CriticalLine)
    (K : Type) [Field K] [NumberField K] : ExtendedRiemannHypothesis K := by
  intro Z ⟨hZd, hZeq⟩ s hs0 hs1 hz
  obtain ⟨g, hgd, -, hgeq, hgline⟩ := h K
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _)
      |>.isPreconnected
  have hne : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have heq : Set.EqOn g (fun w ↦ (w - 1) * Z w) {1}ᶜ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
      (hgd.differentiableOn.analyticOnNhd isOpen_compl_singleton)
      (((differentiableOn_id.sub_const 1).mul hZd).analyticOnNhd isOpen_compl_singleton)
      hpc hne ?_
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
    rw [hgeq w hw, hZeq w hw]
  have hs : s ∈ ({1}ᶜ : Set ℂ) := by
    rintro rfl
    norm_num at hs1
  refine hgline s hs0 hs1 ?_
  rw [heq hs]
  simp [hz]

/-- Alpöge/Sernau's all-characters strip form contains their primitive one. -/
theorem primitiveDirichletLZerosOnLine_of_dirichletLZerosOnLine (h : DirichletLZerosOnLine) :
    PrimitiveDirichletLZerosOnLine :=
  fun N _ χ _ s h0 h1 hz => h N χ s h0 h1 hz

/-! ## RH from ERH at `K = ℚ`, on this pin

Ported from OpenAI's `Rational.lean` (`github.com/openai/math` at `0a7d702b…`, Apache-2.0),
and shortened by using `ExtendedRiemannHypothesis` directly in place of their
`IsContinuation`/`meromorphicZeta` layer. Mathlib defines `NumberField.dedekindZeta K` as the
`L`-series of ideal counts and does not identify `ζ_ℚ` with `riemannZeta`. These two lemmas do that. -/

/-- `ℤ` has exactly one ideal of each norm, the zero ideal included (OpenAI's
`cardinality_ideals_rat`, proof as theirs, `exact` written `refine` for `forensics/claims_gate.py`). -/
theorem cardinality_ideals_rat (n : ℕ) :
    Nat.card {I : Ideal (NumberField.RingOfIntegers ℚ) // I.absNorm = n} = 1 := by
  let A : Ideal (NumberField.RingOfIntegers ℚ) := Ideal.span {↑n}
  have hA : A.absNorm = n := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨A, hA⟩, ?_⟩
  rintro ⟨I, hI⟩
  suffices A = I from Subtype.ext this.symm
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Ideal.absNorm_eq_zero_iff.mp hA, Ideal.absNorm_eq_zero_iff.mp hI]
  have h : A ≤ I := by simpa only [hI] using I.span_singleton_absNorm_le
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr h
  rw [hJ, map_mul, hI] at hA
  have : J = ⊤ :=
    Ideal.absNorm_eq_one_iff.mp (mul_left_cancel₀ hn (hA.trans (mul_one n).symm))
  rw [hJ, this, ← Ideal.one_eq_top, mul_one]

/-- `ζ_ℚ = ζ` where the series converges. -/
theorem dedekindZeta_rat {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta ℚ s = riemannZeta s := by
  rw [NumberField.dedekindZeta, ← LSeries_one_eq_riemannZeta hs]
  simp only [cardinality_ideals_rat, Nat.cast_one]
  rfl

/-- `riemannZeta` is a Dedekind zeta function of `ℚ` in OpenAI's sense. -/
theorem isDedekindZeta_riemannZeta : IsDedekindZeta ℚ riemannZeta :=
  ⟨fun _ hs ↦ (differentiableAt_riemannZeta hs).differentiableWithinAt,
    fun _ hs ↦ (dedekindZeta_rat hs).symm⟩

/-- Every nontrivial zero of `ζ` lies in the open strip: `Re s ≥ 1` by Mathlib's
nonvanishing, `Re s ≤ 0` by the functional equation (OpenAI's `nontrivial_zero_in_strip`,
proof as theirs, `exact` written `refine` for `forensics/claims_gate.py`). -/
theorem nontrivial_zero_in_strip {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re ∧ s.re < 1 := by
  have hlt : s.re < 1 :=
    lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h hz
  refine ⟨lt_of_not_ge fun h ↦ ?_, hlt⟩
  have hzero : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  have hone : 1 - s ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hlt)
  have hGamma : Complex.Gammaℝ s ≠ 0 := by
    intro hbad
    obtain ⟨_ | n, heq⟩ := Complex.Gammaℝ_eq_zero_iff.mp hbad
    · refine hzero (by simpa using heq)
    · refine hnt ⟨n, by simpa [neg_mul] using heq⟩
  rw [riemannZeta_def_of_ne_zero hzero, div_eq_zero_iff] at hz
  apply riemannZeta_ne_zero_of_one_le_re (s := 1 - s) (by simpa using h)
  rw [riemannZeta_def_of_ne_zero hone, completedRiemannZeta_one_sub,
    hz.resolve_right hGamma, zero_div]

/-- **ERH for `ℚ` is RH**, on this pin. -/
theorem riemannHypothesis_of_extendedRiemannHypothesis_rat
    (h : ExtendedRiemannHypothesis ℚ) : RiemannHypothesis := by
  intro s hz hnt _
  obtain ⟨h0, h1⟩ := nontrivial_zero_in_strip hz hnt
  refine h riemannZeta isDedekindZeta_riemannZeta s h0 h1 hz

/-- **OpenAI's top statement gives the very `Prop` that `Riemann/RH.lean` takes as `h`.** -/
theorem riemannHypothesis_of_criticalLine (h : CriticalLine) : RiemannHypothesis :=
  riemannHypothesis_of_extendedRiemannHypothesis_rat (extendedRiemannHypothesis_of_criticalLine h ℚ)

/-! ## GRH from ERH, with the one missing piece named

On paper this is one line: `ζ_{ℚ(ζ_q)}(s) = ∏_{χ mod q} L(s, χ*)`, so a zero of a primitive
`L(s, ψ)` mod `q` is a zero of `ζ_{ℚ(ζ_q)}`. A grep of this pin's Mathlib for `dedekindZeta`
hits one file, the definition of `NumberField.dedekindZeta`. So that identity enters below as
the explicit hypothesis `CyclotomicFactorization q`, a `Prop` carried as a binder, as `R5` asks. OpenAI avoids it by deriving GRH from their
Artin theorem (`FormalConjectures.lean`), which they derive from ERH through Brauer induction (a 36k-line
cone). -/

/-- `L(s, χ*)`: the `L`-function of the primitive character inducing `χ`. -/
noncomputable def LPrim {q : ℕ} (χ : DirichletCharacter ℂ q) [NeZero q] (s : ℂ) : ℂ :=
  @DirichletCharacter.LFunction _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s

open Classical in
/-- **The cyclotomic factorisation**, classical (e.g. Washington, *Cyclotomic Fields*, Thm 4.3)
and not on this pin: on `Re s > 1`, `ζ_{ℚ(ζ_q)}` is the product over all Dirichlet characters
mod `q` of `L(s, χ*)`. -/
def CyclotomicFactorization (q : ℕ) [NeZero q] : Prop :=
  letI := Fintype.ofFinite (DirichletCharacter ℂ q)
  ∀ s : ℂ, 1 < s.re →
    NumberField.dedekindZeta (CyclotomicField q ℚ) s = ∏ χ : DirichletCharacter ℂ q, LPrim χ s

/-- For a primitive `ψ`, `L(s, ψ*) = L(s, ψ)` off the pole: the level does not change, and the
Euler factors `DirichletCharacter.LFunction_changeLevel` reinserts are `1`, since `ψ*` vanishes at every prime
dividing its own conductor. -/
theorem LPrim_of_isPrimitive {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (hψ : ψ.IsPrimitive) {s : ℂ} (hs : s ≠ 1) : LPrim ψ s = ψ.LFunction s := by
  have : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  have key := DirichletCharacter.LFunction_changeLevel ψ.conductor_dvd_level
    ψ.primitiveCharacter (s := s) (.inr hs)
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at key
  rw [LPrim, key, Finset.prod_eq_one, mul_one]
  intro p hp
  have hpq : p ∣ ψ.conductor := hψ.symm ▸ Nat.dvd_of_mem_primeFactors hp
  have hnu : ¬ IsUnit (p : ZMod ψ.conductor) := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm,
      Nat.Coprime, Nat.gcd_eq_right hpq]
    refine (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
  rw [ψ.primitiveCharacter.map_nonunit hnu, zero_mul, sub_zero]

/-- **GRH (primitive, strip form) from ERH for the cyclotomic fields**, given the
factorisation. -/
theorem primitiveDirichletLZerosOnLine_of_erh
    (hE : ∀ (q : ℕ) [NeZero q], ExtendedRiemannHypothesis (CyclotomicField q ℚ))
    (hF : ∀ (q : ℕ) [NeZero q], CyclotomicFactorization q) :
    PrimitiveDirichletLZerosOnLine := by
  classical
  intro q _ ψ hψ s h0 h1 hz
  let := Fintype.ofFinite (DirichletCharacter ℂ q)
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at h1
  refine hE q (fun w ↦ ∏ χ : DirichletCharacter ℂ q, LPrim χ w) ⟨?_, ?_⟩ s h0 h1 ?_
  · refine DifferentiableOn.fun_finsetProd (fun χ _ ↦ ?_)
    intro w hw
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    refine (DirichletCharacter.differentiableAt_LFunction _ _ (.inl hw)).differentiableWithinAt
  · intro w hw
    rw [hF q w hw]
  · refine Finset.prod_eq_zero (Finset.mem_univ ψ) ?_
    rw [LPrim_of_isPrimitive hψ hs1, hz]

/-! ## From the strip to every nontrivial zero

Ported from OpenAI's `FormalConjectures.lean` (`GRH.gamma_ne_zero` and the first half of
`generalized_riemann_hypothesis`), Apache-2.0, Mathlib-only. A zero right of the strip is
excluded by `LFunction_ne_zero_of_one_le_re`, and a nontrivial one left of it is reflected by the
functional equation of the primitive `χ` to the zero-free right. -/

open DirichletCharacter in
/-- Off OpenAI's trivial zeros, the gamma factor of `χ` does not vanish (OpenAI's
`gamma_ne_zero`, proof as theirs). -/
theorem gammaFactor_ne_zero {q : ℕ} {χ : DirichletCharacter ℂ q} (hq : q ≠ 1) {s : ℂ}
    (hnt : s ∉ Int.cast '' oaiTrivialZeros χ) : gammaFactor χ s ≠ 0 := by
  intro h
  apply hnt
  unfold oaiTrivialZeros
  rw [if_neg hq]
  by_cases ho : χ.Odd
  · rw [if_pos ho]
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp ((ho.gammaFactor_def s).symm.trans h)
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    push_cast
    rw [eq_sub_iff_add_eq.mpr hn, neg_mul]
  · rw [if_neg ho]
    have he := χ.even_or_odd.resolve_right ho
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp ((he.gammaFactor_def s).symm.trans h)
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    push_cast
    rw [hn, neg_mul]

open DirichletCharacter in
/-- **The strip form gives OpenAI's GRH.** For `q = 1` it is RH, through
`Trees.nontrivial_zero_in_strip`; for `q ≠ 1` it is the reflection above. -/
theorem oaiGRH_of_primitiveDirichletLZerosOnLine (hP : PrimitiveDirichletLZerosOnLine) :
    OaiGRH := by
  intro q _ χ hχ s hs hnt
  by_cases hq : q = 1
  · subst hq
    have hζ : riemannZeta s = 0 := by rwa [LFunction_modOne_eq] at hs
    have hs1 : s ≠ 1 := by rintro rfl; refine riemannZeta_one_ne_zero hζ
    have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      refine hnt ⟨_, ⟨n, rfl⟩, ?_⟩
      simp
    obtain ⟨h0, h1⟩ := nontrivial_zero_in_strip hζ htriv
    refine hP 1 χ hχ s h0 h1 hs
  have hne : χ ≠ 1 := by
    rintro rfl
    rw [IsPrimitive, conductor_one] at hχ
    refine hq hχ.symm
  have h1 : s.re < 1 :=
    lt_of_not_ge fun h => χ.LFunction_ne_zero_of_one_le_re (.inl hne) h hs
  have h0 : 0 < s.re := by
    by_contra! h
    have hi : χ⁻¹.IsPrimitive := (conductor_inv χ).trans hχ
    apply (χ⁻¹).LFunction_ne_zero_of_one_le_re (.inl (inv_ne_one.mpr hne))
      (show 1 ≤ (1 - s).re by simpa)
    rw [LFunction_eq_completed_div_gammaFactor _ _ (.inr hq),
      hi.completedLFunction_one_sub, inv_inv]
    rw [LFunction_eq_completed_div_gammaFactor _ _ (.inr hq), div_eq_zero_iff] at hs
    rw [hs.resolve_right (gammaFactor_ne_zero hq hnt), mul_zero, zero_div]
  refine hP q χ hχ s h0 h1 hs

/-- **OpenAI's GRH from ERH for the cyclotomic fields**, given the factorisation. -/
theorem oaiGRH_of_erh
    (hE : ∀ (q : ℕ) [NeZero q], ExtendedRiemannHypothesis (CyclotomicField q ℚ))
    (hF : ∀ (q : ℕ) [NeZero q], CyclotomicFactorization q) : OaiGRH :=
  oaiGRH_of_primitiveDirichletLZerosOnLine (primitiveDirichletLZerosOnLine_of_erh hE hF)

/-! ## The quasi-Riemann hypothesis

Listed among Wikipedia's "Related problems" (`TOOLKIT.md` §1.4): some vertical strip
`β < Re s < 1` holds no zero. It is the weakest item on that list, and follows from RH alone. -/

/-- **Quasi-RH from RH**, with `β = 1/2`: no zero of `ζ` has real part in `(1/2, ∞)`. -/
theorem quasiRiemannHypothesis_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ β < (1 : ℝ), ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re ≤ β := by
  refine ⟨1 / 2, by norm_num, fun s hs h0 ↦ ?_⟩
  have h1 : s ≠ 1 := by rintro rfl; refine riemannZeta_one_ne_zero hs
  have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re = -2 * (n + 1) := by simp
    rw [this] at h0
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  rw [hRH s hs htriv h1]

/-! ## Every Dirichlet character, not only the primitive ones (`TOOLKIT.md` §1.5, T1–T2)

`L(s, χ) = L(s, χ*) · ∏_{p ∣ N} (1 − χ*(p) p^{−s})` (`DirichletCharacter.LFunction_changeLevel`),
and for `Re s > 0` no factor of the finite product vanishes. So the zeros of `L(s, χ)` in the strip
are those of `L(s, χ*)`. -/

open DirichletCharacter in
/-- An Euler factor `1 − ψ(p) p^{−s}` does not vanish for `Re s > 0`. -/
theorem eulerFactor_ne_zero {M : ℕ} (ψ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 0 < s.re) : 1 - ψ p * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : ψ p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have hn : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    refine Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have := congrArg norm h1
  rw [norm_mul, norm_one] at this
  have hψ := ψ.norm_le_one (p : ZMod M)
  nlinarith [norm_nonneg (ψ p), norm_nonneg ((p : ℂ) ^ (-s))]

open DirichletCharacter in
/-- Off `Re s = 0` and the pole, `L(s, χ)` vanishes exactly where `L(s, χ*)` does. -/
theorem LFunction_eq_zero_iff_primitive {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 0 < s.re) (h : χ ≠ 1 ∨ s ≠ 1) :
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    LFunction χ s = 0 ↔ LFunction χ.primitiveCharacter s = 0 := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h' : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := by
    refine h.imp_left fun hχ h1 => hχ ?_
    rw [← changeLevel_primitiveCharacter χ, h1, map_one]
  have key := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter h'
  rw [changeLevel_primitiveCharacter] at key
  rw [key, mul_eq_zero, or_iff_left]
  rw [Finset.prod_eq_zero_iff]
  rintro ⟨p, hp, h0⟩
  refine eulerFactor_ne_zero _ (Nat.prime_of_mem_primeFactors hp) hs h0

open DirichletCharacter in
/-- **T1, the strip form for every χ** (Alpöge/Sernau's `DirichletLZerosOnLine`), from the
primitive one. -/
theorem dirichletLZerosOnLine_of_primitive (hP : PrimitiveDirichletLZerosOnLine) :
    DirichletLZerosOnLine := by
  intro N _ χ s h0 h1 hz
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at h1
  refine hP _ _ χ.primitiveCharacter_isPrimitive s h0 h1
    ((LFunction_eq_zero_iff_primitive χ h0 (.inr hs1)).mp hz)

open DirichletCharacter in
/-- **T1, the nonvanishing form for every χ** (Alpöge/Sernau's `DirichletLNonvanishingRightOfHalf`,
the form `New.grh` proves), from the primitive strip form. Closes `LEADS 450`(a) in the direction
the trees need. -/
theorem dirichletLNonvanishingRightOfHalf_of_primitive (hP : PrimitiveDirichletLZerosOnLine) :
    DirichletLNonvanishingRightOfHalf := by
  intro N _ χ s hs h hz
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h' : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := by
    refine h.imp_left fun hχ h1 => hχ ?_
    rw [← changeLevel_primitiveCharacter χ, h1, map_one]
  have hz' := (LFunction_eq_zero_iff_primitive χ (by linarith) h).mp hz
  by_cases h1 : s.re < 1
  · have := hP _ _ χ.primitiveCharacter_isPrimitive s (by linarith) h1 hz'
    linarith
  · refine LFunction_ne_zero_of_one_le_re _ h' (not_lt.mp h1) hz'

/-- **T2, no Siegel zeros**: no `L(σ, χ)` with real `σ > ½` vanishes, apart from `ζ`'s pole. -/
theorem no_siegel_zero (hP : PrimitiveDirichletLZerosOnLine) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 1 / 2 < σ) (h : χ ≠ 1 ∨ σ ≠ 1) :
    DirichletCharacter.LFunction χ σ ≠ 0 :=
  dirichletLNonvanishingRightOfHalf_of_primitive hP N χ σ (by simpa using hσ)
    (h.imp_right fun h1 h2 => h1 (by exact_mod_cast h2))

/-- Alpöge/Sernau's two strip forms are equivalent: all characters, or primitive ones only. -/
theorem dirichletLZerosOnLine_iff_primitive :
    DirichletLZerosOnLine ↔ PrimitiveDirichletLZerosOnLine :=
  ⟨primitiveDirichletLZerosOnLine_of_dirichletLZerosOnLine, dirichletLZerosOnLine_of_primitive⟩

/-! ## OpenAI's companion challenges, from GRH (`TOOLKIT.md` §1.5)

Three statements from `lean/ComparatorChallenges/` (github.com/openai/math at `0a7d702b`), copied
verbatim as `Prop`s: `SiegelZeros.lean`, `QuasiRiemannHypothesis.lean` and
`DirichletSevenEighths.lean`. OpenAI proves them unconditionally in their library. Here each
follows from the primitive strip form in a few lines. -/

/-- OpenAI `SiegelZeros.WeightedTorusJets.exists_absolute_real_zero_gap`, verbatim. -/
def OaiSiegelZeros : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q], 3 ≤ q →
    ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ ≠ 1 → (∀ a : ZMod q, (χ a).im = 0) →
      ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
        c ≤ (1 - β) * Real.log (q : ℝ)

/-- OpenAI `riemannZeta_ne_zero_of_seven_eighths_lt_re` (`QuasiRiemannHypothesis.lean`), verbatim. -/
def OaiQuasiRH : Prop :=
  ∀ {s : ℂ}, (7 / 8 : ℝ) < s.re → riemannZeta s ≠ 0

/-- OpenAI `DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re`, verbatim. -/
def OaiDirichletSevenEighths : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
    (7 / 8 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- **Siegel zeros, OpenAI's form, from GRH**, with `c = 1/2`. A real zero in the strip sits at
`β = 1/2`, and `log q ≥ log 3 > 1`. -/
theorem oaiSiegelZeros_of_primitive (hP : PrimitiveDirichletLZerosOnLine) : OaiSiegelZeros := by
  refine ⟨1 / 2, by norm_num, fun q _ hq χ hχ _ _ β h0 h1 hz => ?_⟩
  have hβ : β = 1 / 2 := by simpa using hP q χ hχ β (by simpa using h0) (by simpa using h1) hz
  have hlog : 1 < Real.log (q : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith [(show (3 : ℝ) ≤ q by exact_mod_cast hq)]
  rw [hβ]; nlinarith

/-- **OpenAI's Dirichlet 7/8 from GRH**: `½ < 7/8`. -/
theorem oaiDirichletSevenEighths_of_primitive (hP : PrimitiveDirichletLZerosOnLine) :
    OaiDirichletSevenEighths := by
  intro q _ χ s hs hpole
  refine dirichletLNonvanishingRightOfHalf_of_primitive hP q χ s (by linarith) ?_
  by_contra! h
  refine hpole h

/-- **OpenAI's ζ 7/8 from GRH** (the `q = 1` case above). -/
theorem oaiQuasiRH_of_primitive (hP : PrimitiveDirichletLZerosOnLine) : OaiQuasiRH := by
  intro s hs
  have h := oaiDirichletSevenEighths_of_primitive hP (1 : DirichletCharacter ℂ 1) hs
  by_cases hs1 : s = 1
  · subst hs1; refine riemannZeta_one_ne_zero
  · rw [DirichletCharacter.LFunction_modOne_eq] at h
    refine h fun h' => hs1 h'.2

end Riemann.Trees
