/-
# The cyclotomic factorisation, proved: GRH from ERH with no hypothesis left (`SESSION 452`)

`Trees.CyclotomicFactorization q` says `ζ_{ℚ(ζ_q)}(s) = ∏_{χ mod q} L(s, χ*)` for `Re s > 1`. In
`451` it entered `Trees.oaiGRH_of_erh` as a hypothesis. Here it is a theorem,
`cyclotomicFactorization`, so `oaiGRH_of_criticalLine` turns OpenAI's top statement into their GRH
by the textbook route. OpenAI's own route goes through Artin and Brauer induction.

**Route.** Both sides are Euler products over the rational primes, matched prime by prime. Write
`q = p^a m` with `p ∤ m`, and let `f` be the order of `p` mod `m`.
* Ideal side (`cyc_absNorm`, `cyc_count`): every prime over `p` has norm `p^f`, and there are `g` of
  them with `g f = φ(m)`. This is Mathlib's cyclotomic splitting (`IsCyclotomicExtension.Rat.inertiaDeg_eq`,
  `ramificationIdxIn_eq`) and the fundamental identity
  (`ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`).
* Character side (`prod_primitive_eq_prod_mod`, `prod_one_sub_char`): only characters through `m`
  see `p`, and `ψ ↦ ψ(p)` maps the characters mod `m` onto the `f`-th roots of unity with equal
  fibres, so `∏_χ (1 - χ*(p) X) = (1 - X^f)^{φ(m)/f}`.
* Euler product of `ζ_K` (`weight_sum` … `euler`): ported from OpenAI's
  `OAI/NumberTheory/Transcendence/Arith/Artin/AnalyticDedekind.lean` (github.com/openai/math at
  `0a7d702b`, Apache-2.0). Changes: `FinPlace K` became `HeightOneSpectrum (𝓞 K)`, their pin's
  `ite_eq_right`/`ite_eq_left` became `if_neg`/`if_pos`, and the tactic `exact` became `refine`.

Every theorem here has `#print axioms` = `[propext, Classical.choice, Quot.sound]`
(`audit/PrintAxioms.lean`).
-/
import Riemann.Trees
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Log.Summable

namespace Riemann.Trees.Cyclotomic

open Polynomial Finset

/-- Evaluation of Dirichlet characters at a unit, as a hom into `ℂˣ`. -/
noncomputable def evalUnit {m : ℕ} (u : (ZMod m)ˣ) : DirichletCharacter ℂ m →* ℂˣ where
  toFun ψ := ψ.toUnitHom u
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

theorem evalUnit_coe {m : ℕ} (u : (ZMod m)ˣ) (ψ : DirichletCharacter ℂ m) :
    (evalUnit u ψ : ℂ) = ψ u := by simp [evalUnit]

/-- A finite group, a hom: products over the group are powers of products over the range. -/
theorem prod_comp_hom {G : Type*} [CommGroup G] [Fintype G] [DecidableEq ℂˣ]
    (φ : G →* ℂˣ) (F : ℂ → ℂ) :
    ∏ g, F (φ g) = (∏ z ∈ univ.image φ, F z) ^ #{g | φ g = 1} := by
  rw [← prod_fiberwise_of_maps_to (g := φ) (t := univ.image φ) (fun g _ => mem_image_of_mem φ (mem_univ g)),
    ← prod_pow]
  refine prod_congr rfl fun z hz => ?_
  rw [prod_congr rfl (fun g hg => by rw [(mem_filter.mp hg).2]), prod_const]
  congr 1
  obtain ⟨g, -, rfl⟩ := mem_image.mp hz
  refine (MonoidHom.card_fiber_eq_of_mem_range φ ⟨g, rfl⟩ ⟨1, map_one φ⟩).trans ?_
  rfl


theorem prod_one_sub_nthRoots {d : ℕ} (hd : 0 < d) (x : ℂ) :
    ∏ z ∈ nthRootsFinset d (1 : ℂ), (1 - z * x) = 1 - x ^ d := by
  have hζ := Complex.isPrimitiveRoot_exp d hd.ne'
  set S := nthRootsFinset d (1 : ℂ)
  have hS : ∀ z, z ∈ S ↔ z ^ d = 1 := fun z => mem_nthRootsFinset hd 1
  have hne : ∀ z ∈ S, z ≠ 0 := fun z hz h => by
    rw [hS, h, zero_pow hd.ne'] at hz; refine zero_ne_one hz
  have gen : ∀ y : ℂ, ∏ z ∈ S, (1 - z * y) = (∏ z ∈ S, (-z⁻¹)) * (y ^ d - 1) := by
    intro y
    have hP := congrArg (Polynomial.eval y) (X_pow_sub_one_eq_prod hd hζ)
    simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at hP
    rw [hP, ← prod_mul_distrib]
    refine prod_nbij (fun z => z⁻¹) (fun z hz => ?_) (fun a _ b _ h => inv_injective h)
      (fun z hz => ⟨z⁻¹, ?_, inv_inv z⟩) (fun z hz => ?_)
    · rw [hS] at hz ⊢; rw [inv_pow, hz, inv_one]
    · rw [Finset.mem_coe, hS] at hz ⊢; rw [inv_pow, hz, inv_one]
    · field_simp [hne z hz]; ring
  have h0 := gen 0
  simp only [mul_zero, sub_zero, prod_const_one, zero_pow hd.ne', zero_sub, mul_neg, mul_one] at h0
  rw [gen x, show (∏ z ∈ S, (-z⁻¹)) = -1 by linear_combination h0]
  ring

open Polynomial in
theorem card_image_evalUnit {m : ℕ} [NeZero m] [DecidableEq ℂˣ] (u : (ZMod m)ˣ) :
    #(univ.image (evalUnit u)) = orderOf u := by
  set I := univ.image (evalUnit u)
  have hd : 0 < orderOf u := orderOf_pos u
  -- every value is an (orderOf u)-th root of unity
  have hroot : ∀ z ∈ I, (z : ℂ) ^ orderOf u = 1 := by
    intro z hz
    obtain ⟨ψ, -, rfl⟩ := mem_image.mp hz
    rw [evalUnit_coe, ← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
  have hle : #I ≤ orderOf u := by
    rw [← (Complex.isPrimitiveRoot_exp _ hd.ne').card_nthRootsFinset, ← card_map ⟨_, Units.val_injective⟩]
    refine card_le_card fun w hw => ?_
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hw
    refine (mem_nthRootsFinset hd 1).mpr (hroot z hz)
  -- Lagrange in the range, then separation of points by characters
  have hcard : Nat.card (evalUnit u).range = #I := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [I])
  have hpow : ∀ ψ : DirichletCharacter ℂ m, ψ (↑(u ^ #I)) = 1 := by
    intro ψ
    have h := pow_card_eq_one' (G := (evalUnit u).range) (x := ⟨_, ψ, rfl⟩)
    rw [hcard] at h
    have h1 : (evalUnit u ψ) ^ #I = 1 := by simpa using congrArg Subtype.val h
    rw [Units.val_pow_eq_pow_val, map_pow, ← evalUnit_coe, ← Units.val_pow_eq_pow_val, h1,
      Units.val_one]
  have hu : u ^ #I = 1 := by
    by_contra hne
    have hne' : ((u ^ #I : (ZMod m)ˣ) : ZMod m) ≠ 1 := fun h => hne (Units.ext h)
    obtain ⟨ψ, hψ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod m) ℂ hne'
    refine hψ (hpow ψ)
  refine le_antisymm hle (Nat.le_of_dvd (card_pos.mpr ⟨_, mem_image_of_mem _ (mem_univ 1)⟩)
    (orderOf_dvd_of_pow_eq_one hu))

/-- **The character side, mod `m`.** `∏_{ψ mod m} (1 - ψ(u) x) = (1 - x^f)^k`, `f = ord u`,
`k · f = φ(m)`. -/
theorem prod_one_sub_char {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) (x : ℂ) :
    ∃ k : ℕ, k * orderOf u = m.totient ∧
      ∏ ψ : DirichletCharacter ℂ m, (1 - ψ u * x) = (1 - x ^ orderOf u) ^ k := by
  classical
  have hd : 0 < orderOf u := orderOf_pos u
  set I := univ.image (evalUnit u)
  set k := #{ψ : DirichletCharacter ℂ m | evalUnit u ψ = 1}
  refine ⟨k, ?_, ?_⟩
  · -- |G| = |image| · |kernel|
    have hG : Fintype.card (DirichletCharacter ℂ m) = m.totient := by
      rw [← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
        Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    rw [← hG, ← card_image_evalUnit u, ← card_univ,
      card_eq_sum_card_fiberwise (f := evalUnit u) (t := I) (fun g _ => mem_image_of_mem _ (mem_univ g)),
      mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨g, -, rfl⟩ := mem_image.mp hz
    refine MonoidHom.card_fiber_eq_of_mem_range _ ⟨1, map_one _⟩ ⟨g, rfl⟩
  · have h := prod_comp_hom (evalUnit u) (fun z => 1 - z * x)
    simp only [evalUnit_coe] at h
    rw [h]
    congr 1
    -- the image, coerced to ℂ, is the set of `f`-th roots of unity
    have hmap : I.map ⟨_, Units.val_injective⟩ = nthRootsFinset (orderOf u) (1 : ℂ) := by
      refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
      · obtain ⟨z, hz, rfl⟩ := mem_map.mp hw
        obtain ⟨ψ, -, rfl⟩ := mem_image.mp hz
        refine (mem_nthRootsFinset hd 1).mpr ?_
        rw [Function.Embedding.coeFn_mk, evalUnit_coe, ← map_pow, ← Units.val_pow_eq_pow_val,
          pow_orderOf_eq_one, Units.val_one, map_one]
      · rw [card_map, card_image_evalUnit, (Complex.isPrimitiveRoot_exp _ hd.ne').card_nthRootsFinset]
    rw [← prod_one_sub_nthRoots hd x, ← hmap, prod_map]
    rfl


/-- Characters mod `q = p^a m` (`p ∤ m`): only those through `m` see `p`, and they see `ψ(p)`. -/
theorem prod_primitive_eq_prod_mod {q m p : ℕ} [NeZero q] [NeZero m] (hp : p.Prime)
    (hmq : m ∣ q) (hcop : ∀ d, d ∣ q → ¬ p ∣ d → d ∣ m) (hpm : ¬ p ∣ m) (x : ℂ) :
    ∏ χ : DirichletCharacter ℂ q, (1 - χ.primitiveCharacter p * x)
      = ∏ ψ : DirichletCharacter ℂ m, (1 - ψ p * x) := by
  classical
  have hpm' : IsCoprime (p : ℤ) m :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
  have hval : ∀ ψ : DirichletCharacter ℂ m,
      (DirichletCharacter.changeLevel hmq ψ).primitiveCharacter p = ψ p := by
    intro ψ
    have h1 := DirichletCharacter.primitiveCharacter_changeLevel_apply hmq ψ (p : ℤ)
    have h2 := DirichletCharacter.primitiveCharacter_apply_of_isCoprime ψ hpm'
    simp only [Int.cast_natCast] at h1 h2
    rw [h1, h2]
  set g := fun χ : DirichletCharacter ℂ q => 1 - χ.primitiveCharacter p * x
  have e1 : ∏ ψ : DirichletCharacter ℂ m, (1 - ψ p * x)
      = ∏ ψ : DirichletCharacter ℂ m, g (DirichletCharacter.changeLevel hmq ψ) :=
    prod_congr rfl fun ψ _ => by simp only [g, hval]
  rw [e1, ← prod_image (fun a _ b _ h => DirichletCharacter.changeLevel_injective hmq h)]
  symm
  refine prod_subset (subset_univ _) fun χ _ hχ => ?_
  by_cases hdvd : p ∣ χ.conductor
  · have : ¬ IsUnit (p : ZMod χ.conductor) := by
      rw [ZMod.isUnit_prime_iff_not_dvd hp]; refine not_not.mpr hdvd
    simp only [g]
    rw [MulChar.map_nonunit _ this, zero_mul, sub_zero]
  · exfalso
    have hcm : χ.conductor ∣ m := hcop _ χ.conductor_dvd_level hdvd
    have hft : χ.FactorsThrough m :=
      (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hmq).mpr hcm
    refine hχ (mem_image.mpr ⟨hft.χ₀, mem_univ _, hft.eq_changeLevel.symm⟩)


section Ideal
open Ideal NumberField

variable (q : ℕ) [NeZero q] (p : ℕ) [hp : Fact p.Prime]

local notation "K" => CyclotomicField q ℚ

set_option backward.isDefEq.respectTransparency false in
theorem cyc_absNorm (m a : ℕ) (hq : q = p ^ a * m) (hm : ¬ p ∣ m)
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (span {(p : ℤ)})] :
    absNorm P = p ^ orderOf (p : ZMod m) := by
  have hP : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance
    (Ideal.ne_bot_of_liesOver_of_ne_bot (p := span {(p : ℤ)}) (by simpa using hp.out.ne_zero) P)
  rw [absNorm_eq_pow_inertiaDeg' P hp.out, inertiaDeg'_eq_inertiaDeg]
  rcases a with _ | k
  · simp only [pow_zero, one_mul] at hq
    subst hq
    refine IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K P hm ▸ rfl
  · refine congrArg _ (IsCyclotomicExtension.Rat.inertiaDeg_eq q K P hq hm)

set_option backward.isDefEq.respectTransparency false in
theorem cyc_count (m a : ℕ) (hq : q = p ^ a * m) (hm : ¬ p ∣ m) :
    (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard * orderOf (p : ZMod m) = m.totient := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {q} ℚ K
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (span {(p : ℤ)}) (𝓞 K) Gal(K/ℚ)
  have hcard : Nat.card Gal(K/ℚ) = q.totient := by
    rw [IsGalois.card_aut_eq_finrank,
      IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos q))]
  have hm0 : m ≠ 0 := by rintro rfl; simp at hq; refine NeZero.ne q hq
  have hcop : (p ^ a).Coprime m := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hm)
  rcases a with _ | k
  · simp only [pow_zero, one_mul] at hq
    subst hq
    rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hm,
      IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hm, one_mul, hcard] at h
    refine h
  · have : NeZero m := ⟨hm0⟩
    rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq q K hq hm,
      IsCyclotomicExtension.Rat.inertiaDegIn_eq q K hq hm, hcard, show q.totient = p ^ k * (p - 1) * m.totient by
        rw [hq, Nat.totient_mul hcop, Nat.totient_prime_pow_succ hp.out]] at h
    have hpos : 0 < p ^ k * (p - 1) := Nat.mul_pos (pow_pos hp.out.pos _) (Nat.sub_pos_of_lt hp.out.one_lt)
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    rw [← h]; ring

end Ideal

section Euler
open NumberField IsDedekindDomain Filter
open scoped Topology

noncomputable section

variable (K : Type) [Field K] [NumberField K]

def weight (s : ℂ) (I : Ideal (𝓞 K)) : ℂ := (I.absNorm : ℂ) ^ (-s)

abbrev count (n : ℕ) := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}

variable {s : ℂ}

lemma lsum (hs : 1 < s.re) : LSeriesSummable (fun n => count K n) s := by
  obtain ⟨x,hx,hx'⟩ := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))).and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds hs))).exists
  have h : LSeriesSummable (fun n => count K n) x := by
    by_contra hn
    refine right_ne_zero_of_mul hx (LSeries.eq_zero_of_not_LSeriesSummable _ _ hn)
  refine LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (h.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr hx'))

lemma weight_sum (hs : 1 < s.re) : HasSum (weight K s) (dedekindZeta K s) := by
  let T (n : ℕ) := {I : Ideal (𝓞 K) // I.absNorm = n}
  let e : (Σ n, T n) ≃ Ideal (𝓞 K) := Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) => I.absNorm)
  have hfin (n) : Finite (T n) := (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
  let ft (n) := Fintype.ofFinite (T n)
  have hz : s ≠ 0 := by rintro rfl; norm_num at hs
  apply e.hasSum_iff.mp
  have hw : weight K s ∘ e = (fun i => (i.1 : ℂ)^(-s)) := by
    funext ⟨n,I⟩; change ((I.val.absNorm : ℕ) : ℂ)^_ = _
    rw [I.prop]
  let f (n : ℕ) := LSeries.term (fun n => count K n) s n
  have hf (n) : f n = (Nat.card (T n) : ℂ) * (n : ℂ)^(-s) := by
    rw [Complex.cpow_neg, ← div_eq_mul_inv]
    unfold f LSeries.term; split
    · subst n; simp [Complex.zero_cpow hz]
    rfl
  have hsum : Summable f := lsum K hs
  rw [hw]
  let g (i : Σ n, T n) := (i.1 : ℂ)^(-s)
  have hg : Summable g := by
    refine (summable_sigma_of_nonneg (fun i => norm_nonneg (g i)) |>.mpr
      ⟨fun _ => (hasSum_fintype _).summable, hsum.norm.congr (fun n => ?_)⟩).of_norm
    rw [hf]; simp [g]
  apply hg.hasSum_iff.mpr
  rw [hg.tsum_sigma]
  change _ = ∑' n, f n
  refine tsum_congr fun n => by rw [hf]; simp [g]

open scoped Classical
variable {K}

def omitWeight (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  if ∀ v ∈ S, ¬ v.asIdeal ∣ I then weight K s I else 0

lemma omitWeight_le (S : Finset (HeightOneSpectrum (𝓞 K))) (I) :
    ‖omitWeight S s I‖ ≤ ‖weight K s I‖ := by unfold omitWeight; split <;> simp

lemma weight_insert (S : Finset (HeightOneSpectrum (𝓞 K))) {v} (hv : v ∉ S) (I) :
    omitWeight S s (v.asIdeal * I) = weight K s v.asIdeal * omitWeight S s I := by
  have he : (∀ w ∈ S, ¬ w.asIdeal ∣ v.asIdeal * I) ↔ (∀ w ∈ S, ¬ w.asIdeal ∣ I) := by
    refine forall_congr' fun w => forall_congr' fun hw => ?_
    have h : ¬ w.asIdeal ∣ v.asIdeal := fun hd =>
      hv ((IsDedekindDomain.HeightOneSpectrum.ext
        (v.isMaximal.eq_of_le (w.isPrime.ne_top) (Ideal.dvd_iff_le.mp hd))).symm ▸ hw)
    simp only [w.prime.dvd_mul,h,false_or]
  rw [omitWeight, omitWeight]
  simp only [he]; split
  · simp [weight,Complex.natCast_mul_natCast_cpow]
  · rw [mul_zero]

lemma excise (S : Finset (HeightOneSpectrum (𝓞 K))) (hs : 1 < s.re) :
    ∑' I, omitWeight S s I =
      (∏ v ∈ S, (1 - weight K s v.asIdeal)) * dedekindZeta K s := by
  have hw (T) : Summable (omitWeight T s) :=
    (weight_sum K hs).summable.norm.of_norm_bounded (omitWeight_le T)
  induction S using Finset.induction_on with
  | empty => simpa [omitWeight] using (weight_sum K hs).tsum_eq
  | @insert v S hv ih =>
    rw [Finset.prod_insert hv,mul_assoc,← ih,sub_mul,one_mul]
    rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,← (hw S).tsum_sub (hw _)]
    have hj := mul_right_injective₀ v.prime.ne_zero
    rw [← hj.tsum_eq (f := fun I => omitWeight S s I - omitWeight (insert v S) s I)]
    · rw [← tsum_mul_left]
      refine tsum_congr fun I => ?_
      rw [weight_insert S hv, show omitWeight (insert v S) s (v.asIdeal * I) = 0 from
        if_neg (fun h => h v (by simp) (dvd_mul_right ..)),sub_zero]
    · intro I hI
      by_cases hd : v.asIdeal ∣ I
      · obtain ⟨J,rfl⟩ := hd
        refine ⟨J,rfl⟩
      · simp [omitWeight,hd] at hI

variable (K)

lemma excise_tendsto (hs : 1 < s.re) :
    Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) =>
      (∏ v ∈ S, (1 - weight K s v.asIdeal)) * dedekindZeta K s) atTop (𝓝 1) := by
  simp_rw [← fun S => excise S hs]
  rw [show (1 : ℂ) = ∑' I : Ideal (𝓞 K), if I = 1 then (1 : ℂ) else 0 from by simp]
  refine tendsto_tsum_of_dominated_convergence (weight_sum K hs).summable.norm
    (fun I => ?_) (Eventually.of_forall omitWeight_le)
  refine tendsto_nhds_of_eventually_eq ?_
  split
  · next h =>
    subst I
    refine Eventually.of_forall fun S => by
      rw [omitWeight,if_pos (fun v _ => v.prime.not_dvd_one)]; simp [weight]
  next hi =>
    by_cases hz : I = 0
    · have h : s ≠ 0 := by rintro rfl; norm_num at hs
      subst I
      refine Eventually.of_forall fun S => by simp [omitWeight,weight,h]
    obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal I (by simpa using hi)
    let v : HeightOneSpectrum (𝓞 K) := ⟨M,hM.isPrime,ne_bot_of_le_ne_bot hz hm⟩
    filter_upwards [eventually_ge_atTop ({v} : Finset (HeightOneSpectrum (𝓞 K)))] with S hS
    refine if_neg (fun h => h v (hS (by simp)) (Ideal.dvd_iff_le.mpr hm))

theorem euler (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) => (1 - weight K s v.asIdeal)⁻¹) (dedekindZeta K s) := by
  have h := excise_tendsto K hs
  rw [← div_one (dedekindZeta K s)]
  refine Tendsto.congr' ?_ (tendsto_const_nhds.div h one_ne_zero)
  filter_upwards [h.eventually_ne one_ne_zero] with S hS
  dsimp
  rw [Finset.prod_inv_distrib, mul_comm _ (dedekindZeta K s), ← div_div,
    div_self (right_ne_zero_of_mul hS), one_div]


variable {K} in
/-- **`ζ_K(s) ≠ 0` for `Re s > 1`** (`TOOLKIT.md` §1.5, T4, first part): the Euler product converges
absolutely, so its value is the inverse of a nonzero convergent product. -/
theorem dedekindZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  set a : HeightOneSpectrum (𝓞 K) → ℂ := fun v => weight K s v.asIdeal
  have hsum : Summable fun v => ‖-a v‖ := by
    simp only [norm_neg]
    refine (weight_sum K hs).summable.norm.comp_injective fun v w h => ?_
    refine HeightOneSpectrum.ext h
  have hne : ∀ v, 1 + -a v ≠ 0 := by
    intro v h
    have h1 : a v = 1 := by linear_combination -h
    have hlt : ‖a v‖ < 1 := by
      have hN : 1 < (v.asIdeal.absNorm : ℝ) := by
        have h2 : v.asIdeal.absNorm ≠ 1 := by
          rw [Ne, Ideal.absNorm_eq_one_iff]; refine v.isPrime.ne_top
        have h0 : v.asIdeal.absNorm ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]; refine v.ne_bot
        exact_mod_cast (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨h0, h2⟩)
      simp only [a, weight]
      rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hN.trans' zero_lt_one), Complex.neg_re]
      refine Real.rpow_lt_one_of_one_lt_of_neg hN (by linarith)
    rw [h1, norm_one] at hlt; refine lt_irrefl _ hlt
  have hP := tprod_one_add_ne_zero_of_summable hne hsum
  have hinv := ((multipliable_one_add_of_summable hsum).hasProd).inv₀ hP
  have heq := (euler K hs).unique (by simpa [a, sub_eq_add_neg] using hinv)
  rw [heq]; refine inv_ne_zero hP

end

end Euler

section Assembly
open Ideal NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

/-- The rational prime under a finite place. -/
noncomputable def underPrime (v : HeightOneSpectrum (𝓞 K)) : Nat.Primes :=
  haveI : NeZero v.asIdeal := ⟨v.ne_bot⟩
  ⟨absNorm (Ideal.under ℤ v.asIdeal), Nat.absNorm_under_prime _⟩

omit [NumberField K] in
theorem liesOver_of_underPrime {v : HeightOneSpectrum (𝓞 K)} {p : Nat.Primes}
    (h : underPrime v = p) : v.asIdeal.LiesOver (span {((p : ℕ) : ℤ)}) := by
  have hv : absNorm (Ideal.under ℤ v.asIdeal) = p := congrArg Subtype.val h
  have := Int.liesOver_span_absNorm v.asIdeal
  rwa [hv] at this

/-- The places over `p` are the primes over `p`. -/
noncomputable def fiberEquiv (p : Nat.Primes) :
    {v : HeightOneSpectrum (𝓞 K) // underPrime v = p} ≃ primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K) where
  toFun v := ⟨v.1.asIdeal, v.1.isPrime, liesOver_of_underPrime v.2⟩
  invFun P :=
    haveI := P.2.2
    ⟨⟨P.1, P.2.1, ne_bot_of_liesOver_of_ne_bot (p := span {((p : ℕ) : ℤ)})
      (by simpa using p.2.ne_zero) P.1⟩, Subtype.ext (by
        change absNorm (Ideal.under ℤ P.1) = p
        rw [← over_def P.1 (span {((p : ℕ) : ℤ)})]
        simp)⟩
  left_inv v := rfl
  right_inv P := rfl

noncomputable instance (p : Nat.Primes) : Fintype {v : HeightOneSpectrum (𝓞 K) // underPrime v = p} :=
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  haveI : (span {((p : ℕ) : ℤ)}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime p
  haveI : Finite (primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K)) :=
    (IsDedekindDomain.primesOver_finite _ _).to_subtype
  haveI := Finite.of_equiv _ (fiberEquiv (K := K) p).symm
  Fintype.ofFinite _

open DirichletCharacter in
/-- **The cyclotomic factorisation**: for `Re s > 1`,
`ζ_{ℚ(ζ_q)}(s) = ∏_{χ mod q} L(s, χ*)`, both sides as Euler products matched prime by prime. -/
theorem cyclotomicFactorization (q : ℕ) [NeZero q] : CyclotomicFactorization q := by
  classical
  intro s hs
  -- the left side, regrouped by the rational prime underneath
  have hL : HasProd (fun p : Nat.Primes =>
      ∏ v : {v : HeightOneSpectrum (𝓞 (CyclotomicField q ℚ)) // underPrime v = p},
        (1 - weight (CyclotomicField q ℚ) s v.1.asIdeal)⁻¹)
      (dedekindZeta (CyclotomicField q ℚ) s) := by
    have h := euler (CyclotomicField q ℚ) hs
    rw [← (Equiv.sigmaFiberEquiv underPrime).hasProd_iff] at h
    refine h.sigma fun p => ?_
    refine hasProd_fintype _
  -- the right side: a finite product of Euler products
  have hR : HasProd (fun p : Nat.Primes => ∏ χ : DirichletCharacter ℂ q,
      (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))⁻¹) (∏ χ : DirichletCharacter ℂ q, LPrim χ s) := by
    refine hasProd_prod fun χ _ => ?_
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    change HasProd _ (LFunction χ.primitiveCharacter s)
    rw [LFunction_eq_LSeries _ hs]
    refine LSeries_eulerProduct_hasProd _ hs
  -- prime by prime
  have hloc : ∀ p : Nat.Primes,
      ∏ v : {v : HeightOneSpectrum (𝓞 (CyclotomicField q ℚ)) // underPrime v = p},
        (1 - weight (CyclotomicField q ℚ) s v.1.asIdeal)⁻¹
      = ∏ χ : DirichletCharacter ℂ q, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))⁻¹ := by
    intro p
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    obtain ⟨a, m, hm, hq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne q) p p.2.ne_one
    have hm0 : m ≠ 0 := by rintro rfl; simp at hq; refine NeZero.ne q hq
    have : NeZero m := ⟨hm0⟩
    set X : ℂ := (p : ℂ) ^ (-s)
    set f := orderOf ((p : ℕ) : ZMod m)
    have hcopm : (p : ℕ).Coprime m := (Nat.Prime.coprime_iff_not_dvd p.2).mpr hm
    -- ideal side
    have hw : ∀ v : {v : HeightOneSpectrum (𝓞 (CyclotomicField q ℚ)) // underPrime v = p},
        (1 - weight (CyclotomicField q ℚ) s v.1.asIdeal)⁻¹ = (1 - X ^ f)⁻¹ := by
      intro v
      have := liesOver_of_underPrime v.2
      have := v.1.isPrime
      rw [weight, cyc_absNorm q p m a hq hm v.1.asIdeal, Nat.cast_pow,
        ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    rw [prod_congr rfl fun v _ => hw v, prod_const, card_univ,
      Fintype.card_congr (fiberEquiv p), ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    -- character side
    rw [prod_inv_distrib, prod_primitive_eq_prod_mod p.2 (Dvd.intro_left _ hq.symm)
      (fun d hd hpd => (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd p.2).mpr hpd)).symm.dvd_of_dvd_mul_left
        (hq ▸ hd)) hm X]
    obtain ⟨k, hk, hprod⟩ := prod_one_sub_char (ZMod.unitOfCoprime (p : ℕ) hcopm) X
    have hu : ((ZMod.unitOfCoprime (p : ℕ) hcopm : (ZMod m)ˣ) : ZMod m) = ((p : ℕ) : ZMod m) :=
      ZMod.coe_unitOfCoprime _ _
    have ho : orderOf (ZMod.unitOfCoprime (p : ℕ) hcopm) = f := by rw [← orderOf_units, hu]
    rw [ho] at hk hprod
    simp only [hu] at hprod
    rw [hprod, ← inv_pow]
    congr 1
    have hg := cyc_count q p m a hq hm
    have hf : 0 < f := ho ▸ orderOf_pos _
    refine Nat.eq_of_mul_eq_mul_right hf (hg.trans hk.symm)
  rw [funext hloc] at hL
  refine hL.unique ?_
  convert hR

/-- **GRH from ERH, with no further hypothesis.** OpenAI's full GRH statement from ERH for the
cyclotomic fields alone. -/
theorem oaiGRH_of_erh_cyclotomic
    (hE : ∀ (q : ℕ) [NeZero q], ExtendedRiemannHypothesis (CyclotomicField q ℚ)) : OaiGRH :=
  oaiGRH_of_erh hE fun _ _ => cyclotomicFactorization _

/-- **OpenAI's top statement gives their GRH** on this pin, by the textbook route rather than
through Artin. -/
theorem oaiGRH_of_criticalLine (h : CriticalLine) : OaiGRH :=
  oaiGRH_of_erh_cyclotomic fun _ _ => extendedRiemannHypothesis_of_criticalLine h _

/-- The same, in Alpöge's and Sernau's primitive strip form. -/
theorem primitiveDirichletLZerosOnLine_of_criticalLine (h : CriticalLine) :
    PrimitiveDirichletLZerosOnLine :=
  primitiveDirichletLZerosOnLine_of_oaiGRH (oaiGRH_of_criticalLine h)

/-- **OpenAI's top statement gives Sernau's `New.grh` statement**: every Dirichlet `L`, every
character, nonvanishing right of `½`. -/
theorem dirichletLNonvanishingRightOfHalf_of_criticalLine (h : CriticalLine) :
    DirichletLNonvanishingRightOfHalf :=
  dirichletLNonvanishingRightOfHalf_of_primitive (primitiveDirichletLZerosOnLine_of_criticalLine h)

/-- **T4, off the line `Re s = 1`**: under ERH, a continuation `Z` of `ζ_K` satisfies
`Z s ≠ 0` whenever `Re s > ½` and `Re s ≠ 1`. That line is Landau's theorem (the prime ideal theorem's
input), and it is not in OpenAI's `CriticalLine`. -/
theorem dedekindZeta_continuation_ne_zero {K : Type} [Field K] [NumberField K]
    (hE : ExtendedRiemannHypothesis K) {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z) {s : ℂ}
    (hs : 1 / 2 < s.re) (h1 : s.re ≠ 1) : Z s ≠ 0 := by
  intro hz
  rcases lt_or_gt_of_ne h1 with h | h
  · have := hE Z hZ s (by linarith) h hz
    linarith
  · rw [hZ.2 s h] at hz
    refine dedekindZeta_ne_zero_of_one_lt_re h hz

/-- T4 from OpenAI's top statement. -/
theorem dedekindZeta_continuation_ne_zero_of_criticalLine (h : CriticalLine)
    (K : Type) [Field K] [NumberField K] {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z) {s : ℂ}
    (hs : 1 / 2 < s.re) (h1 : s.re ≠ 1) : Z s ≠ 0 :=
  dedekindZeta_continuation_ne_zero (extendedRiemannHypothesis_of_criticalLine h K) hZ hs h1

open DirichletCharacter in
/-- **T4 in full for the cyclotomic fields**, with no hypothesis at all: a continuation of
`ζ_{ℚ(ζ_q)}` does not vanish on `Re s = 1` (`s ≠ 1`). By uniqueness of continuation it is
`∏_χ L(s, χ*)` on `ℂ ∖ {1}`, and Mathlib's `DirichletCharacter.LFunction_ne_zero_of_one_le_re` covers each factor. -/
theorem cyclotomic_continuation_ne_zero_of_one_le_re (q : ℕ) [NeZero q]
    {Z : ℂ → ℂ} (hZ : IsDedekindZeta (CyclotomicField q ℚ) Z) {s : ℂ}
    (hs : 1 ≤ s.re) (hs1 : s ≠ 1) : Z s ≠ 0 := by
  classical
  let := Fintype.ofFinite (DirichletCharacter ℂ q)
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _)
      |>.isPreconnected
  have hW : DifferentiableOn ℂ (fun w => ∏ χ : DirichletCharacter ℂ q, LPrim χ w) {1}ᶜ := by
    refine DifferentiableOn.fun_finsetProd (fun χ _ => ?_)
    intro w hw
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    refine (differentiableAt_LFunction _ _ (.inl hw)).differentiableWithinAt
  have heq : Set.EqOn Z (fun w => ∏ χ : DirichletCharacter ℂ q, LPrim χ w) {1}ᶜ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
      (hZ.1.analyticOnNhd isOpen_compl_singleton) (hW.analyticOnNhd isOpen_compl_singleton)
      hpc (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ)) ?_
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
    rw [hZ.2 w hw, cyclotomicFactorization q w hw]
  rw [heq hs1, Finset.prod_ne_zero_iff]
  intro χ _
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  refine LFunction_ne_zero_of_one_le_re _ (.inr hs1) hs

end Assembly

end Riemann.Trees.Cyclotomic
