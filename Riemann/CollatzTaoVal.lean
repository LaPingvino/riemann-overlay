import Riemann.CollatzTaoMix

/-!
# Tao's Collatz paper, §4: the 2-adic distribution of the valuation vector

Tao (arXiv 1909.03562), Proposition 1.9: if `N mod 2^{n'}` is close to uniform on odd residues and `n' ≥ (2+c₀)n`, then the
`n`-Syracuse valuation vector of `N` is close to `Geom(2)^n` in total variation.

The route here is an ℓ¹ form. By Lemma 2.1 (`card_matches`), a valuation vector `l` with `Σl < n'` is the event that `N` lies in a
union of `2^{n'−Σl−1}` odd classes mod `2^{n'}`. So the total error over such vectors is bounded by the total-variation error of
`N mod 2^{n'}`, with no counting or Stirling estimate needed.

* `555`: `card_filter_range_mul`, `card_matches_pow` (Lemma 2.1 at modulus `2^k`, `k ≥ Σl + 1`), `matches_odd`, `matches_unique`,
  and **`sum_abs_matches_le`**: `Σ_{l∈L} |P(Matches l) − 2^{−Σl}| ≤ Σ_{c<2^k odd} |P(N ≡ c) − 2^{−(k−1)}|` for valuation vectors of
  one length with `Σl + 1 ≤ k`.
* `556`: `vlist` (Tao's `a_i = b_i + 1`), `vlist_pos`, `vlist_length`, `vlist_sum`, `vlist_inj`, `weight_eq_vlist`, `Pr_vsum_ge`
  (`P(Σ(b_i+1) ≥ k) ≤ 3^n(2/3)^k`), `PN`, `sum_PN_le_one`, `sum_abs_PN_small_le`, `smallSet`, `mem_smallSet`, `Pr_eq_tsum`,
  `sum_smallSet_weight`, and **`prop19`**: for a probability weight `μ` on a finite set, every finite set `F` of `n`-vectors has
  `Σ_{b∈F} |P_N(b) − 2^{−|b|}| ≤ 2δ + 2·3^n(2/3)^k`, where `δ` is the total-variation error of `N mod 2^k`. With `k ≥ 3n` the
  second term is `≤ 2(8/9)^n`.
-/

open Finset

namespace Riemann.Collatz.Tao.Val

open Riemann.Collatz.Tao

/-! ## Lemma 2.1 at a finer modulus, and the ℓ¹ bound (`SESSION 555`) -/

/-- Counting in blocks: a predicate depending on `c mod M` holds on `Q` times as many `c < M·Q` as `c < M`. -/
theorem card_filter_range_mul {P : ℕ → Prop} [DecidablePred P] {M : ℕ} (hP : ∀ c, P c ↔ P (c % M)) (Q : ℕ) :
    ((range (M * Q)).filter P).card = Q * ((range M).filter P).card := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [card_filter, mul_add, mul_one, sum_range_add, ← card_filter, ih, add_mul, one_mul, card_filter]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have : (M * Q + i) % M = i := by
      rw [Nat.mul_add_mod_self_left]; refine Nat.mod_eq_of_lt (mem_range.mp hi)
    simp only [hP (M * Q + i), this]

open Classical in
/-- **Lemma 2.1 at a finer modulus**: for `s + 1 ≤ k`, `2^{k−s−1}` residues `c < 2^k` have valuation vector `l`. -/
theorem card_matches_pow (l : List ℕ) (hl : ∀ a ∈ l, 1 ≤ a) {k : ℕ} (hk : l.sum + 1 ≤ k) :
    ((range (2 ^ k)).filter fun c => Matches l c).card = 2 ^ (k - (l.sum + 1)) := by
  classical
  have e : 2 ^ k = 2 ^ (l.sum + 1) * 2 ^ (k - (l.sum + 1)) := by rw [← pow_add]; congr 1; omega
  rw [e, card_filter_range_mul (matches_iff_mod l hl), card_matches l hl, mul_one]

theorem matches_odd {l : List ℕ} (hl : ∀ a ∈ l, 1 ≤ a) {N : ℕ} (h : Matches l N) : N % 2 = 1 := by
  cases l with
  | nil => refine h
  | cons a l =>
    obtain ⟨h1, -⟩ := h
    have ha : 1 ≤ a := hl a (by simp)
    by_contra hN
    have h3 : (3 * N + 1) % 2 = 1 := by omega
    have : padicValNat 2 (3 * N + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    omega

/-- Two valuation vectors of the same length that both match `N` are equal. -/
theorem matches_unique : ∀ {l l' : List ℕ}, l.length = l'.length → ∀ {N : ℕ}, Matches l N → Matches l' N → l = l'
  | [], [], _, _, _, _ => rfl
  | a :: l, a' :: l', hlen, N, ⟨h1, h2⟩, ⟨h1', h2'⟩ => by
    rw [← h1, ← h1', matches_unique (by simpa using hlen) h2 h2']

open Classical in
/-- **The ℓ¹ form of Prop 1.9's main step.** Let `μ` be a weight on a finite set `S`, `Q c` its mass on `N ≡ c mod 2^k`, and `L`
a finite set of valuation vectors of a common length with `Σl + 1 ≤ k`. Then
`Σ_{l ∈ L} |P(Matches l) − 2^{−Σl}| ≤ Σ_{c < 2^k odd} |Q c − 2^{−(k−1)}|`. -/
theorem sum_abs_matches_le (μ : ℕ → ℝ) (S : Finset ℕ) {k n : ℕ} (L : Finset (List ℕ))
    (hL : ∀ l ∈ L, (∀ a ∈ l, 1 ≤ a) ∧ l.length = n ∧ l.sum + 1 ≤ k) :
    ∑ l ∈ L, |(∑ N ∈ S, if Matches l N then μ N else 0) - (1 / 2 : ℝ) ^ l.sum| ≤
      ∑ c ∈ (range (2 ^ k)).filter (fun c => c % 2 = 1),
        |(∑ N ∈ S, if N % 2 ^ k = c then μ N else 0) - (1 / 2 : ℝ) ^ (k - 1)| := by
  classical
  set Q : ℕ → ℝ := fun c => ∑ N ∈ S, if N % 2 ^ k = c then μ N else 0 with hQ
  set u : ℝ := (1 / 2 : ℝ) ^ (k - 1) with hu
  have hk1 : ∀ l ∈ L, 1 ≤ k := fun l hl => by have := (hL l hl).2.2; omega
  -- each term as a sum over its residue classes
  have hP : ∀ l ∈ L, (∑ N ∈ S, if Matches l N then μ N else 0) =
      ∑ c ∈ (range (2 ^ k)).filter (fun c => Matches l c), Q c := by
    intro l hl
    obtain ⟨hpos, -, hsk⟩ := hL l hl
    rw [hQ]; simp only
    rw [sum_comm]
    refine sum_congr rfl fun N _ => ?_
    have hmod : Matches l N ↔ Matches l (N % 2 ^ k) := by
      rw [matches_iff_mod l hpos N, matches_iff_mod l hpos (N % 2 ^ k), Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hsk)]
    rw [sum_filter]
    have hswap : ∀ x, (if Matches l x then (if N % 2 ^ k = x then μ N else 0) else 0) =
        if N % 2 ^ k = x then (if Matches l x then μ N else 0) else 0 := by
      intro x; by_cases h1 : Matches l x <;> by_cases h2 : N % 2 ^ k = x <;> simp [h1, h2]
    rw [sum_congr rfl fun x _ => hswap x]
    have h2 := Nat.mod_lt N (show 0 < 2 ^ k by positivity)
    rw [sum_ite_eq]
    simp only [mem_range, h2, if_true]
    by_cases hm : Matches l N
    · rw [if_pos hm, if_pos (hmod.mp hm)]
    · rw [if_neg hm, if_neg (fun h => hm (hmod.mpr h))]
  have hW : ∀ l ∈ L, (1 / 2 : ℝ) ^ l.sum = ∑ _c ∈ (range (2 ^ k)).filter (fun c => Matches l c), u := by
    intro l hl
    obtain ⟨hpos, -, hsk⟩ := hL l hl
    rw [sum_const, card_matches_pow l hpos hsk, nsmul_eq_mul, hu]
    push_cast
    rw [← pow_mul_pow_sub (1 / 2 : ℝ) (show l.sum ≤ k - 1 by omega)]
    have e : k - 1 - l.sum = k - (l.sum + 1) := by omega
    rw [e, mul_comm, mul_assoc, ← mul_pow]; norm_num
  calc ∑ l ∈ L, |(∑ N ∈ S, if Matches l N then μ N else 0) - (1 / 2 : ℝ) ^ l.sum|
      ≤ ∑ l ∈ L, ∑ c ∈ (range (2 ^ k)).filter (fun c => Matches l c), |Q c - u| := by
        refine sum_le_sum fun l hl => ?_
        rw [hP l hl, hW l hl, ← sum_sub_distrib]
        refine abs_sum_le_sum_abs _ _
    _ = ∑ c ∈ range (2 ^ k), ∑ l ∈ L, if Matches l c then |Q c - u| else 0 := by
        rw [sum_comm]; refine sum_congr rfl fun l _ => ?_
        rw [sum_filter]
    _ ≤ ∑ c ∈ range (2 ^ k), if c % 2 = 1 then |Q c - u| else 0 := by
        refine sum_le_sum fun c _ => ?_
        by_cases hex : ∃ l ∈ L, Matches l c
        · obtain ⟨l0, hl0, hm0⟩ := hex
          rw [if_pos (matches_odd (hL l0 hl0).1 hm0), sum_eq_single l0]
          · rw [if_pos hm0]
          · intro l hl hne
            rw [if_neg]
            intro hm
            refine hne (matches_unique ((hL l hl).2.1.trans (hL l0 hl0).2.1.symm) hm hm0)
          · intro h; refine absurd hl0 h
        · push Not at hex
          rw [sum_eq_zero fun l hl => if_neg (hex l hl)]
          split_ifs <;> simp
    _ = _ := (sum_filter _ _).symm

/-! ## Tao's Proposition 1.9 in finite total-variation form (`SESSION 556`) -/

open Riemann.Collatz.Tao.Mix

/-- Tao's valuation vector from a `Geom(2)` tuple: `a_i = b_i + 1`. -/
def vlist {n : ℕ} (b : Fin n → ℕ) : List ℕ := List.ofFn fun i => b i + 1

theorem vlist_pos {n : ℕ} (b : Fin n → ℕ) : ∀ a ∈ vlist b, 1 ≤ a := by
  intro a ha; unfold vlist at ha; rw [List.mem_ofFn] at ha; obtain ⟨i, rfl⟩ := ha; omega

theorem vlist_length {n : ℕ} (b : Fin n → ℕ) : (vlist b).length = n := by simp [vlist]

theorem vlist_sum {n : ℕ} (b : Fin n → ℕ) : (vlist b).sum = ∑ i, (b i + 1) := by
  simp [vlist, List.sum_ofFn]

theorem vlist_inj {n : ℕ} : Function.Injective (vlist (n := n)) := by
  intro b b' h
  funext i
  have h' : (fun i => b i + 1) = fun i => b' i + 1 := List.ofFn_injective h
  have := congrFun h' i
  simpa using this

theorem weight_eq_vlist {n : ℕ} (b : Fin n → ℕ) : weight n b = (1 / 2 : ℝ) ^ (vlist b).sum := by
  rw [vlist_sum, weight, ← prod_pow_eq_pow_sum]

/-- **Geometric upper tail**: `P(Σ(b_i+1) ≥ k) ≤ 3^n·(2/3)^k`. -/
theorem Pr_vsum_ge (n k : ℕ) : Pr n (fun b => k ≤ ∑ i, (b i + 1)) ≤ 3 ^ n * (2 / 3 : ℝ) ^ k := by
  have h := hasSum_weight_mul_prod n (fun _ => 3 / 2) (fun _ => by norm_num) (fun _ => by norm_num)
  have e1 : ∏ _i : Fin n, (3 / 2 : ℝ) / (2 - 3 / 2) = 3 ^ n := by rw [prod_const, card_univ, Fintype.card_fin]; norm_num
  rw [e1] at h
  have hE := h.mul_right ((2 / 3 : ℝ) ^ k)
  have h0 : ∀ b : Fin n → ℕ, (0 : ℝ) ≤ (∏ i, (3 / 2 : ℝ) ^ (b i + 1)) * (2 / 3) ^ k := fun b => by positivity
  have h1 : ∀ b : Fin n → ℕ, k ≤ (∑ i, (b i + 1)) → (1 : ℝ) ≤ (∏ i, (3 / 2 : ℝ) ^ (b i + 1)) * (2 / 3) ^ k := by
    intro b hb
    rw [prod_pow_eq_pow_sum]
    calc (1 : ℝ) = (3 / 2 : ℝ) ^ k * (2 / 3) ^ k := by rw [← mul_pow]; norm_num
      _ ≤ (3 / 2 : ℝ) ^ (∑ i, (b i + 1)) * (2 / 3) ^ k :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hb) (by positivity)
  refine Pr_le_moment n (fun b => k ≤ ∑ i, (b i + 1)) h0 h1 (hE.congr_fun fun b => by ring)

open Classical in
/-- The probability that `N` (weight `μ` on `S`) has valuation vector `b`. -/
noncomputable def PN (μ : ℕ → ℝ) (S : Finset ℕ) {n : ℕ} (b : Fin n → ℕ) : ℝ :=
  ∑ N ∈ S, if Matches (vlist b) N then μ N else 0

open Classical in
theorem sum_PN_le_one (μ : ℕ → ℝ) (S : Finset ℕ) (hμ0 : ∀ N, 0 ≤ μ N) (hμ1 : ∑ N ∈ S, μ N = 1) {n : ℕ}
    (F : Finset (Fin n → ℕ)) : ∑ b ∈ F, PN μ S b ≤ 1 := by
  unfold PN
  rw [sum_comm, ← hμ1]
  refine sum_le_sum fun N _ => ?_
  by_cases hex : ∃ b ∈ F, Matches (vlist b) N
  · obtain ⟨b0, hb0, hm0⟩ := hex
    rw [sum_eq_single b0]
    · rw [if_pos hm0]
    · intro b _ hne; rw [if_neg]; intro hm
      refine hne (vlist_inj (matches_unique ((vlist_length b).trans (vlist_length b0).symm) hm hm0))
    · intro h; refine absurd hb0 h
  · push Not at hex
    rw [sum_eq_zero fun b hb => if_neg (hex b hb)]; refine hμ0 N

open Classical in
/-- The `δ`-bound on small vectors: `Σ_{b∈F, |b|<k} |P_N(b) − 2^{−|b|}| ≤ δ`. -/
theorem sum_abs_PN_small_le (μ : ℕ → ℝ) (S : Finset ℕ) {n k : ℕ} (F : Finset (Fin n → ℕ))
    (hF : ∀ b ∈ F, ∑ i, (b i + 1) < k) :
    ∑ b ∈ F, |PN μ S b - weight n b| ≤
      ∑ c ∈ (range (2 ^ k)).filter (fun c => c % 2 = 1),
        |(∑ N ∈ S, if N % 2 ^ k = c then μ N else 0) - (1 / 2 : ℝ) ^ (k - 1)| := by
  have h := sum_abs_matches_le μ S (k := k) (n := n) (F.image vlist) fun l hl => by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hl
    refine ⟨vlist_pos b, vlist_length b, by rw [vlist_sum]; have := hF b hb; omega⟩
  rw [sum_image fun b _ b' _ h => vlist_inj h] at h
  refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) h
  rw [weight_eq_vlist]; rfl

/-- `Pr` with any decidability instance. -/
theorem Pr_eq_tsum {n : ℕ} (Ev : (Fin n → ℕ) → Prop) [DecidablePred Ev] :
    Pr n Ev = ∑' a : Fin n → ℕ, weight n a * if Ev a then 1 else 0 := by
  unfold Pr
  refine tsum_congr fun a => ?_
  by_cases h : Ev a <;> simp [h]

/-- The finite set of vectors with `Σ(b_i+1) < k`. -/
def smallSet (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => range k).filter fun b => ∑ i, (b i + 1) < k

theorem mem_smallSet {n k : ℕ} (b : Fin n → ℕ) : b ∈ smallSet n k ↔ ∑ i, (b i + 1) < k := by
  unfold smallSet
  rw [mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => mem_range.mpr ?_, h⟩⟩
  have := single_le_sum (f := fun i => b i + 1) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

open Classical in
theorem sum_smallSet_weight (n k : ℕ) :
    ∑ b ∈ smallSet n k, weight n b = 1 - Pr n (fun b => k ≤ ∑ i, (b i + 1)) := by
  have hsplit : ∀ b : Fin n → ℕ, weight n b = weight n b * (if ∑ i, (b i + 1) < k then 1 else 0) +
      weight n b * (if k ≤ ∑ i, (b i + 1) then 1 else 0) := by
    intro b; by_cases h : ∑ i, (b i + 1) < k
    · rw [if_pos h, if_neg (by omega)]; ring
    · rw [if_neg h, if_pos (by omega)]; ring
  have h1 : (1 : ℝ) = ∑' b : Fin n → ℕ, (weight n b * (if ∑ i, (b i + 1) < k then 1 else 0) +
      weight n b * (if k ≤ ∑ i, (b i + 1) then 1 else 0)) :=
    (hasSum_weight n).tsum_eq.symm.trans (tsum_congr hsplit)
  rw [Summable.tsum_add (summable_weight_ite _) (summable_weight_ite _)] at h1
  have h2 : ∑' b : Fin n → ℕ, weight n b * (if ∑ i, (b i + 1) < k then (1 : ℝ) else 0) =
      ∑ b ∈ smallSet n k, weight n b := by
    rw [tsum_eq_sum (s := smallSet n k) fun b hb => by rw [mem_smallSet] at hb; rw [if_neg hb, mul_zero]]
    refine sum_congr rfl fun b hb => by rw [mem_smallSet] at hb; rw [if_pos hb, mul_one]
  rw [Pr_eq_tsum]
  linarith

open Classical in
/-- **Tao's Proposition 1.9, finite form.** If `μ` is a probability weight on a finite set `S` and `δ` is the total-variation error
of `N mod 2^k` against the uniform law on odd residues, then for every finite set `F` of `n`-vectors
`Σ_{b∈F} |P_N(b) − 2^{−|b|}| ≤ 2δ + 2·3^n(2/3)^k`. -/
theorem prop19 (μ : ℕ → ℝ) (S : Finset ℕ) (hμ0 : ∀ N, 0 ≤ μ N) (hμ1 : ∑ N ∈ S, μ N = 1) (n k : ℕ)
    (F : Finset (Fin n → ℕ)) :
    ∑ b ∈ F, |PN μ S b - weight n b| ≤
      2 * (∑ c ∈ (range (2 ^ k)).filter (fun c => c % 2 = 1),
        |(∑ N ∈ S, if N % 2 ^ k = c then μ N else 0) - (1 / 2 : ℝ) ^ (k - 1)|) + 2 * (3 ^ n * (2 / 3 : ℝ) ^ k) := by
  set δ := ∑ c ∈ (range (2 ^ k)).filter (fun c => c % 2 = 1),
    |(∑ N ∈ S, if N % 2 ^ k = c then μ N else 0) - (1 / 2 : ℝ) ^ (k - 1)| with hδ
  set T := Pr n (fun b => k ≤ ∑ i, (b i + 1)) with hT
  have hTle : T ≤ 3 ^ n * (2 / 3 : ℝ) ^ k := Pr_vsum_ge n k
  set F1 := F.filter fun b => ∑ i, (b i + 1) < k with hF1
  set F2 := F.filter fun b => ¬∑ i, (b i + 1) < k with hF2
  have hsplit := sum_filter_add_sum_filter_not F (fun b => ∑ i, (b i + 1) < k) fun b => |PN μ S b - weight n b|
  have hA : ∑ b ∈ F1, |PN μ S b - weight n b| ≤ δ :=
    sum_abs_PN_small_le μ S F1 fun b hb => (mem_filter.mp hb).2
  have hB : ∑ b ∈ smallSet n k, |PN μ S b - weight n b| ≤ δ :=
    sum_abs_PN_small_le μ S _ fun b hb => (mem_smallSet b).mp hb
  have hBk : ∑ b ∈ smallSet n k, weight n b - δ ≤ ∑ b ∈ smallSet n k, PN μ S b := by
    have : ∑ b ∈ smallSet n k, (weight n b - PN μ S b) ≤ δ :=
      le_trans (sum_le_sum fun b _ => by rw [abs_sub_comm]; refine le_abs_self _) hB
    rw [sum_sub_distrib] at this; linarith
  have hdisj : Disjoint F2 (smallSet n k) := by
    rw [disjoint_left]; intro b hb hb'
    refine (mem_filter.mp hb).2 ((mem_smallSet b).mp hb')
  have hPN2 : ∑ b ∈ F2, PN μ S b ≤ 1 - ∑ b ∈ smallSet n k, PN μ S b := by
    have := sum_PN_le_one μ S hμ0 hμ1 (F2 ∪ smallSet n k)
    rw [sum_union hdisj] at this; linarith
  have hW2 : ∑ b ∈ F2, weight n b ≤ T := by
    rw [hT, Pr_eq_tsum]
    calc ∑ b ∈ F2, weight n b = ∑ b ∈ F2, weight n b * (if k ≤ ∑ i, (b i + 1) then (1 : ℝ) else 0) :=
          sum_congr rfl fun b hb => by rw [if_pos (by have := (mem_filter.mp hb).2; omega), mul_one]
      _ ≤ _ := Summable.sum_le_tsum _ (fun b _ => mul_nonneg (weight_nonneg n b) (by split_ifs <;> norm_num))
          (summable_weight_ite _)
  have hPN0 : ∀ b : Fin n → ℕ, 0 ≤ PN μ S b := by
    intro b; unfold PN
    refine sum_nonneg fun N _ => ?_
    split_ifs
    · refine hμ0 N
    · rfl
  have hC : ∑ b ∈ F2, |PN μ S b - weight n b| ≤ ∑ b ∈ F2, PN μ S b + ∑ b ∈ F2, weight n b := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    have := hPN0 b; have := weight_nonneg n b
    rw [abs_le]; constructor <;> linarith
  have hsmall := sum_smallSet_weight n k
  rw [← hT] at hsmall
  linarith

end Riemann.Collatz.Tao.Val
