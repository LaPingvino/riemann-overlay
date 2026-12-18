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

end Riemann.Collatz.Tao.Val
