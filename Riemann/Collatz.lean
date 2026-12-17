/-
# Collatz: the conjecture, Terras's lemma, and a certified density of starting values that drop (`SESSION 456`)

Not part of the headline program; a side chapter beside `CONSEQUENCES.md`.

**In this file**, each with the standard three axioms (`audit/PrintAxioms.lean`):
* `collatz`, `CollatzConjecture`: the map and the conjecture. `T` is Terras's shortcut map,
  `n/2` or `(3n+1)/2`.
* `exists_collatz_iterate_eq`: every `T`-iterate is a `collatz`-iterate.
* `collatzConjecture_of_drops`: if every `n ≥ 2` has some `T`-iterate below `n`, the conjecture holds.
* `iterate_T_two_pow_mul_add` (**Terras 1976**): `T^i (2^i m + r) = 3^j m + T^i r`, where `j = oddCount i r`
  counts the odd terms among `r, T r, …, T^{i-1} r`. The first `i` steps depend only on `n mod 2^i`.
* `drops_of_good`: if a residue `r` mod `2^k` passes the finite test `good k r`, every
  `n = 2^k m + r` with `m ≥ 1` drops below itself within `k` steps.
* `card_good_ten`, `card_good_sixteen`: `960` of the `1024` residues mod `2^10`, and `63422` of the `65536`
  residues mod `2^16`, pass. Evaluated by the kernel.
* `density_drops`: among `n ∈ [2^k, 2^k (N+1))`, at least c(k) · N drop below themselves within `k` steps,
  where c(k) counts the residues that pass. With `k = 16` this is a lower density `≥ 63422/65536 > 0.967`.

Terras (1976) and Everett (1977) proved that this density tends to `1`; Tao (2019) proved far more
(`CONSEQUENCES.md`). Neither is formalised here. What is here is their common starting point, and a
kernel-certified instance of it.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

namespace Riemann.Collatz

/-- The Collatz map. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- **The Collatz conjecture.** -/
def CollatzConjecture : Prop := ∀ n : ℕ, 0 < n → ∃ k, collatz^[k] n = 1

/-- Terras's shortcut map: `n/2` for even `n`, `(3n+1)/2` for odd `n`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The number of odd terms among `n, T n, …, T^{i-1} n`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, n => n % 2 + oddCount i (T n)

theorem T_eq_collatz_iterate (n : ℕ) : ∃ a, T n = collatz^[a] n := by
  by_cases h : n % 2 = 0
  · refine ⟨1, ?_⟩
    simp [T, collatz, h]
  · refine ⟨2, ?_⟩
    have h3 : (3 * n + 1) % 2 = 0 := by omega
    simp [T, collatz, h, h3]

/-- Every `T`-iterate is a `collatz`-iterate. -/
theorem exists_collatz_iterate_eq (i n : ℕ) : ∃ k, collatz^[k] n = T^[i] n := by
  induction i generalizing n with
  | zero => refine ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨a, ha⟩ := T_eq_collatz_iterate n
    obtain ⟨k, hk⟩ := ih (T n)
    refine ⟨k + a, ?_⟩
    rw [Function.iterate_add_apply, ← ha, hk, Function.iterate_succ_apply]

theorem T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T; split <;> omega

theorem iterate_T_pos {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < T^[i] n := by
  induction i generalizing n with
  | zero => simpa using hn
  | succ i ih => rw [Function.iterate_succ_apply]; refine ih (T_pos hn)

/-- **The stopping-time reduction**: if every `n ≥ 2` has a `T`-iterate below `n`, the Collatz
conjecture holds. -/
theorem collatzConjecture_of_drops (h : ∀ n : ℕ, 2 ≤ n → ∃ i, T^[i] n < n) : CollatzConjecture := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · refine ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := h n h2
    obtain ⟨k', hk'⟩ := ih _ hi (iterate_T_pos hn i)
    obtain ⟨a, ha⟩ := exists_collatz_iterate_eq i n
    refine ⟨k' + a, ?_⟩
    rw [Function.iterate_add_apply, ha, hk']

/-- One step of `T` on `2q + r`. -/
theorem T_two_mul_add (q r : ℕ) : T (2 * q + r) = 3 ^ (r % 2) * q + T r := by
  unfold T
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · have h' : (2 * q + r) % 2 = 0 := by omega
    rw [if_pos h', if_pos h, h, pow_zero, one_mul]; omega
  · have h' : (2 * q + r) % 2 = 1 := by omega
    rw [if_neg (by omega), if_neg (by omega), h, pow_one]; omega

/-- **Terras's lemma**: `T^i (2^i m + r) = 3^j m + T^i r` with `j = oddCount i r`. -/
theorem iterate_T_two_pow_mul_add (i m r : ℕ) :
    T^[i] (2 ^ i * m + r) = 3 ^ oddCount i r * m + T^[i] r := by
  induction i generalizing m r with
  | zero => simp [oddCount]
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show 2 ^ (i + 1) * m + r = 2 * (2 ^ i * m) + r by ring, T_two_mul_add,
      show 3 ^ (r % 2) * (2 ^ i * m) = 2 ^ i * (3 ^ (r % 2) * m) by ring, ih, oddCount, pow_add]
    ring

/-- The finite test: some `i ≤ k` has `3^{oddCount i r} < 2^i` and `T^i r ≤ r`. -/
def good (k r : ℕ) : Bool :=
  (List.range k).any fun i => decide (3 ^ oddCount (i + 1) r < 2 ^ (i + 1) ∧ T^[i + 1] r ≤ r)

/-- **A passing residue drops**: if `good k r`, every `n = 2^k m + r` with `m ≥ 1` has some
`T^i n < n` with `1 ≤ i ≤ k`. -/
theorem drops_of_good {k r m : ℕ} (hg : good k r = true) (hm : 0 < m) :
    ∃ i, 0 < i ∧ i ≤ k ∧ T^[i] (2 ^ k * m + r) < 2 ^ k * m + r := by
  simp only [good, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hg
  obtain ⟨i, hik, h3, hT⟩ := hg
  refine ⟨i + 1, by omega, by omega, ?_⟩
  have hk : 2 ^ k * m = 2 ^ (i + 1) * (2 ^ (k - (i + 1)) * m) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
  have hm' : 0 < 2 ^ (k - (i + 1)) * m := Nat.mul_pos (pow_pos (by norm_num) _) hm
  rw [hk, iterate_T_two_pow_mul_add]
  have := Nat.mul_lt_mul_of_pos_right h3 hm'
  omega

/-- `960` of the `1024` residues mod `2^10` pass (kernel evaluation). -/
theorem card_good_ten : ((Finset.range (2 ^ 10)).filter fun r => good 10 r = true).card = 960 := by
  decide +kernel

open Classical in
/-- **The density bound**: among `n ∈ [2^k, 2^k (N+1))`, at least c(k) · N have some `T^i n < n`
with `1 ≤ i ≤ k`, where c(k) counts the residues mod `2^k` that pass `good k`. -/
theorem density_drops (k N : ℕ) :
    ((Finset.range (2 ^ k)).filter fun r => good k r = true).card * N ≤
      ((Finset.Ico (2 ^ k) (2 ^ k * (N + 1))).filter
        fun n => ∃ i, 0 < i ∧ i ≤ k ∧ T^[i] n < n).card := by
  set G := (Finset.range (2 ^ k)).filter fun r => good k r = true
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) _
  let f : ℕ × ℕ → ℕ := fun p => 2 ^ k * p.1 + p.2
  have hinj : Set.InjOn f ↑(Finset.Icc 1 N ×ˢ G) := by
    rintro ⟨m, r⟩ hmr ⟨m', r'⟩ hmr' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, G, Finset.mem_filter,
      Finset.mem_range] at hmr hmr'
    simp only [f] at he
    have h1 : (2 ^ k * m + r) % 2 ^ k = r := by
      rw [Nat.mul_add_mod]; refine Nat.mod_eq_of_lt hmr.2.1
    have h2 : (2 ^ k * m' + r') % 2 ^ k = r' := by
      rw [Nat.mul_add_mod]; refine Nat.mod_eq_of_lt hmr'.2.1
    have hr : r = r' := by rw [← h1, ← h2, he]
    subst hr
    have : 2 ^ k * m = 2 ^ k * m' := by omega
    rw [Prod.mk.injEq]
    refine ⟨Nat.eq_of_mul_eq_mul_left hpos this, rfl⟩
  have hsub : (Finset.Icc 1 N ×ˢ G).image f ⊆ (Finset.Ico (2 ^ k) (2 ^ k * (N + 1))).filter
      fun n => ∃ i, 0 < i ∧ i ≤ k ∧ T^[i] n < n := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, G, Finset.mem_filter,
      Finset.mem_range, f] at hn
    obtain ⟨⟨m, r⟩, ⟨⟨hm1, hmN⟩, hr, hg⟩, rfl⟩ := hn
    dsimp only
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, ?_⟩, drops_of_good hg (by omega)⟩
    · show 2 ^ k ≤ 2 ^ k * m + r
      have hm : 1 ≤ m := hm1
      calc 2 ^ k = 2 ^ k * 1 := (mul_one _).symm
        _ ≤ 2 ^ k * m := Nat.mul_le_mul_left _ hm
        _ ≤ _ := Nat.le_add_right _ _
    · show 2 ^ k * m + r < 2 ^ k * (N + 1)
      have hN : m + 1 ≤ N + 1 := Nat.succ_le_succ hmN
      have hr' : r < 2 ^ k := hr
      calc 2 ^ k * m + r < 2 ^ k * m + 2 ^ k := Nat.add_lt_add_left hr' _
        _ = 2 ^ k * (m + 1) := by ring
        _ ≤ 2 ^ k * (N + 1) := Nat.mul_le_mul_left _ hN
  calc G.card * N = (Finset.Icc 1 N ×ˢ G).card := by
        rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]
    _ = ((Finset.Icc 1 N ×ˢ G).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

set_option maxRecDepth 100000 in
/-- `63422` of the `65536` residues mod `2^16` pass (kernel evaluation, about 70 s). -/
theorem card_good_sixteen :
    ((Finset.range (2 ^ 16)).filter fun r => good 16 r = true).card = 63422 := by
  decide +kernel

open Classical in
/-- **A certified density**: among `n ∈ [2^16, 2^16 (N+1))`, at least `63422 · N` drop below themselves
within 16 steps of `T`. As a lower density: `≥ 63422/65536 > 0.967`. -/
theorem density_drops_sixteen (N : ℕ) :
    63422 * N ≤ ((Finset.Ico (2 ^ 16) (2 ^ 16 * (N + 1))).filter
        fun n => ∃ i, 0 < i ∧ i ≤ 16 ∧ T^[i] n < n).card := by
  have h := density_drops 16 N
  rwa [card_good_sixteen] at h

end Riemann.Collatz
