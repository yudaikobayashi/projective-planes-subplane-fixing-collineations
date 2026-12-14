import Mathlib

/-!
# Theorem 1.4 (the band): no row type

Formalisation of Lemma `l:band` of the paper (`../paper/main.tex`, Section "Proof of Theorem 1.4:
no row types") for all `m` and `λ`, and of the row statement used in the proof of Theorem 1.4.

`Band.band` (Lemma `l:band`). Let `m ≥ 1` and `0 < λ < 2m + 2`, `S = m + 1 + λ`. There is no finite
sequence of non-negative integers with sum `S` and `∑ a (a - 2) = m² - 1` in which any two entries
have product at most `λ`.

`Band.no_row` (the row statement in the proof of Theorem 1.4). Let `m ≥ 2` and
`(m+1)² < n < (m+2)² - 1`, `v = n - m²`, `K = n - m² - m`, `λ = n - (m+1)²`, `p = n - m`. There is no
`a : Fin v → ℕ` with `∑ a = K`, `∑ a (a - 1) = p - 1` and `a i * a j ≤ λ` for `i ≠ j`.

The proof differs from the paper's in the case `a₁ ≤ m` (the paper uses a convexity argument with
real square roots); here it is one integer inequality (`key`), using the largest entry `M` and the
largest remaining entry `c`. The parity step of the paper (`λ` even) is not needed.
-/

open Finset

namespace Band

/-- The arithmetic heart of the case "second largest entry `c ≥ 2`". -/
lemma key (M c m l : ℤ) (h2 : 2 ≤ c) (hcM : c ≤ M) (hMc : M * c ≤ l) (hl : l ≤ 2 * m + 1) :
    M ^ 2 + c * (m + 1 + l - M) < (m + 1) ^ 2 + 2 * l := by
  -- With `w = 2m + 1 - Mc ≥ 0`, four times the difference (for `λ = 2m + 1`) is
  -- `w² + w (2cM - 6c + 10) + M (M - c) (c² - 4) + Mc ((c - 3)² + 1) - 2c + 1 > 0`.
  have hM2 : 2 ≤ M := le_trans h2 hcM
  have hw : 0 ≤ 2 * m + 1 - M * c := by linarith
  have a1 : 0 ≤ (2 * m + 1 - M * c) * (2 * m + 1 - M * c) := mul_self_nonneg _
  have a2 : 0 ≤ (2 * m + 1 - M * c) * (2 * c * M - 6 * c + 10) :=
    mul_nonneg hw (by nlinarith [sq_nonneg (c - 3)])
  have a3 : 0 ≤ M * (M - c) * (c ^ 2 - 4) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  have a4 : c * c ≤ M * c * ((c - 3) ^ 2 + 1) := by
    have b1 : c * c ≤ M * c := by nlinarith
    have b2 : M * c ≤ M * c * ((c - 3) ^ 2 + 1) :=
      le_mul_of_one_le_right (by nlinarith) (by nlinarith [sq_nonneg (c - 3)])
    linarith
  have a5 : 0 ≤ (c - 2) * (2 * m + 1 - l) := mul_nonneg (by linarith) (by linarith)
  have a6 : 1 ≤ (c - 1) * (c - 1) := by nlinarith
  nlinarith


/-- Core: a finite family of naturals with sum `m + 1 + λ`, sum of squares `(m + 1)² + 2λ` and
pairwise products `≤ λ` does not exist when `0 < λ < 2m + 2`. -/
theorem core {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℕ) (m l : ℕ) (hl0 : 0 < l)
    (hl : l < 2 * m + 2)
    (hsum : ∑ i ∈ s, a i = m + 1 + l) (hsq : ∑ i ∈ s, a i ^ 2 = (m + 1) ^ 2 + 2 * l)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * a j ≤ l) : False := by
  have hne : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty] at hsum; omega
    · exact h
  obtain ⟨i0, hi0, hmax⟩ := s.exists_max_image a hne
  have hs1 : a i0 + ∑ i ∈ s.erase i0, a i = m + 1 + l := by
    rw [add_sum_erase s a hi0]; exact hsum
  have hs2 : a i0 ^ 2 + ∑ i ∈ s.erase i0, a i ^ 2 = (m + 1) ^ 2 + 2 * l := by
    rw [add_sum_erase s (fun i => a i ^ 2) hi0]; exact hsq
  by_cases hc : ∀ j ∈ s.erase i0, a j ≤ 1
  · -- all other entries are `0` or `1`: then `M (M - 1) = m (m + 1) + λ`, impossible
    have e : ∑ i ∈ s.erase i0, a i ^ 2 = ∑ i ∈ s.erase i0, a i := sum_congr rfl fun j hj => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hc j hj) with h | h <;> rw [h] <;> norm_num
    rw [e] at hs2
    have hM : a i0 ^ 2 + (m + 1) = (m + 1) ^ 2 + l + a i0 := by omega
    rcases le_or_gt (a i0) m with h | h
    · nlinarith
    rcases (show a i0 = m + 1 ∨ m + 2 ≤ a i0 by omega) with h | h
    · rw [h] at hM; omega
    · nlinarith
  · -- the largest other entry `c` is at least `2`
    simp only [not_forall, not_le, exists_prop] at hc
    obtain ⟨j, hj, hj2⟩ := hc
    obtain ⟨j0, hj0, hcmax⟩ := (s.erase i0).exists_max_image a ⟨j, hj⟩
    have hc2 : 2 ≤ a j0 := le_trans hj2 (hcmax j hj)
    have hcM : a j0 ≤ a i0 := hmax j0 (mem_of_mem_erase hj0)
    have hMc : a i0 * a j0 ≤ l := hp i0 hi0 j0 (mem_of_mem_erase hj0) (ne_of_mem_erase hj0).symm
    have hq : ∑ i ∈ s.erase i0, a i ^ 2 ≤ a j0 * ∑ i ∈ s.erase i0, a i := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => by rw [sq]; exact Nat.mul_le_mul_right _ (hcmax i hi)
    have k := key (a i0) (a j0) m l (by exact_mod_cast hc2) (by exact_mod_cast hcM)
      (by exact_mod_cast hMc) (by omega)
    have e : ((∑ i ∈ s.erase i0, a i : ℕ) : ℤ) = m + 1 + l - a i0 := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hs1; push_cast at this ⊢; linarith
    have hq' : ((∑ i ∈ s.erase i0, a i ^ 2 : ℕ) : ℤ) ≤ a j0 * (m + 1 + l - a i0) := by
      rw [← e]; exact_mod_cast hq
    have hs2' := congrArg (fun x : ℕ => (x : ℤ)) hs2
    push_cast at hs2' hq'
    linarith

/-- **Lemma `l:band`** of the paper. Let `m ≥ 1` and `0 < λ < 2m + 2`, `S = m + 1 + λ`. There is no
finite sequence of non-negative integers with sum `S` and `∑ a (a - 2) = m² - 1` in which any two
entries have product at most `λ`. (The hypothesis `m ≥ 1` is not needed.) -/
theorem band (k : ℕ) (a : Fin k → ℕ) (m l : ℕ) (hl0 : 0 < l) (hl : l < 2 * m + 2)
    (hsum : ∑ i, a i = m + 1 + l)
    (hsq : ∑ i, ((a i : ℤ) * ((a i : ℤ) - 2)) = (m : ℤ) ^ 2 - 1)
    (hp : ∀ i j, i ≠ j → a i * a j ≤ l) : False := by
  refine core univ a m l hl0 hl hsum ?_ fun i _ j _ h => hp i j h
  have hz : ((∑ i, a i : ℕ) : ℤ) = m + 1 + l := by exact_mod_cast hsum
  have : ∑ i, ((a i : ℤ) ^ 2) = ∑ i, ((a i : ℤ) * ((a i : ℤ) - 2)) + 2 * ∑ i, (a i : ℤ) := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  push_cast at hz
  have h' : ((∑ i, a i ^ 2 : ℕ) : ℤ) = (((m + 1) ^ 2 + 2 * l : ℕ) : ℤ) := by
    push_cast; rw [this, hsq, hz]; ring
  exact_mod_cast h'

/-- **The row statement in the proof of Theorem 1.4.** Let `m ≥ 2` and `(m+1)² < n < (m+2)² - 1`;
put `v = n - m²`, `K = n - m² - m`, `p = n - m` and `λ = n - (m+1)²`. There is no `a ∈ ℕ^v` with
`∑ a = K`, `∑ a (a - 1) = p - 1` and `a i * a j ≤ λ` for `i ≠ j`. (Primality or oddness of `p` and
`m ≥ 2` are not needed for this step.) -/
theorem no_row (m n : ℕ) (hm : 2 ≤ m) (h1 : (m + 1) ^ 2 < n) (h2 : n < (m + 2) ^ 2 - 1)
    (a : Fin (n - m ^ 2) → ℕ)
    (hsum : ∑ i, a i = n - m ^ 2 - m)
    (hsq : ∑ i, a i * (a i - 1) = (n - m) - 1)
    (hp : ∀ i j, i ≠ j → a i * a j ≤ n - (m + 1) ^ 2) : False := by
  have e1 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
  have e2 : (m + 2) ^ 2 = m ^ 2 + 4 * m + 4 := by ring
  have hsq' : ∑ i, a i ^ 2 = ∑ i, a i * (a i - 1) + ∑ i, a i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases a i with _ | x
    · rfl
    · simp only [Nat.add_sub_cancel]; ring
  refine core univ a m (n - (m + 1) ^ 2) (by omega) (by omega) (by omega) ?_
    fun i _ j _ h => hp i j h
  rw [hsq', hsq, hsum]; omega

end Band

#print axioms Band.band
#print axioms Band.no_row
