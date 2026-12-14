import Plane26.Cert17

/-!
# The inequalities of Proposition `p:famall`(a) in the form used in `Plane26/Family7Odd.lean`

For natural `j ≥ 7`, `m ≥ 3j` and (for `y ≥ 1`) `y (m + 1) = j (2j + 1)`, with
`κ = 2j - 1`, `θ = κ/(m + 2)`, `x = 4m + 3 + 2j - y`, `M = m + 1 + j`:

* `passA`: no `Y` index (`s = 4/3`);
* `passB`: `σ = -1` (`s = 3/2`);
* `passC`: `σ = +1` (`s = 2`) for odd `j`; for `j ≥ 17` from `certC`, for `j = 7, …, 15` by
  checking the finitely many `(m, y)` with `y (m + 1) = j (2j + 1)`, `m ≥ 3j`.
-/

namespace Plane26
namespace Cert17

/-- Test passed with no `Y` index. -/
def PassA (θ κ x s : ℝ) : Prop :=
  0 < s ∧ θ * (2 + 2 * κ + s ^ 2) ≤ s ^ 2 * κ ∧ Vt θ κ s ((1 + s) / x) (-κ) (-κ) x (-κ * x) < 0

/-- Test passed for `σ = -1`. -/
def PassB (θ k y x M κ s : ℝ) : Prop :=
  0 < s ∧ θ * (2 + 2 * k + s ^ 2) ≤ s ^ 2 * k ∧
    Vt θ k s ((1 + s) / x) (-κ - y) (-κ + y) x (2 * M * (-κ + y) + (x - 2 * M) * (-κ - y)) < 0

/-- Test passed for `σ = +1`, with the penalty. -/
def PassC (θ k y x M κ j mm s : ℝ) : Prop :=
  0 < s ∧ θ * (2 + 2 * k + s ^ 2) ≤ s ^ 2 * k ∧ 1 ≤ k ∧ 1 ≤ (1 + s) / x * (2 * M) ∧
    0 ≤ (M - j) * ((1 + s) / x * (2 * M) - 1) - (1 + (1 + s) / x * (2 * M)) ∧
    Vt θ k s ((1 + s) / x) (-κ + y) (-κ - y) x (2 * M * (-κ + y) + (x - 2 * M) * (-κ - y)) <
      2 * y * ((M - j) * ((1 + s) / x * (2 * M) - 1) - (1 + (1 + s) / x * (2 * M))) ^ 2 /
        (mm * M * (y + 1))

theorem passA (j m : ℕ) (hj : 7 ≤ j) (hm : 3 * j ≤ m) :
    PassA ((2 * j - 1 : ℝ) / (m + 2)) (2 * j - 1) (4 * m + 3 + 2 * j) (4 / 3) := by
  obtain ⟨J, rfl⟩ : ∃ J, j = J + 7 := ⟨j - 7, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, m = 3 * (J + 7) + t := ⟨m - 3 * (J + 7), by omega⟩
  obtain ⟨h1, h2⟩ := certA J t ((2 * ((J + 7 : ℕ) : ℝ) - 1) / ((3 * (J + 7) + t : ℕ) + 2))
    (2 * ((J + 7 : ℕ) : ℝ) - 1) (4 * ((3 * (J + 7) + t : ℕ) : ℝ) + 3 + 2 * ((J + 7 : ℕ) : ℝ))
    (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  exact ⟨by norm_num, h1, h2⟩

lemma y_eq (J t y : ℕ) (j0 : ℕ) (hy : y * (3 * (J + j0) + t + 1) = (J + j0) * (2 * (J + j0) + 1)) :
    (y : ℝ) = ((J : ℝ) + j0) * (2 * ((J : ℝ) + j0) + 1) / (3 * ((J : ℝ) + j0) + t + 1) := by
  rw [eq_div_iff (by positivity)]
  exact_mod_cast hy

theorem passB (j m y : ℕ) (hj : 7 ≤ j) (hm : 3 * j ≤ m) (hy : y * (m + 1) = j * (2 * j + 1)) :
    PassB ((2 * j - 1 : ℝ) / (m + 2)) (2 * j - 1 + y) y (4 * m + 3 + 2 * j - y) (m + 1 + j)
      (2 * j - 1) (3 / 2) := by
  obtain ⟨J, rfl⟩ : ∃ J, j = J + 7 := ⟨j - 7, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, m = 3 * (J + 7) + t := ⟨m - 3 * (J + 7), by omega⟩
  have hyR := y_eq J t y 7 hy
  refine ⟨by norm_num, certB J t _ _ _ _ _ _ ((J : ℝ) + 7) (3 * ((J : ℝ) + 7) + t + 2)
    (by push_cast; ring) (by push_cast; rw [hyR]; field_simp; ring) (by rw [hyR]; field_simp; ring)
    (by push_cast; rw [hyR]; field_simp; ring) (by push_cast; ring) (by push_cast; ring)
    (by ring) (by ring)⟩

/-- The finitely many cases `7 ≤ j ≤ 15`. -/
lemma passC_small (j m y : ℕ) (hj : 7 ≤ j) (hj15 : j ≤ 15) (hjo : Odd j) (hm : 3 * j ≤ m)
    (hy : y * (m + 1) = j * (2 * j + 1)) :
    PassC ((2 * j - 1 : ℝ) / (m + 2)) (2 * j - 1 - y) y (4 * m + 3 + 2 * j - y) (m + 1 + j)
      (2 * j - 1) j (m + 2) 2 := by
  have hy10 : y ≤ 10 := by
    by_contra h
    push_neg at h
    have : 11 * (m + 1) ≤ y * (m + 1) := Nat.mul_le_mul_right _ h
    interval_cases j <;> omega
  have hy0 : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h | h
    · subst h; simp at hy; omega
    · exact h
  have hm2 : m = j * (2 * j + 1) / y - 1 := by
    rw [← hy, Nat.mul_div_cancel_left _ hy0]; omega
  subst hm2
  obtain ⟨a, rfl⟩ := hjo
  have ha : 3 ≤ a ∧ a ≤ 7 := by omega
  obtain ⟨ha3, ha7⟩ := ha
  interval_cases a <;> interval_cases y <;>
  first
    | (norm_num at hy; done)
    | (norm_num at hm; done)
    | (norm_num [PassC, Vt])

theorem passC (j m y : ℕ) (hj : 7 ≤ j) (hjo : Odd j) (hm : 3 * j ≤ m)
    (hy : y * (m + 1) = j * (2 * j + 1)) :
    PassC ((2 * j - 1 : ℝ) / (m + 2)) (2 * j - 1 - y) y (4 * m + 3 + 2 * j - y) (m + 1 + j)
      (2 * j - 1) j (m + 2) 2 := by
  by_cases h17 : j ≤ 15
  · exact passC_small j m y hj h17 hjo hm hy
  obtain ⟨J, rfl⟩ : ∃ J, j = J + 17 := ⟨j - 17, by obtain ⟨a, ha⟩ := hjo; omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, m = 3 * (J + 17) + t := ⟨m - 3 * (J + 17), by omega⟩
  have hyR := y_eq J t y 17 hy
  obtain ⟨h1, h2, h3, h4, h5⟩ := certC J t ((2 * ((J + 17 : ℕ) : ℝ) - 1) / ((3 * (J + 17) + t : ℕ) + 2))
    (2 * ((J + 17 : ℕ) : ℝ) - 1 - y) y (4 * ((3 * (J + 17) + t : ℕ) : ℝ) + 3 + 2 * ((J + 17 : ℕ) : ℝ) - y)
    (((3 * (J + 17) + t : ℕ) : ℝ) + 1 + ((J + 17 : ℕ) : ℝ)) (2 * ((J + 17 : ℕ) : ℝ) - 1)
    ((J + 17 : ℕ) : ℝ) (((3 * (J + 17) + t : ℕ) : ℝ) + 2)
    (by push_cast; ring) (by push_cast; rw [hyR]; field_simp; ring) (by rw [hyR]; field_simp; ring)
    (by push_cast; rw [hyR]; field_simp; ring) (by push_cast; ring) (by push_cast; ring)
    (by push_cast; ring) (by push_cast; ring)
  exact ⟨by norm_num, h1, h2, h3, h4, h5⟩

end Cert17
end Plane26
