import Plane26.HandProof
import Plane26.BandPlane

/-!
# Theorem 1.1 for all `m ≥ 3`

Let `m ≥ 3`, `n = (m + 2)² + 1` and `p = n - m = m² + 3m + 5` prime. A projective plane of order `n`
has no collineation of order `p` fixing a subplane of order `m` pointwise
(`Family.no_collineation`).

By `BandPlane.orbit_matrix` it suffices to show that there is no `v × v` matrix `A` (`v = 4m + 5`)
with row and column sums `K = 3m + 5` and `A Aᵀ = Aᵀ A = n I + λ J`, `λ = 2m + 4`, `n + λ = (m+3)²`
(`Family.Sol`). This is `Family.no_matrix`, following Section 3 of the paper:

1. **Row types** (`types`). For `m ≥ 2` a row is of type `X = (m+2, 2, 1^{2m+1})`,
   `Y = (m+1, 2^{m+2})`, or has all entries `≤ m` (type `Z`).
2. **No type `Z`.** As `p` is prime, `3 ∣ m` (`three_dvd`). For `m = 3` the hand proof
   `Hand.no_sol` applies. For `m = 9` or `m ≥ 11` a row of type `Z` is impossible (`noZ_row`; the
   paper's convexity argument, as one inequality in the two largest entries, `arith_nat`). For
   `m = 6` the type `Z` is `(4⁴, 3, 2²)` (`typeZ6`) and is excluded by Lemma `l:Z6` (`noZ6`).
3. **At most one `Y` row** (`Y_unique`, Lemma `l:Y`, without parity).
4. **The count** (`twoCol`, `no_matrix_XY`): the `2` of every `X` row lies in a `Y` column (the
   complement property); there is at most one `Y` column, with `m + 2` entries `2`, but at least
   `4m + 4` `X` rows.
-/

open Finset
open scoped Classical

namespace Plane26

namespace Family

/-! ## Arithmetic -/

/-- The inequality excluding rows with all entries `≤ m` (`m ≥ 11`), in the largest entry `M`
and the second largest entry `c`. -/
lemma arith_big (m M c : ℝ) (hm : 11 ≤ m) (hc0 : 0 ≤ c) (hcM : c ≤ M) (hMm : M ≤ m)
    (hcl : c * M ≤ 2 * m + 4) : M ^ 2 + c * (3 * m + 5 - M) < (m + 3) ^ 2 := by
  have hK : 0 ≤ 3 * m + 5 - M := by linarith
  have hM0 : 0 ≤ M := le_trans hc0 hcM
  have ht : 0 ≤ m - 11 := by linarith
  have hpoly : (2 * m + 4) * (3 * m + 5) ^ 2 < ((m + 3) ^ 2) ^ 2 := by
    nlinarith [pow_nonneg ht 3, pow_nonneg ht 4, sq_nonneg (m - 11)]
  by_cases hMl : M ^ 2 ≤ 2 * m + 4
  · have h1 : c * (3 * m + 5 - M) ≤ M * (3 * m + 5 - M) := mul_le_mul_of_nonneg_right hcM hK
    have h2 : M * (3 * m + 5) < (m + 3) ^ 2 := by
      by_contra h
      push_neg at h
      have h3 : ((m + 3) ^ 2) ^ 2 ≤ (M * (3 * m + 5)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h 2
      have h4 : (M * (3 * m + 5)) ^ 2 ≤ (2 * m + 4) * (3 * m + 5) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hMl (sq_nonneg _)
      linarith
    nlinarith
  · push_neg at hMl
    set s := Real.sqrt (2 * m + 4) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = 2 * m + 4 := Real.sq_sqrt (by linarith)
    have hMpos : 0 < M := by
      rcases hM0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hMl; nlinarith
    have hsM : s < M := by
      by_contra h
      push_neg at h
      have := mul_self_le_mul_self hM0 h
      nlinarith
    have hsK : s * (3 * m + 5) < (m + 3) ^ 2 := by
      by_contra h
      push_neg at h
      have h3 : ((m + 3) ^ 2) ^ 2 ≤ (s * (3 * m + 5)) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      have h4 : (s * (3 * m + 5)) ^ 2 = (2 * m + 4) * (3 * m + 5) ^ 2 := by rw [mul_pow, hss]
      linarith
    have hs3 : s ^ 3 = s * (2 * m + 4) := by rw [← hss]; ring
    have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hhs : 0 < s * ((m + 3) ^ 2 + (2 * m + 4)) - s ^ 3 - (2 * m + 4) * (3 * m + 5) := by
      rw [hs3]
      have h1 := mul_lt_mul_of_pos_left hsK hspos
      have e : s * (s * (3 * m + 5)) = (2 * m + 4) * (3 * m + 5) := by
        rw [← mul_assoc, ← sq, hss]
      nlinarith
    have hhm : 0 < m * ((m + 3) ^ 2 + (2 * m + 4)) - m ^ 3 - (2 * m + 4) * (3 * m + 5) := by
      nlinarith
    have hident : (m - s) * (M * ((m + 3) ^ 2 + (2 * m + 4)) - M ^ 3 - (2 * m + 4) * (3 * m + 5)) =
        (m - M) * (s * ((m + 3) ^ 2 + (2 * m + 4)) - s ^ 3 - (2 * m + 4) * (3 * m + 5)) +
        (M - s) * (m * ((m + 3) ^ 2 + (2 * m + 4)) - m ^ 3 - (2 * m + 4) * (3 * m + 5)) +
        (m - s) * (M - s) * (m - M) * (M + s + m) := by ring
    have hhM : 0 < M * ((m + 3) ^ 2 + (2 * m + 4)) - M ^ 3 - (2 * m + 4) * (3 * m + 5) := by
      have h1 : 0 ≤ (m - M) * (s * ((m + 3) ^ 2 + (2 * m + 4)) - s ^ 3 -
          (2 * m + 4) * (3 * m + 5)) := mul_nonneg (by linarith) hhs.le
      have h2 : 0 < (M - s) * (m * ((m + 3) ^ 2 + (2 * m + 4)) - m ^ 3 -
          (2 * m + 4) * (3 * m + 5)) := mul_pos (by linarith) hhm
      have h3 : 0 ≤ (m - s) * (M - s) * (m - M) * (M + s + m) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
          (by linarith)
      have hpos : 0 < m - s := by linarith
      by_contra hneg
      push_neg at hneg
      have := mul_nonpos_of_nonneg_of_nonpos hpos.le hneg
      linarith
    have hcM' : M * (c * (3 * m + 5 - M)) ≤ (2 * m + 4) * (3 * m + 5 - M) := by
      rw [← mul_assoc, mul_comm M c]; exact mul_le_mul_of_nonneg_right hcl hK
    have : M * (M ^ 2 + c * (3 * m + 5 - M)) < M * (m + 3) ^ 2 := by nlinarith
    exact lt_of_mul_lt_mul_left this hMpos.le

/-- The same inequality in `ℕ`, for `m = 9` (by cases) and `m ≥ 11`. -/
lemma arith_nat (m M c : ℕ) (hm : m = 9 ∨ 11 ≤ m) (hcM : c ≤ M) (hMm : M ≤ m)
    (hcl : c * M ≤ 2 * m + 4) : M ^ 2 + c * (3 * m + 5) < (m + 3) ^ 2 + c * M := by
  rcases hm with rfl | hm
  · interval_cases M <;> interval_cases c <;> omega
  · have h := arith_big (m : ℝ) M c (by exact_mod_cast hm) (by positivity) (by exact_mod_cast hcM)
      (by exact_mod_cast hMm) (by exact_mod_cast hcl)
    have h' : (M : ℝ) ^ 2 + c * (3 * m + 5) < (m + 3) ^ 2 + c * M := by nlinarith
    exact_mod_cast h'

/-- If `p = m² + 3m + 5` is prime, then `3 ∣ m`. -/
lemma three_dvd (m : ℕ) (hp : (m ^ 2 + 3 * m + 5).Prime) : m % 3 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2 := ⟨m / 3, by omega⟩
  rcases hk with rfl | rfl | rfl
  · omega
  · have h3 : 3 ∣ (3 * k + 1) ^ 2 + 3 * (3 * k + 1) + 5 := ⟨3 * k ^ 2 + 5 * k + 3, by ring⟩
    rcases hp.eq_one_or_self_of_dvd 3 h3 with h | h <;> nlinarith
  · have h3 : 3 ∣ (3 * k + 2) ^ 2 + 3 * (3 * k + 2) + 5 := ⟨3 * k ^ 2 + 7 * k + 5, by ring⟩
    rcases hp.eq_one_or_self_of_dvd 3 h3 with h | h <;> nlinarith

/-! ## Generalities -/

variable {ι : Type*} [Fintype ι]

/-- Number of entries equal to `k`. -/
def cnt (v : ι → ℕ) (k : ℕ) : ℕ := #{c | v c = k}

lemma cnt_eq (v : ι → ℕ) (k : ℕ) : cnt v k = ∑ c, if v c = k then 1 else 0 := by
  rw [cnt, card_filter]

lemma exists_of_cnt {v : ι → ℕ} {k : ℕ} (h : 0 < cnt v k) : ∃ c, v c = k := by
  obtain ⟨c, hc⟩ := card_pos.mp h
  exact ⟨c, (mem_filter.mp hc).2⟩

lemma cnt_zero {v : ι → ℕ} {k : ℕ} (h : cnt v k = 0) (c : ι) : v c ≠ k := fun hc => by
  have hm : c ∈ univ.filter (fun c => v c = k) := mem_filter.mpr ⟨mem_univ _, hc⟩
  rw [cnt, card_eq_zero] at h
  rw [h] at hm
  simp at hm

lemma uniq {v : ι → ℕ} {k : ℕ} (h : cnt v k ≤ 1) {c c' : ι} (hc : v c = k)
    (hc' : v c' = k) : c = c' :=
  card_le_one.mp h c (mem_filter.mpr ⟨mem_univ _, hc⟩) c' (mem_filter.mpr ⟨mem_univ _, hc'⟩)

lemma split1 (f : ι → ℕ) (c : ι) : ∑ d, f d = f c + ∑ d ∈ univ.erase c, f d :=
  (add_sum_erase univ f (mem_univ c)).symm

omit [Fintype ι] in
lemma split2 (f : ι → ℕ) (s : Finset ι) {c : ι} (h : c ∈ s) :
    ∑ d ∈ s, f d = f c + ∑ d ∈ s.erase c, f d :=
  (add_sum_erase s f h).symm

lemma cnt_split (v : ι → ℕ) (c0 : ι) (k : ℕ) :
    cnt v k = (if v c0 = k then 1 else 0) + ∑ d ∈ univ.erase c0, if v d = k then 1 else 0 := by
  rw [cnt_eq, split1 _ c0]

lemma sum_fiber (v : ι → ℕ) (N : ℕ) (hv : ∀ c, v c < N) (g : ℕ → ℕ) :
    ∑ c, g (v c) = ∑ k ∈ range N, cnt v k * g k := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range N) (g := v) (f := fun c => g (v c))
    (fun c _ => mem_range.mpr (hv c))]
  refine sum_congr rfl fun k _ => ?_
  have : ∀ c ∈ univ.filter (fun c => v c = k), g (v c) = g k := fun c hc => by
    rw [(mem_filter.mp hc).2]
  rw [sum_congr rfl this, sum_const, smul_eq_mul, cnt]

/-- A sum of terms that are `0` or at least `4` is not `2`. -/
lemma no_two (s : Finset ι) (f : ι → ℕ) (hf : ∀ d ∈ s, f d = 0 ∨ 4 ≤ f d)
    (h : ∑ d ∈ s, f d = 2) : False := by
  by_cases hz : ∀ d ∈ s, f d = 0
  · rw [sum_eq_zero hz] at h; omega
  · push_neg at hz
    obtain ⟨d, hd, hd0⟩ := hz
    have := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hd
    rcases hf d hd with h0 | h4
    · exact hd0 h0
    · omega

lemma prod04 {x y : ℕ} (hx : x ≠ 1) (hy : y ≠ 1) : x * y = 0 ∨ 4 ≤ x * y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp
  right
  have : 2 ≤ x := by omega
  have : 2 ≤ y := by omega
  nlinarith

/-! ## The matrix -/

/-- The orbit matrix of Lemma `l:orbit` on the curve `n = (m + 2)² + 1`: `v = 4m + 5`,
`K = 3m + 5`, `λ = 2m + 4`, `n + λ = (m + 3)²`. -/
structure Sol (m : ℕ) (A : ι → ι → ℕ) : Prop where
  card : Fintype.card ι = 4 * m + 5
  row : ∀ i, ∑ j, A i j = 3 * m + 5
  col : ∀ j, ∑ i, A i j = 3 * m + 5
  rgram : ∀ i i', ∑ j, A i j * A i' j = if i = i' then (m + 3) ^ 2 else 2 * m + 4
  cgram : ∀ j j', ∑ i, A i j * A i j' = if j = j' then (m + 3) ^ 2 else 2 * m + 4

variable {m : ℕ} {A : ι → ι → ℕ}

lemma Sol.tr (h : Sol m A) : Sol m fun i j => A j i := ⟨h.card, h.col, h.row, h.cgram, h.rgram⟩

lemma row_ip (h : Sol m A) {i i' : ι} (hne : i ≠ i') : ∑ j, A i j * A i' j = 2 * m + 4 := by
  rw [h.rgram, if_neg hne]

lemma row_sq (h : Sol m A) (i : ι) : ∑ j, A i j * A i j = (m + 3) ^ 2 := by
  rw [h.rgram, if_pos rfl]

lemma row_prod (h : Sol m A) (i : ι) {c c' : ι} (hne : c ≠ c') : A i c * A i c' ≤ 2 * m + 4 := by
  have := h.cgram c c'
  rw [if_neg hne] at this
  rw [← this]
  exact single_le_sum (f := fun i => A i c * A i c') (fun _ _ => Nat.zero_le _) (mem_univ i)

/-! ## 1. Row types -/

abbrev IsX (m : ℕ) (v : ι → ℕ) : Prop :=
  (∀ c, v c ≤ 2 ∨ v c = m + 2) ∧ cnt v (m + 2) = 1 ∧ cnt v 2 = 1 ∧ cnt v 1 = 2 * m + 1
abbrev IsY (m : ℕ) (v : ι → ℕ) : Prop :=
  (∀ c, v c ≤ 2 ∨ v c = m + 1) ∧ cnt v (m + 1) = 1 ∧ cnt v 2 = m + 2 ∧ cnt v 1 = 0

/-- A row whose largest entry `v c0 ≥ 3` is the only entry above `2`. -/
lemma small_rest (v : ι → ℕ) (c0 : ι) (h3 : 3 ≤ v c0) (hr : ∀ d ∈ univ.erase c0, v d ≤ 2) :
    (∀ c, v c ≤ 2 ∨ v c = v c0) ∧ cnt v (v c0) = 1 ∧
    ∑ d ∈ univ.erase c0, v d = cnt v 1 + 2 * cnt v 2 ∧
    ∑ d ∈ univ.erase c0, v d * v d = cnt v 1 + 4 * cnt v 2 := by
  have e1 : ∀ d ∈ univ.erase c0,
      v d = (if v d = 1 then 1 else 0) + 2 * (if v d = 2 then 1 else 0) := by
    intro d hd
    have := hr d hd
    rcases (by omega : v d = 0 ∨ v d = 1 ∨ v d = 2) with h | h | h <;> rw [h] <;> split_ifs <;> omega
  have e2 : ∀ d ∈ univ.erase c0,
      v d * v d = (if v d = 1 then 1 else 0) + 4 * (if v d = 2 then 1 else 0) := by
    intro d hd
    have := hr d hd
    rcases (by omega : v d = 0 ∨ v d = 1 ∨ v d = 2) with h | h | h <;> rw [h] <;> split_ifs <;> omega
  have c1 : cnt v 1 = ∑ d ∈ univ.erase c0, if v d = 1 then 1 else 0 := by
    rw [cnt_split v c0, if_neg (by omega), zero_add]
  have c2 : cnt v 2 = ∑ d ∈ univ.erase c0, if v d = 2 then 1 else 0 := by
    rw [cnt_split v c0, if_neg (by omega), zero_add]
  refine ⟨fun c => ?_, ?_, ?_, ?_⟩
  · by_cases hc : c = c0
    · right; rw [hc]
    · left; exact hr c (mem_erase.mpr ⟨hc, mem_univ c⟩)
  · rw [cnt_split v c0, if_pos rfl, sum_eq_zero fun d hd => if_neg (by have := hr d hd; omega)]
    rfl
  · rw [sum_congr rfl e1, sum_add_distrib, ← mul_sum, c1, c2]
  · rw [sum_congr rfl e2, sum_add_distrib, ← mul_sum, c1, c2]

/-- **Lemma `l:types`** (first part). -/
theorem types (hm : 2 ≤ m) (v : ι → ℕ) (hne : (univ : Finset ι).Nonempty)
    (hs : ∑ c, v c = 3 * m + 5) (hq : ∑ c, v c * v c = (m + 3) ^ 2)
    (hp : ∀ c c', c ≠ c' → v c * v c' ≤ 2 * m + 4) :
    IsX m v ∨ IsY m v ∨ ∀ c, v c ≤ m := by
  obtain ⟨c0, -, hmax⟩ := univ.exists_max_image v hne
  rw [split1 _ c0] at hs hq
  have hS : ∑ d ∈ univ.erase c0, v d ≤ ∑ d ∈ univ.erase c0, v d * v d :=
    sum_le_sum fun d _ => Nat.le_mul_self _
  have hMle : v c0 ≤ m + 2 := by
    by_contra h
    push_neg at h
    nlinarith
  have hr : m + 1 ≤ v c0 → ∀ d ∈ univ.erase c0, v d ≤ 2 := fun h1 d hd => by
    have := hp c0 d (ne_of_mem_erase hd).symm
    by_contra h
    push_neg at h
    nlinarith
  rcases (by omega : v c0 = m + 2 ∨ v c0 = m + 1 ∨ v c0 ≤ m) with hM | hM | hM
  · obtain ⟨hv, hcM, hs1, hs2⟩ := small_rest v c0 (by omega) (hr (by omega))
    rw [hM] at hv hcM hs hq
    have hq' : ∑ d ∈ univ.erase c0, v d * v d = 2 * m + 5 := by nlinarith
    left
    exact ⟨hv, hcM, by omega, by omega⟩
  · obtain ⟨hv, hcM, hs1, hs2⟩ := small_rest v c0 (by omega) (hr (by omega))
    rw [hM] at hv hcM hs hq
    have hq' : ∑ d ∈ univ.erase c0, v d * v d = 4 * m + 8 := by nlinarith
    right; left
    exact ⟨hv, hcM, by omega, by omega⟩
  · right; right
    exact fun c => (hmax c (mem_univ c)).trans hM

lemma univ_nonempty_of (h : Sol m A) : (univ : Finset ι).Nonempty := by
  rw [← card_pos, card_univ, h.card]; omega

lemma rowType (hm : 2 ≤ m) (h : Sol m A) (i : ι) : IsX m (A i) ∨ IsY m (A i) ∨ ∀ c, A i c ≤ m :=
  types hm (A i) (univ_nonempty_of h) (h.row i) (row_sq h i) fun _ _ hne => row_prod h i hne

/-! ## 2. No type `Z` for `m = 9` and `m ≥ 11` -/

theorem noZ_row (hm : m = 9 ∨ 11 ≤ m) (v : ι → ℕ) (hc2 : 2 ≤ Fintype.card ι)
    (hs : ∑ c, v c = 3 * m + 5) (hq : ∑ c, v c * v c = (m + 3) ^ 2)
    (hp : ∀ c c', c ≠ c' → v c * v c' ≤ 2 * m + 4) (hle : ∀ c, v c ≤ m) : False := by
  have hne : (univ : Finset ι).Nonempty := by rw [← card_pos, card_univ]; omega
  obtain ⟨c0, -, hmax⟩ := univ.exists_max_image v hne
  have hne' : (univ.erase c0).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ _), card_univ]; omega
  obtain ⟨c1, hc1, hmax1⟩ := (univ.erase c0).exists_max_image v hne'
  rw [split1 _ c0] at hs hq
  have hsq : ∑ d ∈ univ.erase c0, v d * v d ≤ v c1 * ∑ d ∈ univ.erase c0, v d := by
    rw [mul_sum]
    exact sum_le_sum fun d hd => Nat.mul_le_mul_right _ (hmax1 d hd)
  have hcl : v c1 * v c0 ≤ 2 * m + 4 := hp c1 c0 (ne_of_mem_erase hc1)
  have ha := arith_nat m (v c0) (v c1) hm (hmax c1 (mem_univ _)) (hle c0) hcl
  have e : v c1 * (v c0 + ∑ d ∈ univ.erase c0, v d) = v c1 * (3 * m + 5) := by rw [hs]
  nlinarith

/-! ## 3. Type `Z` for `m = 6` -/

abbrev IsZ6 (v : ι → ℕ) : Prop :=
  (∀ c, v c = 0 ∨ v c = 2 ∨ v c = 3 ∨ v c = 4) ∧ cnt v 4 = 4 ∧ cnt v 3 = 1 ∧ cnt v 2 = 2

lemma cnt_or {v : ι → ℕ} {L : ℕ} (hp : ∀ c c', c ≠ c' → v c * v c' ≤ L) {a b : ℕ}
    (hab : a ≠ b) (hl : L < a * b) : cnt v a = 0 ∨ cnt v b = 0 := by
  by_contra h
  push_neg at h
  obtain ⟨c, hc⟩ := exists_of_cnt (Nat.pos_of_ne_zero h.1)
  obtain ⟨c', hc'⟩ := exists_of_cnt (Nat.pos_of_ne_zero h.2)
  have hne : c ≠ c' := by rintro rfl; exact hab (hc.symm.trans hc')
  have := hp c c' hne
  rw [hc, hc'] at this
  omega

lemma cnt_le1 {v : ι → ℕ} {L : ℕ} (hp : ∀ c c', c ≠ c' → v c * v c' ≤ L) {a : ℕ}
    (hl : L < a * a) : cnt v a ≤ 1 :=
  card_le_one.mpr fun c hc c' hc' => by
    by_contra hne
    have := hp c c' hne
    rw [(mem_filter.mp hc).2, (mem_filter.mp hc').2] at this
    omega

theorem typeZ6 (v : ι → ℕ) (hs : ∑ c, v c = 23) (hq : ∑ c, v c * v c = 81)
    (hp : ∀ c c', c ≠ c' → v c * v c' ≤ 16) (hle : ∀ c, v c ≤ 6) : IsZ6 v := by
  have hv : ∀ c, v c < 7 := fun c => Nat.lt_succ_of_le (hle c)
  have e1 := sum_fiber v 7 hv (fun k => k)
  have e2 := sum_fiber v 7 hv (fun k => k * k)
  simp only [sum_range_succ, sum_range_zero] at e1 e2
  rw [hs] at e1
  rw [hq] at e2
  have a1 := cnt_le1 hp (a := 6) (by norm_num)
  have a2 := cnt_le1 hp (a := 5) (by norm_num)
  have a3 := cnt_or hp (a := 6) (b := 5) (by norm_num) (by norm_num)
  have a4 := cnt_or hp (a := 6) (b := 4) (by norm_num) (by norm_num)
  have a5 := cnt_or hp (a := 6) (b := 3) (by norm_num) (by norm_num)
  have a6 := cnt_or hp (a := 5) (b := 4) (by norm_num) (by norm_num)
  have h4 : cnt v 4 = 4 := by omega
  have h3 : cnt v 3 = 1 := by omega
  have h2 : cnt v 2 = 2 := by omega
  have h1 : cnt v 1 = 0 := by omega
  have h5 : cnt v 5 = 0 := by omega
  have h6 : cnt v 6 = 0 := by omega
  refine ⟨fun c => ?_, h4, h3, h2⟩
  have := hle c
  have := cnt_zero h1 c
  have := cnt_zero h5 c
  have := cnt_zero h6 c
  omega

/-- **Lemma `l:Z6`.** -/
theorem noZ6 (h : Sol 6 A)
    (rowT : ∀ i, IsX 6 (A i) ∨ IsY 6 (A i) ∨ IsZ6 (A i))
    (colT : ∀ c, IsX 6 (fun i => A i c) ∨ IsY 6 (fun i => A i c) ∨ IsZ6 (fun i => A i c))
    (s : ι) (hs : IsZ6 (A s)) : False := by
  -- entries `7` lie in `Y` rows; entries `3`, `4` in `Z` rows and columns
  have rowY7 : ∀ w c, A w c = 7 → IsY 6 (A w) := fun w c h7 => by
    rcases rowT w with hX | hY | hZ
    · rcases hX.1 c with h | h <;> omega
    · exact hY
    · rcases hZ.1 c with h | h | h | h <;> omega
  have rowZ : ∀ w c, (A w c = 3 ∨ A w c = 4) → IsZ6 (A w) := fun w c h34 => by
    rcases rowT w with hX | hY | hZ
    · rcases hX.1 c with h | h <;> omega
    · rcases hY.1 c with h | h <;> omega
    · exact hZ
  have colZ : ∀ w c, (A w c = 3 ∨ A w c = 4) → IsZ6 (fun i => A i c) := fun w c h34 => by
    rcases colT c with hX | hY | hZ
    · rcases hX.1 w with h | h <;> simp only at h <;> omega
    · rcases hY.1 w with h | h <;> simp only at h <;> omega
    · exact hZ
  have no1 : ∀ w d, (IsY 6 (A w) ∨ IsZ6 (A w)) → A w d ≠ 1 := fun w d hw => by
    rcases hw with hY | hZ
    · exact cnt_zero hY.2.2.2 d
    · rcases hZ.1 d with h | h | h | h <;> omega
  -- `s` is zero in every `Y` column
  have zeroY : ∀ β, IsY 6 (fun i => A i β) → A s β = 0 := fun β hβ => by
    obtain ⟨w, hw⟩ := exists_of_cnt (by rw [hβ.2.1]; norm_num : 0 < cnt (fun i => A i β) (6 + 1))
    have hw7 : A w β = 7 := hw
    have hwY := rowY7 w β hw7
    have hsw : s ≠ w := by
      rintro rfl
      rcases hs.1 β with h | h | h | h <;> omega
    have h02 : A s β = 0 ∨ A s β = 2 := by
      rcases hs.1 β with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rcases hβ.1 s with h' | h' <;> simp only at h' <;> omega
      · rcases hβ.1 s with h' | h' <;> simp only at h' <;> omega
    rcases h02 with h0 | h2
    · exact h0
    exfalso
    have hip := row_ip h hsw
    rw [split1 _ β, h2, hw7] at hip
    have hrest : ∑ d ∈ univ.erase β, A s d * A w d = 2 := by omega
    exact no_two (univ.erase β) (fun d => A s d * A w d)
      (fun d _ => prod04 (no1 s d (Or.inr hs)) (no1 w d (Or.inl hwY))) hrest
  -- the column `d` of the entry `3` of `s`
  obtain ⟨d, hd⟩ := exists_of_cnt (by rw [hs.2.2.1]; norm_num : 0 < cnt (A s) 3)
  have hdZ := colZ s d (Or.inl hd)
  have hE2c : #(univ.filter fun e => A s e = 2) = 2 := hs.2.2.2
  have hTc : #(univ.filter fun t => A t d = 4) = 4 := hdZ.2.1
  -- every row with `4` in column `d` has a `2` in a column where `s` has `2`
  have hcover : (univ.filter fun t => A t d = 4) ⊆ (univ.filter fun e => A s e = 2).biUnion
      fun e => (univ.filter fun t => A t e = 2).erase s := by
    intro t ht
    have htd : A t d = 4 := (mem_filter.mp ht).2
    have hts : t ≠ s := by rintro rfl; omega
    have htZ := rowZ t d (Or.inr htd)
    have hip := row_ip h (Ne.symm hts)
    rw [split1 _ d, hd, htd] at hip
    have hrest : ∑ e ∈ univ.erase d, A s e * A t e = 4 := by omega
    obtain ⟨e, he, he0⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hrest]; norm_num :
      ∑ e ∈ univ.erase d, A s e * A t e ≠ 0)
    have hle : A s e * A t e ≤ 4 := by
      have := single_le_sum (f := fun e => A s e * A t e) (fun _ _ => Nat.zero_le _) he
      omega
    have hs0 : A s e ≠ 0 := fun h0 => he0 (by rw [h0, zero_mul])
    have ht0 : A t e ≠ 0 := fun h0 => he0 (by rw [h0, mul_zero])
    have hse : A s e = 2 ∧ A t e = 2 := by
      rcases hs.1 e with h1 | h1 | h1 | h1 <;> rcases htZ.1 e with h2 | h2 | h2 | h2 <;>
        rw [h1, h2] at hle <;> exact ⟨by omega, by omega⟩
    rw [mem_biUnion]
    exact ⟨e, mem_filter.mpr ⟨mem_univ _, hse.1⟩,
      mem_erase.mpr ⟨hts, mem_filter.mpr ⟨mem_univ _, hse.2⟩⟩⟩
  -- each such column has at most one further `2`
  have hfib : ∀ e ∈ univ.filter (fun e => A s e = 2),
      #((univ.filter fun t => A t e = 2).erase s) ≤ 1 := by
    intro e he
    have hse : A s e = 2 := (mem_filter.mp he).2
    rw [card_erase_of_mem (s := univ.filter fun t => A t e = 2) (mem_filter.mpr ⟨mem_univ _, hse⟩)]
    have : cnt (fun i => A i e) 2 ≤ 2 := by
      rcases colT e with hX | hY | hZ
      · rw [hX.2.2.1]; norm_num
      · have := zeroY e hY; omega
      · rw [hZ.2.2.2]
    have h' : #(univ.filter fun t => A t e = 2) ≤ 2 := this
    omega
  have := (card_le_card hcover).trans card_biUnion_le
  have := this.trans (sum_le_card_nsmul _ _ 1 hfib)
  rw [hE2c, hTc, smul_eq_mul] at this
  omega

/-! ## 4. At most one `Y` row (Lemma `l:Y`) -/

section XY

variable (hm : 2 ≤ m) (h : Sol m A) (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i))
  (colT : ∀ c, IsX m (fun i => A i c) ∨ IsY m (fun i => A i c))
include hm h rowT colT

omit h colT in
lemma isY_of {w c : ι} (h1 : A w c = m + 1) : IsY m (A w) := by
  rcases rowT w with hX | hY
  · rcases hX.1 c with h' | h' <;> omega
  · exact hY

omit h rowT in
lemma isYcol_of {w c : ι} (h1 : A w c = m + 1) : IsY m (fun i => A i c) := by
  rcases colT c with hX | hY
  · rcases hX.1 w with h' | h' <;> simp only at h' <;> omega
  · exact hY

/-- A `Y` row `w'` is zero in the column of the entry `m + 1` of another `Y` row `w`. -/
lemma Y_eps {w w' β : ι} (hne : w ≠ w') (hw' : IsY m (A w')) (hβ : A w β = m + 1) :
    A w' β = 0 := by
  have hw := isY_of hm rowT hβ
  have hcol := isYcol_of hm colT hβ
  have h1 : A w' β ≠ m + 1 := fun h' => hne (uniq (le_of_eq hcol.2.1) hβ h')
  have h1' : A w' β ≠ 1 := cnt_zero hw'.2.2.2 β
  have h2 : A w' β ≤ 2 := (hcol.1 w').resolve_right h1
  by_contra h0
  have h2' : A w' β = 2 := by omega
  have hip := row_ip h hne
  rw [split1 _ β, hβ, h2'] at hip
  have hrest : ∑ d ∈ univ.erase β, A w d * A w' d = 2 := by omega
  exact no_two (univ.erase β) (fun d => A w d * A w' d)
    (fun d _ => prod04 (cnt_zero hw.2.2.2 d) (cnt_zero hw'.2.2.2 d)) hrest

theorem Y_unique {w w' : ι} (hw : IsY m (A w)) (hw' : IsY m (A w')) : w = w' := by
  by_contra hne
  obtain ⟨β, hβ⟩ := exists_of_cnt (by rw [hw.2.1]; norm_num : 0 < cnt (A w) (m + 1))
  obtain ⟨β', hβ'⟩ := exists_of_cnt (by rw [hw'.2.1]; norm_num : 0 < cnt (A w') (m + 1))
  have e1 := Y_eps hm h rowT colT hne hw' hβ
  have e2 := Y_eps hm h rowT colT (Ne.symm hne) hw hβ'
  have hip := row_ip h hne
  obtain ⟨γ, -, hγ⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hip]; omega :
    ∑ j, A w j * A w' j ≠ 0)
  have hwγ : A w γ ≠ 0 := fun h0 => hγ (by rw [h0, zero_mul])
  have hw'γ : A w' γ ≠ 0 := fun h0 => hγ (by rw [h0, mul_zero])
  have hγβ : γ ≠ β := by rintro rfl; exact hw'γ e1
  have hγβ' : γ ≠ β' := by rintro rfl; exact hwγ e2
  have a2 : A w γ = 2 := by
    have := cnt_zero hw.2.2.2 γ
    have h' : A w γ ≠ m + 1 := fun h' => hγβ (uniq (le_of_eq hw.2.1) h' hβ)
    rcases hw.1 γ with h'' | h'' <;> omega
  have a2' : A w' γ = 2 := by
    have := cnt_zero hw'.2.2.2 γ
    have h' : A w' γ ≠ m + 1 := fun h' => hγβ' (uniq (le_of_eq hw'.2.1) h' hβ')
    rcases hw'.1 γ with h'' | h'' <;> omega
  rcases colT γ with hX | hY
  · exact hne (uniq (le_of_eq hX.2.2.1) (v := fun i => A i γ) a2 a2')
  · obtain ⟨w'', hw''⟩ := exists_of_cnt (by rw [hY.2.1]; norm_num :
      0 < cnt (fun i => A i γ) (m + 1))
    have hw''' : A w'' γ = m + 1 := hw''
    have hne' : w'' ≠ w := by rintro rfl; omega
    have := Y_eps hm h rowT colT hne' hw hw'''
    omega

/-! ## 5. The complement property and the count -/

omit h rowT colT in
lemma nz {a : ι} (hX : IsX m (A a)) : ∑ d, (if A a d = 0 then 0 else 1) = 2 * m + 3 := by
  have : ∀ d, (if A a d = 0 then 0 else 1) = (if A a d = 1 then 1 else 0) +
      (if A a d = 2 then 1 else 0) + (if A a d = m + 2 then 1 else 0) := fun d => by
    rcases hX.1 d with h' | h'
    · rcases (by omega : A a d = 0 ∨ A a d = 1 ∨ A a d = 2) with h'' | h'' | h'' <;>
        rw [h''] <;> split_ifs <;> omega
    · rw [h']; split_ifs <;> omega
  rw [sum_congr rfl fun d _ => this d, sum_add_distrib, sum_add_distrib, ← cnt_eq, ← cnt_eq,
    ← cnt_eq, hX.2.1, hX.2.2.1, hX.2.2.2]

omit hm rowT colT in
lemma off_zero {a b c : ι} (hab : a ≠ b) (h10 : A a c * A b c = 2 * m + 4) :
    ∀ d, d ≠ c → A a d * A b d = 0 := by
  have hip := row_ip h hab
  rw [split1 _ c, h10] at hip
  have : ∑ d ∈ univ.erase c, A a d * A b d = 0 := by omega
  intro d hd
  exact (sum_eq_zero_iff.mp this) d (mem_erase.mpr ⟨hd, mem_univ d⟩)

omit rowT colT in
/-- **Complement property.** -/
lemma cover {a b c : ι} (ha : IsX m (A a)) (hb : IsX m (A b)) (hab : a ≠ b)
    (hac : A a c = 2) (hbc : A b c = m + 2) : ∀ d, A a d ≠ 0 ∨ A b d ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨d0, h0a, h0b⟩ := hcon
  have hz := off_zero h hab (by rw [hac, hbc]; ring)
  have hd0c : d0 ≠ c := by rintro rfl; omega
  have hsum : ∑ d, ((if A a d = 0 then 0 else 1) + (if A b d = 0 then 0 else 1)) =
      4 * m + 6 := by
    rw [sum_add_distrib, nz hm ha, nz hm hb]; ring
  have hle : ∀ d ∈ (univ.erase c).erase d0,
      (if A a d = 0 then 0 else 1) + (if A b d = 0 then 0 else 1) ≤ 1 := by
    intro d hd
    have := hz d (mem_erase.mp (mem_erase.mp hd).2).1
    rcases Nat.mul_eq_zero.mp this with h' | h'
    · rw [if_pos h']
      split_ifs <;> norm_num
    · rw [if_pos h']
      split_ifs <;> norm_num
  have hrest := sum_le_card_nsmul _ _ 1 hle
  have hc15 : #((univ.erase c).erase d0) = 4 * m + 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hd0c, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, h.card]
    omega
  rw [hc15, smul_eq_mul] at hrest
  rw [split1 _ c, split2 _ _ (mem_erase.mpr ⟨hd0c, mem_univ d0⟩), hac, hbc, h0a, h0b] at hsum
  norm_num at hsum
  omega

/-- The `2` of an `X` row lies in a `Y` column. -/
theorem twoCol (r : ι) (hr : IsX m (A r)) :
    ∃ c', A r c' = 2 ∧ ¬ IsX m (fun i => A i c') := by
  obtain ⟨c, hc⟩ := exists_of_cnt (by rw [hr.2.1]; norm_num : 0 < cnt (A r) (m + 2))
  obtain ⟨c', hc'⟩ := exists_of_cnt (by rw [hr.2.2.1]; norm_num : 0 < cnt (A r) 2)
  refine ⟨c', hc', fun hX' => ?_⟩
  have hXc : IsX m (fun i => A i c) := by
    rcases colT c with hX | hY
    · exact hX
    · rcases hY.1 r with h' | h' <;> simp only at h' <;> omega
  obtain ⟨u, hu⟩ := exists_of_cnt (by rw [hXc.2.2.1]; norm_num : 0 < cnt (fun i => A i c) 2)
  obtain ⟨r', hr'⟩ := exists_of_cnt (by rw [hX'.2.1]; norm_num : 0 < cnt (fun i => A i c') (m + 2))
  have hu' : A u c = 2 := hu
  have hr'' : A r' c' = m + 2 := hr'
  have hr'X : IsX m (A r') := by
    rcases rowT r' with hX | hY
    · exact hX
    · rcases hY.1 c' with h' | h' <;> omega
  have hcc' : c ≠ c' := by rintro rfl; omega
  have hur : u ≠ r := by rintro rfl; omega
  have hrr' : r ≠ r' := by rintro rfl; omega
  have hz := off_zero h hur (by rw [hu', hc]; ring)
  have huc' : A u c' = 0 := by
    have := hz c' (Ne.symm hcc')
    rw [hc'] at this
    omega
  have hur' : u ≠ r' := by rintro rfl; omega
  have hcov := cover hm h hr hr'X hrr' hc' hr''
  have hip := row_ip h hur'
  have h12 : ∑ d ∈ univ.erase c, A u d = 3 * m + 3 := by
    have := h.row u
    rw [split1 _ c, hu'] at this
    omega
  have hle : ∑ d ∈ univ.erase c, A u d ≤ ∑ d ∈ univ.erase c, A u d * A r' d :=
    sum_le_sum fun d hd => by
      have hdc := (mem_erase.mp hd).1
      by_cases h0 : A u d = 0
      · rw [h0]
        simp
      · have hrd : A r d = 0 := by
          rcases Nat.mul_eq_zero.mp (hz d hdc) with h' | h'
          · exact absurd h' h0
          · exact h'
        have hr'd : A r' d ≠ 0 := (hcov d).resolve_left (by simpa using hrd)
        calc A u d = A u d * 1 := (mul_one _).symm
          _ ≤ A u d * A r' d := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hr'd)
  have hle2 : ∑ d ∈ univ.erase c, A u d * A r' d ≤ ∑ d, A u d * A r' d :=
    sum_le_sum_of_subset (subset_univ _)
  omega

/-- No matrix all of whose rows and columns have type `X` or `Y`. -/
theorem no_matrix_XY : False := by
  have hT : Sol m fun i j => A j i := h.tr
  have hc2 : 2 ≤ Fintype.card ι := by rw [h.card]; omega
  obtain ⟨i0, i1, hi01⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  obtain ⟨r0, hr0⟩ : ∃ r, IsX m (A r) := by
    by_contra h'
    push_neg at h'
    exact hi01 (Y_unique hm h rowT colT ((rowT i0).resolve_left (h' i0))
      ((rowT i1).resolve_left (h' i1)))
  obtain ⟨c0, -, hc0⟩ := twoCol hm h rowT colT r0 hr0
  have hY0 : IsY m (fun i => A i c0) := (colT c0).resolve_left hc0
  have hsub : ∀ r, IsX m (A r) → A r c0 = 2 := fun r hr => by
    obtain ⟨c, hc, hcX⟩ := twoCol hm h rowT colT r hr
    have : c = c0 := Y_unique hm hT colT rowT ((colT c).resolve_left hcX) hY0
    rw [← this]
    exact hc
  have h1 : #(univ.filter fun r => IsX m (A r)) ≤ m + 2 := by
    calc #(univ.filter fun r => IsX m (A r)) ≤ #(univ.filter fun r => A r c0 = 2) :=
          card_le_card fun r hr => mem_filter.mpr ⟨mem_univ _, hsub r (mem_filter.mp hr).2⟩
      _ = m + 2 := hY0.2.2.1
  have h2 : #(univ.filter fun r => ¬ IsX m (A r)) ≤ 1 := card_le_one.mpr fun a ha b hb =>
    Y_unique hm h rowT colT ((rowT a).resolve_left (mem_filter.mp ha).2)
      ((rowT b).resolve_left (mem_filter.mp hb).2)
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset ι))
    (p := fun r => IsX m (A r))
  rw [card_univ, h.card] at h3
  omega

end XY

/-! ## The matrix does not exist -/

/-- For `m = 3`, reduce to the hand proof on `Fin 17`. -/
theorem no_matrix3 (h : Sol 3 A) : False := by
  have hc : Fintype.card ι = 17 := by rw [h.card]
  let e : ι ≃ Fin 17 := Fintype.equivFinOfCardEq hc
  apply Hand.no_sol
  refine ⟨fun i j => A (e.symm i) (e.symm j), fun i => ?_, fun j => ?_, fun i i' => ?_,
    fun j j' => ?_⟩
  · have := Equiv.sum_comp e.symm (fun j => A (e.symm i) j)
    rw [this]; exact h.row _
  · have := Equiv.sum_comp e.symm (fun i => A i (e.symm j))
    rw [this]; exact h.col _
  · have := Equiv.sum_comp e.symm (fun j => A (e.symm i) j * A (e.symm i') j)
    rw [this, h.rgram]
    simp only [e.symm.injective.eq_iff]
    split_ifs <;> norm_num
  · have := Equiv.sum_comp e.symm (fun i => A i (e.symm j) * A i (e.symm j'))
    rw [this, h.cgram]
    simp only [e.symm.injective.eq_iff]
    split_ifs <;> norm_num

/-- **The orbit matrix does not exist** (Section 3 of the paper): for `m ≥ 3` with
`m² + 3m + 5` prime there is no `(4m+5) × (4m+5)` matrix `A` with row and column sums `3m + 5`
and `A Aᵀ = Aᵀ A = ((m+2)² + 1) I + (2m + 4) J`. -/
theorem no_matrix (hm : 3 ≤ m) (hp : (m ^ 2 + 3 * m + 5).Prime) (h : Sol m A) : False := by
  have h3 := three_dvd m hp
  have hT : Sol m fun i j => A j i := h.tr
  have hc2 : 2 ≤ Fintype.card ι := by rw [h.card]; omega
  rcases (by omega : m = 3 ∨ m = 6 ∨ m = 9 ∨ 11 ≤ m) with rfl | rfl | hbig | hbig
  · exact no_matrix3 h
  · have rT : ∀ (B : ι → ι → ℕ), Sol 6 B → ∀ i, IsX 6 (B i) ∨ IsY 6 (B i) ∨ IsZ6 (B i) :=
      fun B hB i => by
        rcases rowType (by norm_num) hB i with hX | hY | hZ
        · exact Or.inl hX
        · exact Or.inr (Or.inl hY)
        · exact Or.inr (Or.inr (typeZ6 (B i) (hB.row i) (row_sq hB i)
            (fun _ _ hne => row_prod hB i hne) hZ))
    have rowT := rT A h
    have colT := rT _ hT
    have rowXY : ∀ i, IsX 6 (A i) ∨ IsY 6 (A i) := fun i => by
      rcases rowT i with hX | hY | hZ
      · exact Or.inl hX
      · exact Or.inr hY
      · exact (noZ6 h rowT colT i hZ).elim
    have colXY : ∀ c, IsX 6 (fun i => A i c) ∨ IsY 6 (fun i => A i c) := fun c => by
      rcases colT c with hX | hY | hZ
      · exact Or.inl hX
      · exact Or.inr hY
      · exact (noZ6 hT colT rowT c hZ).elim
    exact no_matrix_XY (by norm_num) h rowXY colXY
  all_goals
    have hb : m = 9 ∨ 11 ≤ m := by omega
    have rT : ∀ (B : ι → ι → ℕ), Sol m B → ∀ i, IsX m (B i) ∨ IsY m (B i) := fun B hB i => by
      rcases rowType (by omega) hB i with hX | hY | hZ
      · exact Or.inl hX
      · exact Or.inr hY
      · exact (noZ_row hb (B i) hc2 (hB.row i) (row_sq hB i)
          (fun _ _ hne => row_prod hB i hne) hZ).elim
    exact no_matrix_XY (by omega) h (rT A h) (rT _ hT)

end Family

/-! ## Theorem 1.1 -/

/-- **Theorem 1.1.** Let `m ≥ 3`, `n = (m + 2)² + 1`, and let `p = n - m` be prime. A projective
plane of order `n` has no collineation `σ` of order `p` (`σ ^ p = 1`, `σ ≠ 1`) that fixes a
subplane of order `m` pointwise. -/
theorem Family.no_collineation {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}
    (pl : ProjectivePlane P L n) (σ : Collineation pl) (m p : ℕ) [Fact p.Prime] (hm : 3 ≤ m)
    (hn : n = (m + 2) ^ 2 + 1) (hp : p = n - m) (hσ : σ.toP ^ p = 1) (hσ1 : σ.toP ≠ 1)
    (S : Finset P) (T : Finset L) (hS : BandPlane.IsSubplane pl S T m)
    (hfix : ∀ x ∈ S, σ.toP x = x) : False := by
  have e1 : (m + 2) ^ 2 = m ^ 2 + 4 * m + 4 := by ring
  have e3 : (m + 3) ^ 2 = m ^ 2 + 6 * m + 9 := by ring
  have e4 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
  have hn' : n = m + p := by omega
  have hmp : m ^ 2 + m < p := by omega
  have hσL := BandPlane.toL_pow_eq_one σ (by omega) hσ
  have hf : σ.fixedPts.card = m ^ 2 + m + 1 := by
    rw [hS.fixedPts_eq σ hfix p hn' hσ hσ1 (by omega)]; exact hS.card_S
  obtain ⟨A, hrow, hcol, hgram, hgram'⟩ :=
    BandPlane.orbit_matrix pl σ m p hn' (by omega) hmp hσ hσL hf
  have hpm : p = m ^ 2 + 3 * m + 5 := by omega
  have hpr : (m ^ 2 + 3 * m + 5).Prime := by rw [← hpm]; exact Fact.out
  refine Family.no_matrix hm hpr (A := A) ⟨?_, fun k => ?_, fun l => ?_, fun k k' => ?_,
    fun l l' => ?_⟩
  · rw [Fintype.card_fin]; omega
  · rw [hrow]; omega
  · rw [hcol]; omega
  · rw [hgram]; split_ifs <;> omega
  · rw [hgram']; split_ifs <;> omega

end Plane26

#print axioms Plane26.Family.no_matrix
#print axioms Plane26.Family.no_collineation
