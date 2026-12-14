import Plane26.Family

/-!
# Theorem 1.6: `n = (m + 2)² + 3`, `m ≥ 12`

Let `m ≥ 12`, `n = (m + 2)² + 3`, `p = n - m = m² + 3m + 7` prime. By `BandPlane.orbit_matrix` a
collineation of order `p` fixing a subplane of order `m` pointwise gives a `v × v` matrix `A`,
`v = 4m + 7`, with row and column sums `3m + 7` and `A Aᵀ = Aᵀ A = n I + (2m + 6) J`
(`Three.Sol`). Following Sections 5 and 6 of the paper:

1. **Row types** (`types`, Lemma `l:types3`): for `m ≥ 12` every row and column has type
   `X = (m+2, 2², 1^{2m+1})` or `Y = (m+1, 2^{m+3})`. Proof by one inequality in the two largest
   entries (`arith_nat`; `m = 12, 13` by cases, `m ≥ 14` by the convexity estimate `arith_gen`),
   instead of the computer enumeration used in the paper for `m = 12, 13`.
2. **Normal form** (`exists_nf`): a column permutation puts the entry `m + 2` or `m + 1` of row
   `i` on the diagonal.
3. **At least one `X` row** (`no_X`): the argument of Section 6 with `j = 2` (Remark `r:famX16`),
   for all `m ≥ 12`: `twins_c` (Lemma `l:twins`(c)), `famclasses` (Lemma `l:famclasses`),
   `count_u`, `pair_card`, `s_pair` (Lemma `l:famsizes`); the final count uses, instead of
   classes, that `s(u) + s(w) = x - 4m - 2` for every arrow `u → w` between `X` indices, so
   `∑ s² = (x - 4m - 2) E`, `∑ s = 2E`, and Cauchy–Schwarz.
4. **All rows `Y`, `m` even** (`no_allY_even`, Lemma `l:allY`): exactly one arrow between any two
   indices, contradicting the row and column sums.
5. **All rows `Y`, `m` odd**: reduced to an oriented graph (`allY_graph`, Lemma `l:allY`,
   structure `AllYGraph`). The rest of Section `s:allY` (Lemmas `l:spec`--`l:components`) is
   stated here as `AllYGraphExcluded μ`, a hypothesis of `Three.no_collineation_of`; it is proved
   for `μ ≥ 9` in `Plane26/ThreeAllY.lean` (`Three.allYGraphExcluded`), which also gives the
   hypothesis-free `Three.no_collineation`. Lemma `l:spec`(a) is proved as a quadratic-form inequality
   without eigenvalues (`AllYGraph.quad`), with the test-vector form used for `λ₂`
   (`AllYGraph.two_sets`).

Main results:
* `Three.no_collineation_even`: Theorem 1.6 for even `m ≥ 12`, no hypothesis.
* `Three.no_collineation_of`: Theorem 1.6 for all `m ≥ 12`, assuming `AllYGraphExcluded μ` for
  `μ ≥ 9` (used only for odd `m ≥ 15` with all rows of type `Y`; `m = 13` is excluded as
  `215 = 5 · 43`).
* `Three.no_matrix`: no orbit matrix with an `X` row (all `m ≥ 12`), none at all for even `m`.
-/

open Finset
open scoped Classical

namespace Plane26

namespace Three

open Family (cnt cnt_eq exists_of_cnt cnt_zero uniq split1 split2 cnt_split small_rest)

/-! ## Arithmetic -/

/-- The convexity estimate of Lemma `l:types`, as an inequality in the largest entry `M` and the
second largest entry `c` (generic form). -/
lemma arith_gen (m M c l K T : ℝ) (hl : 0 < l) (hmK : m ≤ K) (hc0 : 0 ≤ c) (hcM : c ≤ M)
    (hMm : M ≤ m) (hcl : c * M ≤ l) (hT : 0 < T) (hpoly : l * K ^ 2 < T ^ 2)
    (hhm : 0 < m * (T + l) - m ^ 3 - l * K) : M ^ 2 + c * (K - M) < T := by
  have hK : 0 ≤ K - M := by linarith
  have hM0 : 0 ≤ M := le_trans hc0 hcM
  by_cases hMl : M ^ 2 ≤ l
  · have h1 : c * (K - M) ≤ M * (K - M) := mul_le_mul_of_nonneg_right hcM hK
    have h2 : M * K < T := by
      by_contra h
      push_neg at h
      have h3 : T ^ 2 ≤ (M * K) ^ 2 := pow_le_pow_left₀ hT.le h 2
      have h4 : (M * K) ^ 2 ≤ l * K ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hMl (sq_nonneg _)
      linarith
    nlinarith
  · push_neg at hMl
    set s := Real.sqrt l with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = l := Real.sq_sqrt hl.le
    have hMpos : 0 < M := by
      rcases hM0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hMl; nlinarith
    have hsM : s < M := by
      by_contra h
      push_neg at h
      have := mul_self_le_mul_self hM0 h
      nlinarith
    have hsK : s * K < T := by
      by_contra h
      push_neg at h
      have h3 : T ^ 2 ≤ (s * K) ^ 2 := pow_le_pow_left₀ hT.le h 2
      have h4 : (s * K) ^ 2 = l * K ^ 2 := by rw [mul_pow, hss]
      linarith
    have hs3 : s ^ 3 = s * l := by rw [← hss]; ring
    have hspos : 0 < s := Real.sqrt_pos.mpr hl
    have hhs : 0 < s * (T + l) - s ^ 3 - l * K := by
      rw [hs3]
      have h1 := mul_lt_mul_of_pos_left hsK hspos
      have e : s * (s * K) = l * K := by rw [← mul_assoc, ← sq, hss]
      nlinarith
    have hident : (m - s) * (M * (T + l) - M ^ 3 - l * K) =
        (m - M) * (s * (T + l) - s ^ 3 - l * K) +
        (M - s) * (m * (T + l) - m ^ 3 - l * K) +
        (m - s) * (M - s) * (m - M) * (M + s + m) := by ring
    have hhM : 0 < M * (T + l) - M ^ 3 - l * K := by
      have h1 : 0 ≤ (m - M) * (s * (T + l) - s ^ 3 - l * K) := mul_nonneg (by linarith) hhs.le
      have h2 : 0 < (M - s) * (m * (T + l) - m ^ 3 - l * K) := mul_pos (by linarith) hhm
      have h3 : 0 ≤ (m - s) * (M - s) * (m - M) * (M + s + m) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
          (by linarith)
      have hpos : 0 < m - s := by linarith
      by_contra hneg
      push_neg at hneg
      have := mul_nonpos_of_nonneg_of_nonpos hpos.le hneg
      linarith
    have hcM' : M * (c * (K - M)) ≤ l * (K - M) := by
      rw [← mul_assoc, mul_comm M c]; exact mul_le_mul_of_nonneg_right hcl hK
    have : M * (M ^ 2 + c * (K - M)) < M * T := by nlinarith
    exact lt_of_mul_lt_mul_left this hMpos.le

/-- The estimate for `n = (m+2)² + 3` (`λ = 2m + 6`, `K = 3m + 7`, `n + λ = (m+3)² + 4`), `m ≥ 12`:
a row with largest entry `M ≤ m` and second largest entry `c` has sum of squares less than
`(m+3)² + 4`. For `m = 12, 13` by cases, for `m ≥ 14` from `arith_gen`. -/
lemma arith_nat (m M c : ℕ) (hm : 12 ≤ m) (hcM : c ≤ M) (hMm : M ≤ m)
    (hcl : c * M ≤ 2 * m + 6) : M ^ 2 + c * (3 * m + 7) < (m + 3) ^ 2 + 4 + c * M := by
  rcases (by omega : m = 12 ∨ m = 13 ∨ 14 ≤ m) with rfl | rfl | hm
  · interval_cases M <;> interval_cases c <;> omega
  · interval_cases M <;> interval_cases c <;> omega
  · have hmr : (14 : ℝ) ≤ m := by exact_mod_cast hm
    have ht : (0 : ℝ) ≤ m - 14 := by linarith
    have hpoly : (2 * (m : ℝ) + 6) * (3 * m + 7) ^ 2 < ((m + 3) ^ 2 + 4) ^ 2 := by
      have e : (((m : ℝ) + 3) ^ 2 + 4) ^ 2 - (2 * m + 6) * (3 * m + 7) ^ 2 =
          (m - 14) ^ 4 + 50 * (m - 14) ^ 3 + 848 * (m - 14) ^ 2 + 5126 * (m - 14) + 4215 := by
        ring
      nlinarith [pow_nonneg ht 3, pow_nonneg ht 4, sq_nonneg ((m : ℝ) - 14)]
    have h := arith_gen (m : ℝ) M c (2 * m + 6) (3 * m + 7) ((m + 3) ^ 2 + 4) (by positivity)
      (by linarith) (by positivity) (by exact_mod_cast hcM) (by exact_mod_cast hMm)
      (by exact_mod_cast hcl) (by positivity) hpoly (by nlinarith)
    have h' : (M : ℝ) ^ 2 + c * (3 * m + 7) < (m + 3) ^ 2 + 4 + c * M := by nlinarith
    exact_mod_cast h'

/-! ## The matrix and its row types -/

variable {ι : Type*} [Fintype ι]

/-- The orbit matrix of Lemma `l:orbit` on the curve `n = (m + 2)² + 3`: `v = 4m + 7`,
`K = 3m + 7`, `λ = 2m + 6`, `n + λ = (m + 3)² + 4`. -/
structure Sol (m : ℕ) (A : ι → ι → ℕ) : Prop where
  card : Fintype.card ι = 4 * m + 7
  row : ∀ i, ∑ j, A i j = 3 * m + 7
  col : ∀ j, ∑ i, A i j = 3 * m + 7
  rgram : ∀ i i', ∑ j, A i j * A i' j = if i = i' then (m + 3) ^ 2 + 4 else 2 * m + 6
  cgram : ∀ j j', ∑ i, A i j * A i j' = if j = j' then (m + 3) ^ 2 + 4 else 2 * m + 6

variable {m : ℕ} {A : ι → ι → ℕ}

lemma Sol.tr (h : Sol m A) : Sol m fun i j => A j i := ⟨h.card, h.col, h.row, h.cgram, h.rgram⟩

lemma row_ip (h : Sol m A) {i i' : ι} (hne : i ≠ i') : ∑ j, A i j * A i' j = 2 * m + 6 := by
  rw [h.rgram, if_neg hne]

lemma row_sq (h : Sol m A) (i : ι) : ∑ j, A i j * A i j = (m + 3) ^ 2 + 4 := by
  rw [h.rgram, if_pos rfl]

lemma row_prod (h : Sol m A) (i : ι) {c c' : ι} (hne : c ≠ c') : A i c * A i c' ≤ 2 * m + 6 := by
  have := h.cgram c c'
  rw [if_neg hne] at this
  rw [← this]
  exact single_le_sum (f := fun i => A i c * A i c') (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- Type `X = (m+2, 2², 1^{2m+1})`. -/
abbrev IsX (m : ℕ) (v : ι → ℕ) : Prop :=
  (∀ c, v c ≤ 2 ∨ v c = m + 2) ∧ cnt v (m + 2) = 1 ∧ cnt v 2 = 2 ∧ cnt v 1 = 2 * m + 1
/-- Type `Y = (m+1, 2^{m+3})`. -/
abbrev IsY (m : ℕ) (v : ι → ℕ) : Prop :=
  (∀ c, v c ≤ 2 ∨ v c = m + 1) ∧ cnt v (m + 1) = 1 ∧ cnt v 2 = m + 3 ∧ cnt v 1 = 0

/-- **Lemma `l:types3`** (row types) for one row. -/
theorem types (hm : 12 ≤ m) (v : ι → ℕ) (hc2 : 2 ≤ Fintype.card ι)
    (hs : ∑ c, v c = 3 * m + 7) (hq : ∑ c, v c * v c = (m + 3) ^ 2 + 4)
    (hp : ∀ c c', c ≠ c' → v c * v c' ≤ 2 * m + 6) : IsX m v ∨ IsY m v := by
  have hne : (univ : Finset ι).Nonempty := by rw [← card_pos, card_univ]; omega
  obtain ⟨c0, -, hmax⟩ := univ.exists_max_image v hne
  have hne' : (univ.erase c0).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ _), card_univ]; omega
  obtain ⟨c1, hc1, hmax1⟩ := (univ.erase c0).exists_max_image v hne'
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
    have hq' : ∑ d ∈ univ.erase c0, v d * v d = 2 * m + 9 := by nlinarith
    left
    exact ⟨hv, hcM, by omega, by omega⟩
  · obtain ⟨hv, hcM, hs1, hs2⟩ := small_rest v c0 (by omega) (hr (by omega))
    rw [hM] at hv hcM hs hq
    have hq' : ∑ d ∈ univ.erase c0, v d * v d = 4 * m + 12 := by nlinarith
    right
    exact ⟨hv, hcM, by omega, by omega⟩
  · exfalso
    have hsq : ∑ d ∈ univ.erase c0, v d * v d ≤ v c1 * ∑ d ∈ univ.erase c0, v d := by
      rw [mul_sum]
      exact sum_le_sum fun d hd => Nat.mul_le_mul_right _ (hmax1 d hd)
    have hcl : v c1 * v c0 ≤ 2 * m + 6 := hp c1 c0 (ne_of_mem_erase hc1)
    have ha := arith_nat m (v c0) (v c1) hm (hmax c1 (mem_univ _)) hM hcl
    have e : v c1 * (v c0 + ∑ d ∈ univ.erase c0, v d) = v c1 * (3 * m + 7) := by rw [hs]
    nlinarith

lemma rowType (hm : 12 ≤ m) (h : Sol m A) (i : ι) : IsX m (A i) ∨ IsY m (A i) :=
  types hm (A i) (by rw [h.card]; omega) (h.row i) (row_sq h i) fun _ _ hne => row_prod h i hne

/-! ## Normal form -/

lemma Sol.perm (h : Sol m A) (π : ι ≃ ι) : Sol m fun i j => A i (π j) := by
  refine ⟨h.card, fun i => ?_, fun j => h.col (π j), fun i i' => ?_, fun j j' => ?_⟩
  · rw [Equiv.sum_comp π (fun j => A i j)]; exact h.row i
  · rw [Equiv.sum_comp π (fun j => A i j * A i' j)]; exact h.rgram i i'
  · rw [h.cgram (π j) (π j')]; simp only [π.injective.eq_iff]

lemma cnt_comp (v : ι → ℕ) (π : ι ≃ ι) (k : ℕ) : cnt (fun c => v (π c)) k = cnt v k := by
  rw [cnt_eq, cnt_eq]; exact Equiv.sum_comp π (fun c => if v c = k then 1 else 0)

lemma IsX.comp {v : ι → ℕ} (hX : IsX m v) (π : ι ≃ ι) : IsX m fun c => v (π c) :=
  ⟨fun c => hX.1 (π c), by rw [cnt_comp]; exact hX.2.1, by rw [cnt_comp]; exact hX.2.2.1,
    by rw [cnt_comp]; exact hX.2.2.2⟩

lemma IsY.comp {v : ι → ℕ} (hY : IsY m v) (π : ι ≃ ι) : IsY m fun c => v (π c) :=
  ⟨fun c => hY.1 (π c), by rw [cnt_comp]; exact hY.2.1, by rw [cnt_comp]; exact hY.2.2.1,
    by rw [cnt_comp]; exact hY.2.2.2⟩

/-- **Normal form.** A column permutation `π` putting the entry `m + 2` or `m + 1` of row `i` in
column `π i`. -/
theorem exists_nf (hm : 2 ≤ m) (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i))
    (colT : ∀ c, IsX m (fun i => A i c) ∨ IsY m (fun i => A i c)) :
    ∃ π : ι ≃ ι, ∀ i, m + 1 ≤ A i (π i) := by
  have hb : ∀ i, ∃ c, m + 1 ≤ A i c := fun i => by
    rcases rowT i with hX | hY
    · obtain ⟨c, hc⟩ := exists_of_cnt (by rw [hX.2.1]; norm_num : 0 < cnt (A i) (m + 2))
      exact ⟨c, by rw [hc]; omega⟩
    · obtain ⟨c, hc⟩ := exists_of_cnt (by rw [hY.2.1]; norm_num : 0 < cnt (A i) (m + 1))
      exact ⟨c, by rw [hc]⟩
  choose f hf using hb
  have hinj : Function.Injective f := by
    intro i i' hii
    have h1 := hf i
    have h2 := hf i'
    rw [hii] at h1
    rcases colT (f i') with hX | hY
    · have a1 : A i (f i') = m + 2 := by
        rcases hX.1 i with h' | h' <;> simp only at h' <;> omega
      have a2 : A i' (f i') = m + 2 := by
        rcases hX.1 i' with h' | h' <;> simp only at h' <;> omega
      exact uniq (v := fun j => A j (f i')) (le_of_eq hX.2.1) a1 a2
    · have a1 : A i (f i') = m + 1 := by
        rcases hY.1 i with h' | h' <;> simp only at h' <;> omega
      have a2 : A i' (f i') = m + 1 := by
        rcases hY.1 i' with h' | h' <;> simp only at h' <;> omega
      exact uniq (v := fun j => A j (f i')) (le_of_eq hY.2.1) a1 a2
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

/-! ## Facts in normal form

From now on the entry `m + 1` or `m + 2` of row `i` is `A i i` (`hd`). Index `i` is an `X` index if
`A i i = m + 2`, a `Y` index if `A i i = m + 1`. -/

lemma diag_cases (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i)) (hd : ∀ i, m + 1 ≤ A i i) (hm : 2 ≤ m)
    (i : ι) : A i i = m + 1 ∨ A i i = m + 2 := by
  have := hd i
  rcases rowT i with hX | hY
  · rcases hX.1 i with h' | h' <;> omega
  · rcases hY.1 i with h' | h' <;> omega

lemma off_le (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i)) (hd : ∀ i, m + 1 ≤ A i i) (hm : 2 ≤ m)
    {i j : ι} (hij : i ≠ j) : A i j ≤ 2 := by
  have hi := hd i
  rcases rowT i with hX | hY
  · rcases hX.1 j with h' | h'
    · exact h'
    · rcases hX.1 i with h'' | h''
      · omega
      · exact absurd (uniq (le_of_eq hX.2.1) h'' h') hij
  · rcases hY.1 j with h' | h'
    · exact h'
    · rcases hY.1 i with h'' | h''
      · omega
      · exact absurd (uniq (le_of_eq hY.2.1) h'' h') hij

lemma rowX (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i)) (hm : 1 ≤ m) {i : ι} (hi : A i i = m + 2) :
    IsX m (A i) := by
  rcases rowT i with hX | hY
  · exact hX
  · rcases hY.1 i with h' | h' <;> omega

lemma rowY (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i)) (hm : 2 ≤ m) {i : ι} (hi : A i i = m + 1) :
    IsY m (A i) := by
  rcases rowT i with hX | hY
  · rcases hX.1 i with h' | h' <;> omega
  · exact hY

lemma colY (colT : ∀ c, IsX m (fun i => A i c) ∨ IsY m (fun i => A i c)) (hm : 2 ≤ m) {i : ι}
    (hi : A i i = m + 1) : IsY m (fun j => A j i) := by
  rcases colT i with hX | hY
  · rcases hX.1 i with h' | h' <;> simp only at h' <;> omega
  · exact hY

lemma one_X (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i))
    (colT : ∀ c, IsX m (fun i => A i c) ∨ IsY m (fun i => A i c)) (hd : ∀ i, m + 1 ≤ A i i)
    (hm : 2 ≤ m) {i j : ι} (h1 : A i j = 1) : A i i = m + 2 ∧ A j j = m + 2 := by
  constructor
  · rcases diag_cases rowT hd hm i with h' | h'
    · exact absurd h1 (cnt_zero (rowY rowT hm h').2.2.2 j)
    · exact h'
  · rcases diag_cases rowT hd hm j with h' | h'
    · exact absurd h1 (cnt_zero (colY colT hm h').2.2.2 i)
    · exact h'

/-- The inner product of rows `i` and `j` without the columns `i` and `j`. -/
noncomputable def po (A : ι → ι → ℕ) (i j : ι) : ℕ := ∑ l ∈ (univ.erase i).erase j, A i l * A j l

lemma ip_split (h : Sol m A) {i j : ι} (hij : i ≠ j) :
    A i i * A j i + A i j * A j j + po A i j = 2 * m + 6 := by
  have := row_ip h hij
  rw [split1 _ i, split2 _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)] at this
  unfold po
  linarith

/-- Equation `(e:ip)` for two `X` indices (Lemma `l:rel`(a)). -/
lemma XX (h : Sol m A) {u w : ι} (hu : A u u = m + 2) (hw : A w w = m + 2) (huw : u ≠ w) :
    (m + 2) * (A u w + A w u) + po A u w = 2 * m + 6 := by
  have := ip_split h huw
  rw [hu, hw] at this
  linarith

lemma G_cases (hm : 1 ≤ m) {G P : ℕ} (e : (m + 2) * G + P = 2 * m + 6) :
    (G = 0 ∧ P = 2 * m + 6) ∨ (G = 1 ∧ P = m + 4) ∨ (G = 2 ∧ P = 2) := by
  have : G ≤ 2 := by
    by_contra hc
    have := Nat.mul_le_mul_left (m + 2) (show 3 ≤ G by omega)
    linarith
  interval_cases G <;> omega

/-! ### Indicators -/

/-- `l` is a non-zero off-diagonal position of row `u`. -/
noncomputable def rI (A : ι → ι → ℕ) (u l : ι) : ℕ := if l ≠ u ∧ A u l ≠ 0 then 1 else 0
/-- `l` is a non-zero position of row `u`. -/
noncomputable def sI (A : ι → ι → ℕ) (u l : ι) : ℕ := if A u l = 0 then 0 else 1
/-- Row `u` has entry `2` in column `l`. -/
noncomputable def tI (A : ι → ι → ℕ) (u l : ι) : ℕ := if A u l = 2 then 1 else 0

noncomputable def rr (A : ι → ι → ℕ) (u w : ι) : ℕ := ∑ l, rI A u l * rI A w l
noncomputable def SS (A : ι → ι → ℕ) (u w : ι) : ℕ := ∑ l, sI A u l * sI A w l

omit [Fintype ι] in
lemma rI_le (A : ι → ι → ℕ) (u l : ι) : rI A u l ≤ 1 := by unfold rI; split_ifs <;> omega
omit [Fintype ι] in
lemma sI_le (A : ι → ι → ℕ) (u l : ι) : sI A u l ≤ 1 := by unfold sI; split_ifs <;> omega
omit [Fintype ι] in
lemma rI_eq (A : ι → ι → ℕ) {u l : ι} (hl : l ≠ u) : rI A u l = sI A u l := by
  unfold rI sI
  by_cases h0 : A u l = 0 <;> simp [h0, hl]

lemma sum_tI {u : ι} (hX : IsX m (A u)) : ∑ l, tI A u l = 2 := by
  unfold tI; rw [← cnt_eq]; exact hX.2.2.1

lemma sum_sI (hm : 1 ≤ m) {u : ι} (hX : IsX m (A u)) : ∑ l, sI A u l = 2 * m + 4 := by
  have : ∀ d, sI A u d = (if A u d = 1 then 1 else 0) + (if A u d = 2 then 1 else 0) +
      (if A u d = m + 2 then 1 else 0) := fun d => by
    unfold sI
    rcases hX.1 d with h' | h'
    · rcases (by omega : A u d = 0 ∨ A u d = 1 ∨ A u d = 2) with h'' | h'' | h'' <;>
        rw [h''] <;> split_ifs <;> omega
    · rw [h']; split_ifs <;> omega
  rw [sum_congr rfl fun d _ => this d, sum_add_distrib, sum_add_distrib, ← cnt_eq, ← cnt_eq,
    ← cnt_eq, hX.2.1, hX.2.2.1, hX.2.2.2]

lemma sum_rI (hm : 1 ≤ m) {u : ι} (hX : IsX m (A u)) (hu : A u u = m + 2) :
    ∑ l, rI A u l = 2 * m + 3 := by
  have h1 := sum_sI hm hX
  rw [split1 _ u] at h1 ⊢
  have e1 : rI A u u = 0 := by simp [rI]
  have e2 : sI A u u = 1 := by simp [sI, hu]
  rw [e1, sum_congr rfl fun l hl => rI_eq A (ne_of_mem_erase hl)]
  omega

lemma rr_le_po {u w : ι} (huw : u ≠ w) : rr A u w ≤ po A u w := by
  unfold rr po
  rw [split1 _ u, split2 _ _ (mem_erase.mpr ⟨huw.symm, mem_univ w⟩)]
  have h1 : rI A u u = 0 := by simp [rI]
  have h2 : rI A w w = 0 := by simp [rI]
  rw [h1, h2, zero_mul, mul_zero, zero_add, zero_add]
  refine sum_le_sum fun l _ => ?_
  by_cases ha : l ≠ u ∧ A u l ≠ 0
  · by_cases hb : l ≠ w ∧ A w l ≠ 0
    · simp only [rI, if_pos ha, if_pos hb, mul_one]
      exact Nat.pos_of_ne_zero (mul_ne_zero ha.2 hb.2)
    · simp only [rI, if_neg hb, mul_zero]; exact Nat.zero_le _
  · simp only [rI, if_neg ha, zero_mul]; exact Nat.zero_le _

lemma po_le_rr (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i)) (hd : ∀ i, m + 1 ≤ A i i) (hm : 2 ≤ m)
    {u w : ι} (hXu : IsX m (A u)) (hXw : IsX m (A w)) : po A u w ≤ rr A u w + 6 := by
  have hsu := sum_tI hXu
  have hsw := sum_tI hXw
  have hpt : ∀ l ∈ (univ.erase u).erase w,
      A u l * A w l ≤ rI A u l * rI A w l + 2 * tI A u l + tI A w l := by
    intro l hl
    have hlw := (mem_erase.mp hl).1
    have hlu := (mem_erase.mp (mem_erase.mp hl).2).1
    have ha := off_le rowT hd hm (Ne.symm hlu)
    have hb := off_le rowT hd hm (Ne.symm hlw)
    rcases (by omega : A u l = 0 ∨ A u l = 1 ∨ A u l = 2) with ha | ha | ha <;>
    rcases (by omega : A w l = 0 ∨ A w l = 1 ∨ A w l = 2) with hb | hb | hb <;>
    simp [rI, tI, ha, hb, hlu, hlw]
  calc po A u w ≤ ∑ l ∈ (univ.erase u).erase w,
        (rI A u l * rI A w l + 2 * tI A u l + tI A w l) := sum_le_sum hpt
    _ ≤ ∑ l, (rI A u l * rI A w l + 2 * tI A u l + tI A w l) :=
        sum_le_sum_of_subset (subset_univ _)
    _ = rr A u w + 6 := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hsu, hsw]
        unfold rr
        omega

lemma SS_le {a b : ι} : SS A a b ≤ rr A a b + 2 := by
  have hpt : ∀ l, sI A a l * sI A b l ≤
      rI A a l * rI A b l + (if l = a then 1 else 0) + (if l = b then 1 else 0) := by
    intro l
    have h1 := sI_le A a l
    have h2 := sI_le A b l
    have h3 := Nat.mul_le_mul h1 h2
    split_ifs with ha hb hb
    · omega
    · omega
    · omega
    · rw [rI_eq A ha, rI_eq A hb]
      omega
  calc SS A a b ≤ ∑ l, (rI A a l * rI A b l + (if l = a then 1 else 0) +
        (if l = b then 1 else 0)) := sum_le_sum fun l _ => hpt l
    _ = rr A a b + 2 := by
        rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
        simp [rr]

omit [Fintype ι] in
lemma ineq3 {a b c : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) : a * c + b * c ≤ a * b + c := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

omit [Fintype ι] in
lemma ineq4 {a b c : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    a + b + c ≤ a * b + a * c + b * c + 1 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

/-! ### Twins and partners

Lemmas `l:twins` and `l:famclasses` of the paper with `j = 2`, in the form needed below: for `X`
indices, `G(u, w) = A u w + A w u ∈ {0, 1, 2}`, and `u, w` are twins if `G(u, w) = 0`. -/

lemma twins_rr (hm : 12 ≤ m) (h : Sol m A) (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i))
    (hd : ∀ i, m + 1 ≤ A i i) {u w : ι} (hu : A u u = m + 2) (hw : A w w = m + 2) (huw : u ≠ w)
    (h0 : A u w = 0) (h0' : A w u = 0) : 2 * m ≤ rr A u w := by
  have e := XX h hu hw huw
  rw [h0, h0'] at e
  have := po_le_rr rowT hd (by omega) (rowX rowT (by omega) hu) (rowX rowT (by omega) hw)
    (u := u) (w := w)
  simp only [add_zero, mul_zero, zero_add] at e
  omega

/-- Lemma `l:twins`(c): if `G(u, w) = 2` and `w'` is a twin of `w`, then `G(u, w') = 2`. -/
lemma twins_c (hm : 12 ≤ m) (h : Sol m A) (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i))
    (hd : ∀ i, m + 1 ≤ A i i) {u w w' : ι}
    (hu : A u u = m + 2) (hw : A w w = m + 2) (hw' : A w' w' = m + 2)
    (huw : u ≠ w) (hww' : w ≠ w') (huw' : u ≠ w')
    (hG : A u w + A w u = 2) (h0 : A w w' = 0) (h0' : A w' w = 0) :
    A u w' + A w' u = 2 := by
  have e1 := XX h hu hw huw
  rw [hG] at e1
  have r1 := rr_le_po (A := A) huw
  have t2 := twins_rr hm h rowT hd hw hw' hww' h0 h0'
  have s3 := sum_rI (by omega) (rowX rowT (by omega) hw') hw'
  have key : rr A u w' + rr A w w' ≤ rr A u w + ∑ l, rI A w' l := by
    unfold rr
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun l _ => ineq3 (rI_le A u l) (rI_le A w l) (rI_le A w' l)
  have p2 := po_le_rr rowT hd (by omega) (rowX rowT (by omega) hu) (rowX rowT (by omega) hw')
    (u := u) (w := w')
  rcases G_cases (by omega) (XX h hu hw' huw') with ⟨-, hp⟩ | ⟨-, hp⟩ | ⟨hp, -⟩
  · omega
  · omega
  · exact hp

/-- Lemma `l:famclasses`: the `X` indices `w` with `G(u, w) = 2` are twins. -/
lemma famclasses (hm : 12 ≤ m) (h : Sol m A) (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i))
    {u w w' : ι}
    (hu : A u u = m + 2) (hw : A w w = m + 2) (hw' : A w' w' = m + 2)
    (huw : u ≠ w) (huw' : u ≠ w') (hww' : w ≠ w')
    (hG : A u w + A w u = 2) (hG' : A u w' + A w' u = 2) : A w w' + A w' w = 0 := by
  have k1 : SS A u w ≤ 4 := by
    have e := XX h hu hw huw
    rw [hG] at e
    have := SS_le (A := A) (a := u) (b := w)
    have := rr_le_po (A := A) huw
    omega
  have k2 : SS A u w' ≤ 4 := by
    have e := XX h hu hw' huw'
    rw [hG'] at e
    have := SS_le (A := A) (a := u) (b := w')
    have := rr_le_po (A := A) huw'
    omega
  have key : 3 * (2 * m + 4) ≤ SS A u w + SS A u w' + SS A w w' + (4 * m + 7) := by
    have hs1 := sum_sI (by omega) (rowX rowT (by omega) hu)
    have hs2 := sum_sI (by omega) (rowX rowT (by omega) hw)
    have hs3 := sum_sI (by omega) (rowX rowT (by omega) hw')
    have hc : ∑ _l : ι, (1 : ℕ) = 4 * m + 7 := by
      rw [sum_const, card_univ, h.card, smul_eq_mul, mul_one]
    have := sum_le_sum fun l (_ : l ∈ (univ : Finset ι)) =>
      ineq4 (sI_le A u l) (sI_le A w l) (sI_le A w' l)
    simp only [sum_add_distrib, hs1, hs2, hs3, hc] at this
    unfold SS
    omega
  have k3 : SS A w w' ≤ po A w w' + 2 := by
    have := SS_le (A := A) (a := w) (b := w')
    have := rr_le_po (A := A) hww'
    omega
  rcases G_cases (by omega) (XX h hw hw' hww') with ⟨hp, -⟩ | ⟨-, hp⟩ | ⟨-, hp⟩
  · exact hp
  · omega
  · omega

/-! ### The count (Lemmas `l:famsizes`, `l:famX` with `j = 2`) -/

/-- The `X` indices. -/
noncomputable def Xs (m : ℕ) (A : ι → ι → ℕ) : Finset ι := univ.filter fun i => A i i = m + 2
/-- `q(u)`: the number of arrows from `u` to `X` indices. -/
noncomputable def qX (m : ℕ) (A : ι → ι → ℕ) (u : ι) : ℕ := ∑ w ∈ Xs m A, tI A u w
/-- `s(u) = q(u) + p(u)`, `p(u)` the number of arrows from `X` indices to `u`. -/
noncomputable def sX (m : ℕ) (A : ι → ι → ℕ) (u : ι) : ℕ := qX m A u + qX m (fun i j => A j i) u

lemma mem_Xs {i : ι} : i ∈ Xs m A ↔ A i i = m + 2 := by simp [Xs]

lemma rowsum_X (hm : 2 ≤ m) (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i))
    (colT : ∀ c, IsX m (fun i => A i c) ∨ IsY m (fun i => A i c)) (hd : ∀ i, m + 1 ≤ A i i)
    {u : ι} (hu : A u u = m + 2) :
    ∑ w ∈ (Xs m A).erase u, A u w = 2 * m + 1 + 2 * qX m A u := by
  have hX := rowX rowT (by omega) hu
  have hpt : ∀ w ∈ (Xs m A).erase u,
      A u w = (if A u w = 1 then 1 else 0) + 2 * tI A u w := by
    intro w hw
    have := off_le rowT hd hm (Ne.symm (ne_of_mem_erase hw))
    unfold tI
    rcases (by omega : A u w = 0 ∨ A u w = 1 ∨ A u w = 2) with h' | h' | h' <;> simp [h']
  rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum]
  have e1 : ∑ w ∈ (Xs m A).erase u, (if A u w = 1 then 1 else 0) = 2 * m + 1 := by
    rw [← hX.2.2.2, cnt_eq]
    refine sum_subset (subset_univ _) fun w _ hw => ?_
    rw [if_neg]
    intro h1
    apply hw
    have := one_X rowT colT hd hm h1
    refine mem_erase.mpr ⟨?_, mem_Xs.mpr this.2⟩
    rintro rfl
    omega
  have e2 : ∑ w ∈ (Xs m A).erase u, tI A u w = qX m A u := by
    unfold qX
    exact sum_erase _ (by simp only [tI, hu]; split_ifs <;> omega)
  rw [e1, e2]

lemma count_u (hm : 12 ≤ m) (h : Sol m A) (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i))
    (colT : ∀ c, IsX m (fun i => A i c) ∨ IsY m (fun i => A i c)) (hd : ∀ i, m + 1 ≤ A i i)
    {u : ι} (hu : A u u = m + 2) :
    #(((Xs m A).erase u).filter fun w => A u w + A w u = 2) + #(Xs m A) =
      #(((Xs m A).erase u).filter fun w => A u w + A w u = 0) + 4 * m + 3 + 2 * sX m A u := by
  have hG : ∀ w ∈ (Xs m A).erase u, A u w + A w u ≤ 2 := fun w hw => by
    have hw' := mem_Xs.mp (mem_of_mem_erase hw)
    rcases G_cases (by omega) (XX h hu hw' (Ne.symm (ne_of_mem_erase hw))) with
      ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  have h1 : ∑ w ∈ (Xs m A).erase u, A u w = 2 * m + 1 + 2 * qX m A u :=
    rowsum_X (by omega) rowT colT hd hu
  have h2 : ∑ w ∈ (Xs m A).erase u, A w u = 2 * m + 1 + 2 * qX m (fun i j => A j i) u :=
    rowsum_X (A := fun i j => A j i) (by omega) colT rowT hd hu
  have e1 : ∑ w ∈ (Xs m A).erase u, (A u w + A w u) =
      #(((Xs m A).erase u).filter fun w => A u w + A w u = 1) +
      2 * #(((Xs m A).erase u).filter fun w => A u w + A w u = 2) := by
    rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    have := hG w hw
    rcases (by omega : A u w + A w u = 0 ∨ A u w + A w u = 1 ∨ A u w + A w u = 2) with
      h' | h' | h' <;> simp only [h'] <;> norm_num
  have e2 : #((Xs m A).erase u) =
      #(((Xs m A).erase u).filter fun w => A u w + A w u = 0) +
      #(((Xs m A).erase u).filter fun w => A u w + A w u = 1) +
      #(((Xs m A).erase u).filter fun w => A u w + A w u = 2) := by
    rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
      card_eq_sum_ones]
    refine sum_congr rfl fun w hw => ?_
    have := hG w hw
    rcases (by omega : A u w + A w u = 0 ∨ A u w + A w u = 1 ∨ A u w + A w u = 2) with
      h' | h' | h' <;> simp only [h'] <;> norm_num
  have e3 : #((Xs m A).erase u) + 1 = #(Xs m A) := card_erase_add_one (mem_Xs.mpr hu)
  rw [sum_add_distrib, h1, h2] at e1
  unfold sX
  omega

lemma pair_card (hm : 12 ≤ m) (h : Sol m A) (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i))
    (hd : ∀ i, m + 1 ≤ A i i) {u w : ι} (hu : A u u = m + 2) (hw : A w w = m + 2) (huw : u ≠ w)
    (hG : A u w + A w u = 2) :
    #(((Xs m A).erase u).filter fun w' => A u w' + A w' u = 2) =
      #(((Xs m A).erase w).filter fun w' => A w w' + A w' w = 0) + 1 := by
  have e : ((Xs m A).erase u).filter (fun w' => A u w' + A w' u = 2) =
      insert w (((Xs m A).erase w).filter fun w' => A w w' + A w' w = 0) := by
    ext w'
    simp only [mem_filter, mem_erase, mem_insert, mem_Xs]
    constructor
    · rintro ⟨⟨hw'u, hw'⟩, hG'⟩
      by_cases hww' : w' = w
      · exact Or.inl hww'
      · exact Or.inr ⟨⟨hww', hw'⟩,
          famclasses hm h rowT hu hw hw' huw (Ne.symm hw'u) (Ne.symm hww') hG hG'⟩
    · rintro (hh | ⟨⟨hww', hw'⟩, h0⟩)
      · subst hh
        exact ⟨⟨Ne.symm huw, hw⟩, hG⟩
      · have hw'u : w' ≠ u := by
          rintro rfl
          omega
        exact ⟨⟨hw'u, hw'⟩, twins_c hm h rowT hd hu hw hw' huw (Ne.symm hww') (Ne.symm hw'u) hG
          (by omega) (by omega)⟩
  rw [e, card_insert_of_notMem]
  simp

/-- For `X` indices with `G(u, w) = 2`: `s(u) + s(w) = x - 4m - 2` (Lemma `l:famsizes`(a)). -/
lemma s_pair (hm : 12 ≤ m) (h : Sol m A) (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i))
    (colT : ∀ c, IsX m (fun i => A i c) ∨ IsY m (fun i => A i c)) (hd : ∀ i, m + 1 ≤ A i i)
    {u w : ι} (hu : A u u = m + 2) (hw : A w w = m + 2) (huw : u ≠ w)
    (hG : A u w + A w u = 2) : sX m A u + sX m A w + 4 * m + 2 = #(Xs m A) := by
  have c1 := count_u hm h rowT colT hd hu
  have c2 := count_u hm h rowT colT hd hw
  have p1 := pair_card hm h rowT hd hu hw huw hG
  have p2 := pair_card hm h rowT hd hw hu (Ne.symm huw) (by omega)
  omega

/-- **No matrix with an `X` row** (Section `s:famX` with `j = 2`, Remark `r:famX16`), in normal
form. With `s(u) + s(w) = σ = x - 4m - 2` for `G(u, w) = 2`: every arrow `u → w` between `X` indices
has `s(u) + s(w) = σ`, so `∑ s² = σ E` and `∑ s = 2E` (`E` the number of such arrows), and
`(∑ s)² ≤ x ∑ s²` gives `4E ≤ σ x`; but `E ≥ 2x - (m + 3) y` and `y ≤ 5`. -/
theorem no_X (hm : 12 ≤ m) (h : Sol m A) (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i))
    (colT : ∀ c, IsX m (fun i => A i c) ∨ IsY m (fun i => A i c)) (hd : ∀ i, m + 1 ≤ A i i)
    (hx : ∃ u, A u u = m + 2) : False := by
  have hsp : ∀ u w, A u u = m + 2 → A w w = m + 2 → u ≠ w → A u w + A w u = 2 →
      sX m A u + sX m A w + 4 * m + 2 = #(Xs m A) := fun u w hu hw huw hG =>
    s_pair hm h rowT colT hd hu hw huw hG
  obtain ⟨u0, hu0⟩ := hx
  -- `x ≥ 4m + 2`, that is `y ≤ 5`
  have hxbig : 4 * m + 2 ≤ #(Xs m A) := by
    by_cases hN : ∃ w, A w w = m + 2 ∧ u0 ≠ w ∧ A u0 w + A w u0 = 2
    · obtain ⟨w, hw, hne, hG⟩ := hN
      have := hsp u0 w hu0 hw hne hG
      omega
    · have c := count_u hm h rowT colT hd hu0
      have h0 : #(((Xs m A).erase u0).filter fun w => A u0 w + A w u0 = 2) = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro w hw hG
        exact hN ⟨w, mem_Xs.mp (mem_of_mem_erase hw), Ne.symm (ne_of_mem_erase hw), hG⟩
      omega
  -- the arrows between `X` indices
  have hEp : ∑ u ∈ Xs m A, qX m (fun i j => A j i) u = ∑ u ∈ Xs m A, qX m A u := by
    show ∑ u ∈ Xs m A, ∑ w ∈ Xs m A, tI A w u = ∑ u ∈ Xs m A, ∑ w ∈ Xs m A, tI A u w
    exact sum_comm
  have hxy : #(Xs m A) + #(univ.filter fun i => ¬ A i i = m + 2) = 4 * m + 7 := by
    rw [Xs, card_filter_add_card_filter_not, card_univ, h.card]
  -- `2x ≤ E + (m + 3) y`
  have hE2 : 2 * #(Xs m A) ≤
      ∑ u ∈ Xs m A, qX m A u + (m + 3) * #(univ.filter fun i => ¬ A i i = m + 2) := by
    have h1 : ∀ u ∈ Xs m A,
        2 = qX m A u + ∑ l ∈ univ.filter (fun i => ¬ A i i = m + 2), tI A u l := by
      intro u hu
      have := sum_tI (rowX rowT (by omega) (mem_Xs.mp hu))
      rw [← sum_filter_add_sum_filter_not univ (fun i => A i i = m + 2) (tI A u)] at this
      rw [qX, Xs]
      exact this.symm
    have h2 : ∀ l ∈ univ.filter (fun i => ¬ A i i = m + 2), ∑ u, tI A u l = m + 3 := by
      intro l hl
      have hl' := (mem_filter.mp hl).2
      have hY : A l l = m + 1 := (diag_cases rowT hd (by omega) l).resolve_right hl'
      unfold tI
      rw [← cnt_eq (fun u => A u l)]
      exact (colY colT (by omega) hY).2.2.1
    calc 2 * #(Xs m A) = ∑ _u ∈ Xs m A, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ u ∈ Xs m A, (qX m A u + ∑ l ∈ univ.filter (fun i => ¬ A i i = m + 2), tI A u l) :=
          sum_congr rfl h1
      _ = ∑ u ∈ Xs m A, qX m A u +
          ∑ l ∈ univ.filter (fun i => ¬ A i i = m + 2), ∑ u ∈ Xs m A, tI A u l := by
          rw [sum_add_distrib, sum_comm]
      _ ≤ ∑ u ∈ Xs m A, qX m A u +
          ∑ l ∈ univ.filter (fun i => ¬ A i i = m + 2), ∑ u, tI A u l :=
          Nat.add_le_add_left (sum_le_sum fun l _ => sum_le_sum_of_subset (subset_univ _)) _
      _ = ∑ u ∈ Xs m A, qX m A u + (m + 3) * #(univ.filter fun i => ¬ A i i = m + 2) := by
          rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  -- `∑ s² = σ E`
  have hsq : ∑ u ∈ Xs m A, sX m A u * sX m A u =
      (#(Xs m A) - (4 * m + 2)) * ∑ u ∈ Xs m A, qX m A u := by
    have hpt : ∀ u ∈ Xs m A, ∀ w ∈ Xs m A,
        tI A u w * (sX m A u + sX m A w) = tI A u w * (#(Xs m A) - (4 * m + 2)) := by
      intro u hu w hw
      by_cases h2 : A u w = 2
      · have hu' := mem_Xs.mp hu
        have hw' := mem_Xs.mp hw
        have huw : u ≠ w := by
          rintro rfl
          omega
        have hG : A u w + A w u = 2 := by
          rcases G_cases (by omega) (XX h hu' hw' huw) with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
        have := hsp u w hu' hw' huw hG
        congr 1
        omega
      · simp [tI, h2]
    have hA : ∀ u, ∑ w ∈ Xs m A, tI A u w * sX m A u = sX m A u * qX m A u := fun u => by
      rw [← sum_mul, mul_comm]
      rfl
    have hB : ∑ u ∈ Xs m A, ∑ w ∈ Xs m A, tI A u w * sX m A w =
        ∑ w ∈ Xs m A, sX m A w * qX m (fun i j => A j i) w := by
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_mul, mul_comm]
      rfl
    calc ∑ u ∈ Xs m A, sX m A u * sX m A u
        = ∑ u ∈ Xs m A, (sX m A u * qX m A u + sX m A u * qX m (fun i j => A j i) u) := by
          refine sum_congr rfl fun u _ => ?_
          rw [← mul_add]
          rfl
      _ = ∑ u ∈ Xs m A, ∑ w ∈ Xs m A, tI A u w * (sX m A u + sX m A w) := by
          simp only [mul_add, sum_add_distrib, hA, hB]
      _ = ∑ u ∈ Xs m A, ∑ w ∈ Xs m A, tI A u w * (#(Xs m A) - (4 * m + 2)) :=
          sum_congr rfl fun u hu => sum_congr rfl fun w hw => hpt u hu w hw
      _ = (#(Xs m A) - (4 * m + 2)) * ∑ u ∈ Xs m A, qX m A u := by
          rw [mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [qX, ← sum_mul, mul_comm]
  -- `∑ s = 2E`
  have hsum : ∑ u ∈ Xs m A, sX m A u = 2 * ∑ u ∈ Xs m A, qX m A u := by
    unfold sX
    rw [sum_add_distrib, hEp]
    ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := Xs m A) (f := sX m A)
  simp only [sq] at hcs
  rw [hsum, hsq] at hcs
  -- arithmetic
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ u ∈ Xs m A, qX m A u := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = #(univ.filter fun i => ¬ A i i = m + 2) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = #(Xs m A) := ⟨_, rfl⟩
  rw [← hE, ← hx] at hcs
  rw [← hE, ← hx, ← hy] at hE2
  rw [← hx, ← hy] at hxy
  rw [← hx] at hxbig
  obtain ⟨σ, rfl⟩ : ∃ σ, x = σ + (4 * m + 2) := ⟨x - (4 * m + 2), by omega⟩
  rw [Nat.add_sub_cancel] at hcs
  have hσ : σ ≤ 5 := by omega
  have hEpos : 0 < E := by
    have : (m + 3) * y ≤ (m + 3) * 5 := Nat.mul_le_mul_left _ (by omega)
    omega
  have h4 : 4 * E ≤ (σ + (4 * m + 2)) * σ := by
    have : 4 * E * E ≤ (σ + (4 * m + 2)) * σ * E := by nlinarith [hcs]
    exact Nat.le_of_mul_le_mul_right this hEpos
  have hy5 : y = 5 - σ := by omega
  interval_cases σ <;> norm_num at hy5 <;> subst hy5 <;> omega

/-! ## All rows of type `Y`, `m` even (Lemma `l:allY`) -/

/-- Off the diagonal, a `Y` row has entries `0` and `2` only. -/
lemma Y_off (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i)) (hd : ∀ i, m + 1 ≤ A i i) (hm : 2 ≤ m)
    {w l : ι} (hw : A w w = m + 1) (hl : w ≠ l) : A w l = 0 ∨ A w l = 2 := by
  have h1 := off_le rowT hd hm hl
  have h2 := cnt_zero (rowY rowT hm hw).2.2.2 l
  omega

/-- If all indices are `Y` indices and `m` is even, every two indices are joined by exactly one
arrow, so the row and column sums `2m + 6` off the diagonal would add up to `2(4m + 6)`. -/
theorem no_allY_even (hm : 2 ≤ m) (h : Sol m A) (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i))
    (hd : ∀ i, m + 1 ≤ A i i) (hall : ∀ i, A i i = m + 1) (heven : Even m) : False := by
  have hne : (univ : Finset ι).Nonempty := by rw [← card_pos, card_univ, h.card]; omega
  obtain ⟨w, -⟩ := hne
  have hpair : ∀ w', w ≠ w' → A w w' + A w' w = 2 := by
    intro w' hne
    have e := ip_split h hne
    rw [hall w, hall w'] at e
    have h4 : 4 ∣ po A w w' := by
      refine dvd_sum fun l hl => ?_
      have hlw' := (mem_erase.mp hl).1
      have hlw := (mem_erase.mp (mem_erase.mp hl).2).1
      rcases Y_off rowT hd hm (hall w) (Ne.symm hlw) with h1 | h1 <;>
      rcases Y_off rowT hd hm (hall w') (Ne.symm hlw') with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
    obtain ⟨k, hk⟩ := heven
    rcases Y_off rowT hd hm (hall w) hne with h1 | h1 <;>
    rcases Y_off rowT hd hm (hall w') (Ne.symm hne) with h2 | h2 <;>
    rw [h1, h2] at e ⊢ <;> omega
  have hs : ∑ w' ∈ univ.erase w, (A w w' + A w' w) = 2 * (4 * m + 6) := by
    rw [sum_congr rfl fun w' hw' => hpair w' (ne_of_mem_erase hw').symm, sum_const,
      card_erase_of_mem (mem_univ _), card_univ, h.card, smul_eq_mul]
    omega
  have hr := h.row w
  have hc := h.col w
  rw [split1 _ w, hall w] at hr hc
  rw [sum_add_distrib] at hs
  omega

/-! ## The orbit matrix -/

/-- **Proposition `p:three`** (formalised part). Let `m ≥ 12`. There is no `(4m+7) × (4m+7)` matrix
with row and column sums `3m + 7` and `A Aᵀ = Aᵀ A = ((m+2)² + 3) I + (2m + 6) J` that has a row of
type `X`; if `m` is even, there is none at all. -/
theorem no_matrix (hm : 12 ≤ m) (h : Sol m A) (hY : Even m ∨ ((∀ i, IsY m (A i)) → False)) :
    False := by
  have rowT : ∀ i, IsX m (A i) ∨ IsY m (A i) := rowType hm h
  have colT : ∀ c, IsX m (fun i => A i c) ∨ IsY m (fun i => A i c) := rowType hm h.tr
  obtain ⟨π, hπ⟩ := exists_nf (by omega) rowT colT
  have hB := h.perm π
  have rowTB : ∀ i, IsX m (fun j => A i (π j)) ∨ IsY m (fun j => A i (π j)) := fun i => by
    rcases rowT i with hX | hY'
    · exact Or.inl (hX.comp π)
    · exact Or.inr (hY'.comp π)
  have colTB : ∀ c, IsX m (fun i => A i (π c)) ∨ IsY m (fun i => A i (π c)) := fun c => colT (π c)
  by_cases hx : ∃ u, A u (π u) = m + 2
  · exact no_X (A := fun i j => A i (π j)) hm hB rowTB colTB hπ hx
  · push_neg at hx
    have hall : ∀ i, A i (π i) = m + 1 := fun i =>
      (diag_cases (A := fun i j => A i (π j)) rowTB hπ (by omega) i).resolve_right (hx i)
    rcases hY with he | hY
    · exact no_allY_even (A := fun i j => A i (π j)) (by omega) hB rowTB hπ hall he
    · refine hY fun i => ?_
      rcases rowT i with hX | hY'
      · rcases hX.1 (π i) with h' | h' <;> rw [hall i] at h' <;> omega
      · exact hY'

/-- For even `m ≥ 12` the orbit matrix does not exist. -/
theorem no_matrix_even (hm : 12 ≤ m) (he : Even m) (h : Sol m A) : False :=
  no_matrix hm h (Or.inl he)

/-! ## All rows of type `Y`, `m` odd: reduction to an oriented graph (Lemma `l:allY`) -/

/-- The oriented graph of Lemma `l:allY`: `T` is a `0/1` matrix on `8μ - 5` vertices with zero
diagonal and no two opposite arrows, all in- and out-degrees are `2μ`, and
`T Tᵀ = Tᵀ T = μ I + μ J - (μ - 1) S` with `S = T + Tᵀ`: two distinct vertices have `1` common
out-neighbour (and `1` common in-neighbour) if they are joined by an arrow, and `μ` if not. -/
structure AllYGraph (μ : ℕ) (T : ι → ι → ℕ) : Prop where
  card : Fintype.card ι + 5 = 8 * μ
  le_one : ∀ i j, T i j ≤ 1
  diag : ∀ i, T i i = 0
  asym : ∀ i j, T i j + T j i ≤ 1
  out : ∀ i, ∑ j, T i j = 2 * μ
  inn : ∀ j, ∑ i, T i j = 2 * μ
  gram : ∀ i j, i ≠ j → ∑ l, T i l * T j l = if T i j + T j i = 1 then 1 else μ
  cogram : ∀ i j, i ≠ j → ∑ l, T l i * T l j = if T i j + T j i = 1 then 1 else μ

/-- The open part of Theorem 1.6 (Section `s:allY` of the paper, Lemmas `l:spec`--`l:components`):
no oriented graph as in `AllYGraph μ` exists. The paper proves this for `μ ≥ 9`; the Lean proof
is `Three.allYGraphExcluded` in `Plane26/ThreeAllY.lean`. -/
def AllYGraphExcluded (μ : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (T : κ → κ → ℕ), AllYGraph μ T → False

/-- `T = (A - (m + 1) I) / 2` for a matrix in normal form all of whose indices are `Y` indices. -/
noncomputable def Tof (A : ι → ι → ℕ) (i j : ι) : ℕ := if i = j then 0 else A i j / 2

omit [Fintype ι] in
lemma Tof_diag (i : ι) : Tof A i i = 0 := by simp [Tof]

section allY

variable (hm : 2 ≤ m) (h : Sol m A) (rowT : ∀ i, IsX m (A i) ∨ IsY m (A i))
  (hd : ∀ i, m + 1 ≤ A i i) (hall : ∀ i, A i i = m + 1)
include hm rowT hd hall

omit h in
lemma Tof_off {i j : ι} (hij : i ≠ j) : A i j = 2 * Tof A i j ∧ Tof A i j ≤ 1 := by
  rcases Y_off rowT hd hm (hall i) hij with h' | h' <;> simp [Tof, hij, h']

include h in
lemma Tof_gram (hodd : Odd m) {i j : ι} (hij : i ≠ j) :
    Tof A i j + Tof A j i ≤ 1 ∧
    ∑ l, Tof A i l * Tof A j l = if Tof A i j + Tof A j i = 1 then 1 else (m + 3) / 2 := by
  have e := ip_split h hij
  rw [hall i, hall j] at e
  have hpo : po A i j = 4 * ∑ l, Tof A i l * Tof A j l := by
    unfold po
    rw [split1 _ i, split2 _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), Tof_diag, Tof_diag,
      zero_mul, mul_zero, zero_add, zero_add, mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hlj := (mem_erase.mp hl).1
    have hli := (mem_erase.mp (mem_erase.mp hl).2).1
    rw [(Tof_off hm rowT hd hall (Ne.symm hli)).1, (Tof_off hm rowT hd hall (Ne.symm hlj)).1]
    ring
  obtain ⟨a1, b1⟩ := Tof_off hm rowT hd hall hij
  obtain ⟨a2, b2⟩ := Tof_off hm rowT hd hall (Ne.symm hij)
  rw [hpo, a1, a2] at e
  obtain ⟨k, hk⟩ := hodd
  subst hk
  rcases (by omega : Tof A i j = 0 ∨ Tof A i j = 1) with c1 | c1 <;>
  rcases (by omega : Tof A j i = 0 ∨ Tof A j i = 1) with c2 | c2 <;>
  rw [c1, c2] at e ⊢ <;> norm_num <;> omega

lemma Tof_out (h : Sol m A) (i : ι) : ∑ j, Tof A i j = m + 3 := by
  have hr := h.row i
  rw [split1 _ i, hall i] at hr
  rw [split1 _ i, Tof_diag, zero_add]
  have : ∑ j ∈ univ.erase i, A i j = 2 * ∑ j ∈ univ.erase i, Tof A i j := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => (Tof_off hm rowT hd hall (Ne.symm (ne_of_mem_erase hj))).1
  omega

end allY

/-- **Lemma `l:allY`.** If all rows of `A` have type `Y` (`m ≥ 12`), then `m` is odd and there is an
oriented graph as in `AllYGraph ((m + 3) / 2)`. -/
theorem allY_graph (hm : 12 ≤ m) (h : Sol m A) (hY : ∀ i, IsY m (A i)) :
    Odd m ∧ ∃ T : ι → ι → ℕ, AllYGraph ((m + 3) / 2) T := by
  have rowT : ∀ i, IsX m (A i) ∨ IsY m (A i) := fun i => Or.inr (hY i)
  have colT : ∀ c, IsX m (fun i => A i c) ∨ IsY m (fun i => A i c) := rowType hm h.tr
  obtain ⟨π, hπ⟩ := exists_nf (by omega) rowT colT
  set B : ι → ι → ℕ := fun i j => A i (π j) with hBdef
  have hB : Sol m B := h.perm π
  have rowTB : ∀ i, IsX m (B i) ∨ IsY m (B i) := fun i => Or.inr ((hY i).comp π)
  have hall : ∀ i, B i i = m + 1 := fun i => by
    have := hπ i
    rcases (hY i).1 (π i) with h' | h' <;> simp only [hBdef] <;> omega
  -- the columns of `B` are the columns of `A`, of type `Y`
  have colTB : ∀ c, IsX m (fun i => B i c) ∨ IsY m (fun i => B i c) := fun c => colT (π c)
  have colY' : ∀ c, IsY m (fun i => B i c) := fun c => colY colTB (by omega) (hall c)
  have rowTB' : ∀ i, IsX m ((fun i j => B j i) i) ∨ IsY m ((fun i j => B j i) i) :=
    fun i => Or.inr (colY' i)
  have hodd : Odd m := by
    rw [← Nat.not_even_iff_odd]
    intro he
    exact no_allY_even (by omega) hB rowTB (fun i => (hall i).ge) hall he
  refine ⟨hodd, Tof B, ?_, fun i j => ?_, Tof_diag, fun i j => ?_, fun i => ?_, fun j => ?_,
    fun i j hij => ?_, fun i j hij => ?_⟩
  · obtain ⟨k, hk⟩ := hodd
    rw [hB.card]
    omega
  · by_cases hij : i = j
    · rw [hij, Tof_diag]; omega
    · exact (Tof_off (by omega) rowTB (fun i => (hall i).ge) hall hij).2
  · by_cases hij : i = j
    · rw [hij, Tof_diag]; omega
    · exact (Tof_gram (by omega) hB rowTB (fun i => (hall i).ge) hall hodd hij).1
  · obtain ⟨k, hk⟩ := hodd
    rw [Tof_out (by omega) rowTB (fun i => (hall i).ge) hall hB i]
    omega
  · obtain ⟨k, hk⟩ := hodd
    have := Tof_out (A := fun i j => B j i) (by omega) rowTB' (fun i => (hall i).ge) hall hB.tr j
    have e : ∀ i, Tof (fun i j => B j i) j i = Tof B i j := fun i => by
      unfold Tof
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij]
    simp only [e] at this
    rw [this]
    omega
  · exact (Tof_gram (by omega) hB rowTB (fun i => (hall i).ge) hall hodd hij).2
  · have := (Tof_gram (A := fun i j => B j i) (by omega) hB.tr rowTB' (fun i => (hall i).ge) hall
      hodd hij).2
    have e : ∀ i j, Tof (fun i j => B j i) i j = Tof B j i := fun i j => by
      unfold Tof
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij]
    simp only [e] at this
    rw [this, add_comm (Tof B j i)]

/-! ## Lemma `l:spec`(a) as a quadratic-form inequality

The spectral input of Section `s:allY`, without eigenvalues: for `z ⊥ 1`,
`zᵀ S z ≤ θ ‖z‖²` with `θ = 2√q - 2μ + 2 = 1 + ε`, `q = μ² - μ + 1`. Proof: for `M = (μ - 1) I + T`,
`Mᵀ M = q I + μ J`, so `‖M z‖² = q ‖z‖²`, and `zᵀ M z ≤ ‖z‖ ‖M z‖` (Cauchy–Schwarz). The bounds of
Lemma `l:spec`(b), (c) used in the paper (interlacing) follow by applying this to explicit test
vectors; `AllYGraph.two_sets` is the form used for `λ₂` (two vertex sets of equal size). -/

namespace AllYGraph

variable {μ : ℕ} {T : ι → ι → ℕ}

/-- `M = (μ - 1) I + T` over `ℝ`. -/
noncomputable def Mx (μ : ℕ) (T : ι → ι → ℕ) (a b : ι) : ℝ :=
  (if a = b then (μ : ℝ) - 1 else 0) + (T a b : ℝ)

lemma colM (hG : AllYGraph μ T) (b c : ι) :
    ∑ a, Mx μ T a b * Mx μ T a c = (if b = c then (μ : ℝ) ^ 2 - μ + 1 else 0) + μ := by
  have e : ∀ a, Mx μ T a b * Mx μ T a c =
      (if a = b then (μ : ℝ) - 1 else 0) * (if a = c then (μ : ℝ) - 1 else 0) +
      (if a = b then ((μ : ℝ) - 1) * T a c else 0) + (if a = c then ((μ : ℝ) - 1) * T a b else 0) +
      (T a b : ℝ) * T a c := fun a => by
    unfold Mx
    split_ifs <;> ring
  rw [sum_congr rfl fun a _ => e a, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_ite_eq', sum_ite_eq']
  simp only [mem_univ, if_true]
  have hT : ∑ a, (T a b : ℝ) * T a c = ((∑ a, T a b * T a c : ℕ) : ℝ) := by push_cast; rfl
  rw [hT]
  by_cases hbc : b = c
  · subst hbc
    have h1 : ∑ a, T a b * T a b = 2 * μ := by
      rw [← hG.inn b]
      exact sum_congr rfl fun a _ => by
        rcases (by have := hG.le_one a b; omega : T a b = 0 ∨ T a b = 1) with h' | h' <;>
          simp [h']
    rw [h1, hG.diag b]
    simp only [if_true, mul_zero, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat]
    have : ∑ a : ι, (if a = b then ((μ : ℝ) - 1) else 0) * (if a = b then (μ : ℝ) - 1 else 0) =
        ((μ : ℝ) - 1) * ((μ : ℝ) - 1) := by
      rw [sum_eq_single b (fun a _ hab => by simp [hab]) (fun h => absurd (mem_univ b) h)]
      simp
    rw [this]
    ring
  · have h0 : ∑ a : ι, (if a = b then ((μ : ℝ) - 1) else 0) * (if a = c then (μ : ℝ) - 1 else 0)
        = 0 := sum_eq_zero fun a _ => by
      split_ifs with h1 h2 <;> first | (exfalso; exact hbc (h1.symm.trans h2)) | simp
    rw [h0, hG.cogram b c hbc, if_neg hbc]
    have hs := hG.asym b c
    rcases (by have := hG.le_one b c; have := hG.le_one c b; omega :
        (T b c = 0 ∧ T c b = 0) ∨ (T b c = 1 ∧ T c b = 0) ∨ (T b c = 0 ∧ T c b = 1)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- **Lemma `l:spec`(a).** For `z` with `∑ z = 0`,
`∑_{a,b} z_a z_b (T_ab + T_ba) ≤ (2√(μ² - μ + 1) - 2μ + 2) ∑ z_a²`. -/
theorem quad (hG : AllYGraph μ T) (z : ι → ℝ) (hz : ∑ a, z a = 0) :
    ∑ a, ∑ b, z a * z b * ((T a b : ℝ) + T b a) ≤
      (2 * Real.sqrt ((μ : ℝ) ^ 2 - μ + 1) - 2 * μ + 2) * ∑ a, z a ^ 2 := by
  set q : ℝ := (μ : ℝ) ^ 2 - μ + 1 with hq
  have hq0 : 0 ≤ q := by nlinarith [sq_nonneg ((μ : ℝ) - 1)]
  set w : ι → ℝ := fun a => ∑ b, Mx μ T a b * z b with hw
  set Z : ℝ := ∑ a, z a ^ 2 with hZ
  have hZ0 : 0 ≤ Z := sum_nonneg fun a _ => sq_nonneg _
  -- `‖M z‖² = q ‖z‖²`
  have hMz : ∑ a, w a ^ 2 = q * Z := by
    calc ∑ a, w a ^ 2 = ∑ a, ∑ b, ∑ c, (Mx μ T a b * z b) * (Mx μ T a c * z c) := by
          refine sum_congr rfl fun a _ => ?_
          rw [sq, hw, sum_mul_sum]
      _ = ∑ b, ∑ c, z b * z c * ∑ a, Mx μ T a b * Mx μ T a c := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun b _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun c _ => sum_congr rfl fun a _ => ?_
          ring
      _ = ∑ b, ∑ c, (z b * z c * (if b = c then q else 0) + z b * z c * μ) := by
          refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
          rw [colM hG b c, mul_add]
      _ = q * Z := by
          simp only [sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
          have h2 : ∑ x, ∑ y, z x * z y * (μ : ℝ) = (∑ x, z x) * (∑ y, z y) * μ := by
            rw [sum_mul_sum, sum_mul]
            refine sum_congr rfl fun x _ => ?_
            rw [sum_mul]
          rw [h2, hz, hZ, mul_comm q, sum_mul]
          simp only [sq, zero_mul, add_zero]
  -- `zᵀ M z = (μ - 1) ‖z‖² + zᵀ T z`
  have hw' : ∀ a, w a = ((μ : ℝ) - 1) * z a + ∑ b, (T a b : ℝ) * z b := fun a => by
    simp only [hw, Mx, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  have hzw : ∑ a, z a * w a = ((μ : ℝ) - 1) * Z + ∑ a, ∑ b, z a * z b * (T a b : ℝ) := by
    simp only [hw', mul_add, sum_add_distrib, mul_sum]
    rw [hZ, mul_sum]
    congr 1
    · refine sum_congr rfl fun a _ => ?_
      ring
    · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      ring
  -- Cauchy–Schwarz
  have hcs := sum_mul_sq_le_sq_mul_sq univ z w
  rw [hMz] at hcs
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  have hs0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have hle : ∑ a, z a * w a ≤ Real.sqrt q * Z := by
    by_contra hc
    push_neg at hc
    have h1 : 0 ≤ Real.sqrt q * Z := mul_nonneg hs0 hZ0
    have h2 : (Real.sqrt q * Z) ^ 2 < (∑ a, z a * w a) ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hc) (by linarith : 0 < ∑ a, z a * w a + Real.sqrt q * Z)]
    have h3 : (Real.sqrt q * Z) ^ 2 = Z * (q * Z) := by rw [mul_pow, hsq]; ring
    linarith
  -- `zᵀ S z = 2 zᵀ T z`
  have hS : ∑ a, ∑ b, z a * z b * ((T a b : ℝ) + T b a) =
      2 * ∑ a, ∑ b, z a * z b * (T a b : ℝ) := by
    have : ∑ a, ∑ b, z a * z b * (T b a : ℝ) = ∑ a, ∑ b, z a * z b * (T a b : ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      ring
    simp only [mul_add, sum_add_distrib, this]
    ring
  rw [hS]
  nlinarith

omit [Fintype ι] in
lemma ind_sum [Fintype ι] (U V : Finset ι) (f : ι → ι → ℝ) :
    ∑ a, ∑ b, (if a ∈ U then (1 : ℝ) else 0) * (if b ∈ V then 1 else 0) * f a b =
      ∑ a ∈ U, ∑ b ∈ V, f a b := by
  have e : ∀ a, ∑ b, (if a ∈ U then (1 : ℝ) else 0) * (if b ∈ V then 1 else 0) * f a b =
      if a ∈ U then ∑ b ∈ V, f a b else 0 := fun a => by
    by_cases ha : a ∈ U
    · simp only [ha, if_true, one_mul, ite_mul, zero_mul]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    · simp [ha]
  rw [sum_congr rfl fun a _ => e a, ← sum_filter, filter_mem_eq_inter, univ_inter]

/-- The form of Lemma `l:spec`(b) used in the paper (two induced paths with three vertices, the
double star): for disjoint vertex sets `X`, `Y` of equal size, with `e(U, V) = ∑_{a ∈ U, b ∈ V} S_ab`,
`e(X, X) + e(Y, Y) - 2 e(X, Y) ≤ 2 θ |X|`, `θ = 2√(μ² - μ + 1) - 2μ + 2`. -/
theorem two_sets (hG : AllYGraph μ T) (X Y : Finset ι) (hXY : Disjoint X Y) (hc : #X = #Y) :
    ∑ a ∈ X, ∑ b ∈ X, ((T a b : ℝ) + T b a) + ∑ a ∈ Y, ∑ b ∈ Y, ((T a b : ℝ) + T b a) -
      2 * ∑ a ∈ X, ∑ b ∈ Y, ((T a b : ℝ) + T b a) ≤
      2 * (2 * Real.sqrt ((μ : ℝ) ^ 2 - μ + 1) - 2 * μ + 2) * #X := by
  set z : ι → ℝ := fun a => (if a ∈ X then 1 else 0) - (if a ∈ Y then 1 else 0) with hzdef
  have hz : ∑ a, z a = 0 := by
    simp only [hzdef, sum_sub_distrib, sum_boole, filter_mem_eq_inter, univ_inter, hc, sub_self]
  have hz2 : ∑ a, z a ^ 2 = 2 * #X := by
    have : ∀ a, z a ^ 2 = (if a ∈ X then 1 else 0) + (if a ∈ Y then 1 else 0) := fun a => by
      simp only [hzdef]
      by_cases hx : a ∈ X
      · have hy : a ∉ Y := Finset.disjoint_left.mp hXY hx
        simp [hx, hy]
      · by_cases hy : a ∈ Y <;> simp [hx, hy]
    simp only [this, sum_add_distrib, sum_boole, filter_mem_eq_inter, univ_inter, hc]
    ring
  have hq := quad hG z hz
  rw [hz2] at hq
  have hsym : ∑ a ∈ Y, ∑ b ∈ X, ((T a b : ℝ) + T b a) =
      ∑ a ∈ X, ∑ b ∈ Y, ((T a b : ℝ) + T b a) := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  have hexp : ∑ a, ∑ b, z a * z b * ((T a b : ℝ) + T b a) =
      ∑ a ∈ X, ∑ b ∈ X, ((T a b : ℝ) + T b a) + ∑ a ∈ Y, ∑ b ∈ Y, ((T a b : ℝ) + T b a) -
      ∑ a ∈ X, ∑ b ∈ Y, ((T a b : ℝ) + T b a) - ∑ a ∈ Y, ∑ b ∈ X, ((T a b : ℝ) + T b a) := by
    have i1 := ind_sum X X (fun a b => (T a b : ℝ) + T b a)
    have i2 := ind_sum Y Y (fun a b => (T a b : ℝ) + T b a)
    have i3 := ind_sum X Y (fun a b => (T a b : ℝ) + T b a)
    have i4 := ind_sum Y X (fun a b => (T a b : ℝ) + T b a)
    rw [← i1, ← i2, ← i3, ← i4, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [hzdef]
    ring
  rw [hexp, hsym] at hq
  linarith

end AllYGraph

end Three

/-! ## Theorem 1.6 -/

/-- **Theorem 1.6**, with the spectral part as a hypothesis. Let `m ≥ 12`, `n = (m + 2)² + 3`, and
let `p = n - m` be prime. Assume `Three.AllYGraphExcluded μ` for all `μ ≥ 9` (Lemmas
`l:spec`--`l:components` of the paper, proved in `Plane26/ThreeAllY.lean`; see `Three.no_collineation`
there for the version without this hypothesis). Then a projective plane of order `n` has no
collineation `σ` of order `p` (`σ ^ p = 1`, `σ ≠ 1`) that fixes a subplane of order `m` pointwise.
The hypothesis is used only for odd `m` and an orbit matrix all of whose rows have type `Y`. -/
theorem Three.no_collineation_of {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}
    (hAllY : ∀ μ, 9 ≤ μ → Three.AllYGraphExcluded μ)
    (pl : ProjectivePlane P L n) (σ : Collineation pl) (m p : ℕ) [Fact p.Prime] (hm : 12 ≤ m)
    (hn : n = (m + 2) ^ 2 + 3) (hp : p = n - m) (hσ : σ.toP ^ p = 1) (hσ1 : σ.toP ≠ 1)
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
  have hsol : Three.Sol m A := ⟨?_, fun k => ?_, fun l => ?_, fun k k' => ?_, fun l l' => ?_⟩
  · refine Three.no_matrix hm hsol (Or.inr fun hY => ?_)
    obtain ⟨hodd, T, hT⟩ := Three.allY_graph hm hsol hY
    -- `m = 13` would give `p = 215 = 5 · 43`
    have h13 : m ≠ 13 := by
      rintro rfl
      have hpr : p.Prime := Fact.out
      rw [show p = 215 by omega] at hpr
      norm_num at hpr
    have h15 : 15 ≤ m := by
      obtain ⟨k, hk⟩ := hodd
      omega
    exact hAllY _ (by omega) _ T hT
  · rw [Fintype.card_fin]; omega
  · rw [hrow]; omega
  · rw [hcol]; omega
  · rw [hgram]; split_ifs <;> omega
  · rw [hgram']; split_ifs <;> omega

/-- **Theorem 1.6 for even `m`.** Let `m ≥ 12` be even, `n = (m + 2)² + 3`, and let `p = n - m` be
prime. A projective plane of order `n` has no collineation `σ` of order `p` (`σ ^ p = 1`, `σ ≠ 1`)
that fixes a subplane of order `m` pointwise. -/
theorem Three.no_collineation_even {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}
    (pl : ProjectivePlane P L n) (σ : Collineation pl) (m p : ℕ) [Fact p.Prime] (hm : 12 ≤ m)
    (he : Even m) (hn : n = (m + 2) ^ 2 + 3) (hp : p = n - m) (hσ : σ.toP ^ p = 1)
    (hσ1 : σ.toP ≠ 1) (S : Finset P) (T : Finset L) (hS : BandPlane.IsSubplane pl S T m)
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
  refine Three.no_matrix_even hm he (A := A) ⟨?_, fun k => ?_, fun l => ?_, fun k k' => ?_,
    fun l l' => ?_⟩
  · rw [Fintype.card_fin]; omega
  · rw [hrow]; omega
  · rw [hcol]; omega
  · rw [hgram]; split_ifs <;> omega
  · rw [hgram']; split_ifs <;> omega

end Plane26

#print axioms Plane26.Three.no_X
#print axioms Plane26.Three.no_matrix
#print axioms Plane26.Three.allY_graph
#print axioms Plane26.Three.AllYGraph.quad
#print axioms Plane26.Three.AllYGraph.two_sets
#print axioms Plane26.Three.no_collineation_of
#print axioms Plane26.Three.no_collineation_even
