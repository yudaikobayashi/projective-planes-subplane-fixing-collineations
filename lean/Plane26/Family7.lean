import Plane26.ThreeAllY

/-!
# Theorem 1.7: `n = (m + 2)² + k`, `k = 2j - 1 ≥ 5` odd, `m ≥ max {15, (5k + 3)/2}`

Section 6 of the paper. With `k = 2j - 1` the orbit matrix `A` of `BandPlane.orbit_matrix` is a
`v × v` matrix, `v = 4m + 3 + 2j`, with row and column sums `K = 3m + 3 + 2j` and
`A Aᵀ = Aᵀ A = n I + λ J`, `λ = 2m + 2 + 2j`, `n + λ = m² + 6m + 5 + 4j` (`Family7.Sol`).
Throughout, `Rng j m` stands for `3 ≤ j`, `15 ≤ m`, `5j ≤ m + 1` (that is `m ≥ max {15, 5j - 1}`).

1. **Row types** (`types`, Lemma `l:famtypes`): every row and column has type
   `X = (m+2, 2^j, 1^{2m+1})` or `Y = (m+1, 2^{m+1+j})`. As in `Three.types`, by one inequality in
   the two largest entries (`arith7`): `j = 3`, `15 ≤ m ≤ 18` by cases (the paper uses a computer
   enumeration here), otherwise from `Three.arith_gen`.
2. **Normal form** (`exists_nf`), as in `Three.lean`.
3. **At least one `X` row** (`no_X`, Lemmas `l:famrel`--`l:famX`): `twins_c` (Lemma
   `l:twins`(c)), `famclasses` (Lemma `l:famclasses`), `count_u`, `pair_card`, `s_pair` (Lemma
   `l:famsizes`); the final count is that of `Three.no_X`: `s(u) + s(w) = x - 4m - 2` for every
   arrow `u → w` between `X` indices, so `∑ s² = (x - 4m - 2) E`, `∑ s = 2E`, Cauchy–Schwarz, and
   `E ≥ jx - (m + 1 + j) y`.
4. **All rows `Y`**: impossible for odd `j` (`no_allY_oddj`) and for even `j` and even `m`
   (`no_allY_even`); for even `j` and odd `m` it gives an oriented graph as in
   `AllYGraphH μ h`, `μ = (m + 1 + j)/2`, `h = j/2` (`allY_graph`, Lemma `l:famallY`).

Main results:
* `Family7.no_matrix`: no orbit matrix with an `X` row; none at all unless `j` is even and `m` odd.
* `Family7.no_collineation_of`: Theorem 1.7 assuming `AllYGraphHExcluded μ h` on the range of
  Lemma `l:famrange` (proved in `Plane26/Family7AllY.lean`, which gives `Family7.no_collineation`).
-/

open Finset
open scoped Classical

namespace Plane26

namespace Family7

open Family (cnt cnt_eq exists_of_cnt cnt_zero uniq split1 split2 cnt_split small_rest)
open Three (po rI sI tI rr SS rI_le sI_le rI_eq rr_le_po ineq3 ineq4 cnt_comp)

/-- The range of Theorem 1.7: `j ≥ 3`, `m ≥ 15`, `m ≥ 5j - 1`. -/
structure Rng (j m : ℕ) : Prop where
  hj : 3 ≤ j
  hm : 15 ≤ m
  hjm : 5 * j ≤ m + 1

/-! ## Arithmetic for the row types -/

/-- A row with largest entry `M ≤ m` and second largest entry `c` has sum of squares less than
`n + λ = m² + 6m + 5 + 4j`. -/
lemma arith7 {j m : ℕ} (H : Rng j m) (M c : ℕ) (hcM : c ≤ M) (hMm : M ≤ m)
    (hcl : c * M ≤ 2 * m + 2 + 2 * j) :
    M ^ 2 + c * (3 * m + 3 + 2 * j) < m ^ 2 + 6 * m + 5 + 4 * j + c * M := by
  have hj := H.hj
  have hjm := H.hjm
  have hm15 := H.hm
  by_cases hsmall : j = 3 ∧ m ≤ 18
  · obtain ⟨rfl, h18⟩ := hsmall
    interval_cases m <;> interval_cases M <;> interval_cases c <;> omega
  · have hm19 : 19 ≤ m := by omega
    have hmr : (19 : ℝ) ≤ m := by exact_mod_cast hm19
    have hjr : 5 * (j : ℝ) ≤ m + 1 := by exact_mod_cast hjm
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have hj3r : (3 : ℝ) ≤ j := by exact_mod_cast hj
    have ht : (0 : ℝ) ≤ m - 19 := by linarith
    set l : ℝ := 2 * m + 2 + 2 * j with hl
    set K : ℝ := 3 * m + 3 + 2 * j with hK
    set T : ℝ := (m : ℝ) ^ 2 + 6 * m + 5 + 4 * j with hT
    have hl1 : l ≤ 12 / 5 * ((m : ℝ) + 1) := by rw [hl]; linarith
    have hK1 : K ≤ 17 / 5 * ((m : ℝ) + 1) := by rw [hK]; linarith
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    have hl0 : 0 ≤ l := by rw [hl]; positivity
    have hT1 : ((m : ℝ) + 3) ^ 2 ≤ T := by rw [hT]; nlinarith
    have hpoly : l * K ^ 2 < T ^ 2 := by
      have a1 : K ^ 2 ≤ (17 / 5 * ((m : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ hK0 hK1 2
      have a2 : l * K ^ 2 ≤ 12 / 5 * ((m : ℝ) + 1) * (17 / 5 * ((m : ℝ) + 1)) ^ 2 :=
        mul_le_mul hl1 a1 (sq_nonneg _) (by positivity)
      have a3 : (((m : ℝ) + 3) ^ 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hT1 2
      have e : 125 * (((m : ℝ) + 3) ^ 2) ^ 2 -
          125 * (12 / 5 * ((m : ℝ) + 1) * (17 / 5 * ((m : ℝ) + 1)) ^ 2) =
          125 * (m - 19) ^ 4 + 7532 * (m - 19) ^ 3 + 154920 * (m - 19) ^ 2 +
            1162400 * (m - 19) + 1538000 := by ring
      have : 0 < 125 * (m - 19) ^ 4 + 7532 * (m - 19) ^ 3 + 154920 * (m - 19) ^ 2 +
          1162400 * ((m : ℝ) - 19) + 1538000 := by positivity
      nlinarith
    have hhm : 0 < (m : ℝ) * (T + l) - m ^ 3 - l * K := by
      rw [hT, hl, hK]
      have e : (m : ℝ) * ((m : ℝ) ^ 2 + 6 * m + 5 + 4 * j + (2 * m + 2 + 2 * j)) - m ^ 3 -
          (2 * m + 2 + 2 * j) * (3 * m + 3 + 2 * j) =
          2 * m ^ 2 - 5 * m - 4 * j * m - 6 - 10 * j - 4 * j ^ 2 := by ring
      rw [e]
      have h1 : 0 ≤ ((m + 1) / 5 - (j : ℝ)) * (4 * m + 10 + 4 * j + 4 * ((m + 1) / 5)) :=
        mul_nonneg (by linarith) (by positivity)
      nlinarith
    have h := Three.arith_gen (m : ℝ) M c l K T (by rw [hl]; positivity) (by rw [hK]; linarith)
      (by positivity) (by exact_mod_cast hcM) (by exact_mod_cast hMm)
      (by rw [hl]; exact_mod_cast hcl) (by rw [hT]; positivity) hpoly hhm
    have h' : (M : ℝ) ^ 2 + c * (3 * m + 3 + 2 * j) < m ^ 2 + 6 * m + 5 + 4 * j + c * M := by
      rw [hK, hT] at h; nlinarith
    exact_mod_cast h'

/-! ## The matrix and its row types -/

variable {ι : Type*} [Fintype ι]

/-- The orbit matrix of Lemma `l:orbit` on the curve `n = (m + 2)² + 2j - 1`. -/
structure Sol (j m : ℕ) (A : ι → ι → ℕ) : Prop where
  card : Fintype.card ι = 4 * m + 3 + 2 * j
  row : ∀ i, ∑ l, A i l = 3 * m + 3 + 2 * j
  col : ∀ l, ∑ i, A i l = 3 * m + 3 + 2 * j
  rgram : ∀ i i', ∑ l, A i l * A i' l =
    if i = i' then m ^ 2 + 6 * m + 5 + 4 * j else 2 * m + 2 + 2 * j
  cgram : ∀ l l', ∑ i, A i l * A i l' =
    if l = l' then m ^ 2 + 6 * m + 5 + 4 * j else 2 * m + 2 + 2 * j

variable {j m : ℕ} {A : ι → ι → ℕ}

lemma Sol.tr (h : Sol j m A) : Sol j m fun i l => A l i :=
  ⟨h.card, h.col, h.row, h.cgram, h.rgram⟩

lemma row_ip (h : Sol j m A) {i i' : ι} (hne : i ≠ i') :
    ∑ l, A i l * A i' l = 2 * m + 2 + 2 * j := by
  rw [h.rgram, if_neg hne]

lemma row_sq (h : Sol j m A) (i : ι) : ∑ l, A i l * A i l = m ^ 2 + 6 * m + 5 + 4 * j := by
  rw [h.rgram, if_pos rfl]

lemma row_prod (h : Sol j m A) (i : ι) {c c' : ι} (hne : c ≠ c') :
    A i c * A i c' ≤ 2 * m + 2 + 2 * j := by
  have := h.cgram c c'
  rw [if_neg hne] at this
  rw [← this]
  exact single_le_sum (f := fun i => A i c * A i c') (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- Type `X = (m+2, 2^j, 1^{2m+1})`. -/
abbrev IsX (j m : ℕ) (v : ι → ℕ) : Prop :=
  (∀ c, v c ≤ 2 ∨ v c = m + 2) ∧ cnt v (m + 2) = 1 ∧ cnt v 2 = j ∧ cnt v 1 = 2 * m + 1
/-- Type `Y = (m+1, 2^{m+1+j})`. -/
abbrev IsY (j m : ℕ) (v : ι → ℕ) : Prop :=
  (∀ c, v c ≤ 2 ∨ v c = m + 1) ∧ cnt v (m + 1) = 1 ∧ cnt v 2 = m + 1 + j ∧ cnt v 1 = 0

/-- **Lemma `l:famtypes`** (row types) for one row. -/
theorem types (H : Rng j m) (v : ι → ℕ) (hc2 : 2 ≤ Fintype.card ι)
    (hs : ∑ c, v c = 3 * m + 3 + 2 * j) (hq : ∑ c, v c * v c = m ^ 2 + 6 * m + 5 + 4 * j)
    (hp : ∀ c c', c ≠ c' → v c * v c' ≤ 2 * m + 2 + 2 * j) : IsX j m v ∨ IsY j m v := by
  have hj := H.hj
  have hjm := H.hjm
  have hm15 := H.hm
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
    have hq' : ∑ d ∈ univ.erase c0, v d * v d = 2 * m + 1 + 4 * j := by nlinarith
    left
    exact ⟨hv, hcM, by omega, by omega⟩
  · obtain ⟨hv, hcM, hs1, hs2⟩ := small_rest v c0 (by omega) (hr (by omega))
    rw [hM] at hv hcM hs hq
    have hq' : ∑ d ∈ univ.erase c0, v d * v d = 4 * m + 4 + 4 * j := by nlinarith
    right
    exact ⟨hv, hcM, by omega, by omega⟩
  · exfalso
    have hsq : ∑ d ∈ univ.erase c0, v d * v d ≤ v c1 * ∑ d ∈ univ.erase c0, v d := by
      rw [mul_sum]
      exact sum_le_sum fun d hd => Nat.mul_le_mul_right _ (hmax1 d hd)
    have hcl : v c1 * v c0 ≤ 2 * m + 2 + 2 * j := hp c1 c0 (ne_of_mem_erase hc1)
    have ha := arith7 H (v c0) (v c1) (hmax c1 (mem_univ _)) hM hcl
    have e : v c1 * (v c0 + ∑ d ∈ univ.erase c0, v d) = v c1 * (3 * m + 3 + 2 * j) := by rw [hs]
    nlinarith

lemma rowType (H : Rng j m) (h : Sol j m A) (i : ι) : IsX j m (A i) ∨ IsY j m (A i) :=
  types H (A i) (by rw [h.card]; omega) (h.row i) (row_sq h i) fun _ _ hne => row_prod h i hne

/-! ## Normal form -/

lemma Sol.perm (h : Sol j m A) (π : ι ≃ ι) : Sol j m fun i l => A i (π l) := by
  refine ⟨h.card, fun i => ?_, fun l => h.col (π l), fun i i' => ?_, fun l l' => ?_⟩
  · rw [Equiv.sum_comp π (fun l => A i l)]; exact h.row i
  · rw [Equiv.sum_comp π (fun l => A i l * A i' l)]; exact h.rgram i i'
  · rw [h.cgram (π l) (π l')]; simp only [π.injective.eq_iff]

lemma IsX.comp {v : ι → ℕ} (hX : IsX j m v) (π : ι ≃ ι) : IsX j m fun c => v (π c) :=
  ⟨fun c => hX.1 (π c), by rw [cnt_comp]; exact hX.2.1, by rw [cnt_comp]; exact hX.2.2.1,
    by rw [cnt_comp]; exact hX.2.2.2⟩

lemma IsY.comp {v : ι → ℕ} (hY : IsY j m v) (π : ι ≃ ι) : IsY j m fun c => v (π c) :=
  ⟨fun c => hY.1 (π c), by rw [cnt_comp]; exact hY.2.1, by rw [cnt_comp]; exact hY.2.2.1,
    by rw [cnt_comp]; exact hY.2.2.2⟩

/-- **Normal form.** A column permutation `π` putting the entry `m + 2` or `m + 1` of row `i` in
column `π i`. -/
theorem exists_nf (hm : 2 ≤ m) (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i))
    (colT : ∀ c, IsX j m (fun i => A i c) ∨ IsY j m (fun i => A i c)) :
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
      exact uniq (v := fun l => A l (f i')) (le_of_eq hX.2.1) a1 a2
    · have a1 : A i (f i') = m + 1 := by
        rcases hY.1 i with h' | h' <;> simp only at h' <;> omega
      have a2 : A i' (f i') = m + 1 := by
        rcases hY.1 i' with h' | h' <;> simp only at h' <;> omega
      exact uniq (v := fun l => A l (f i')) (le_of_eq hY.2.1) a1 a2
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

/-! ## Facts in normal form -/

lemma diag_cases (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i)) (hd : ∀ i, m + 1 ≤ A i i)
    (hm : 2 ≤ m) (i : ι) : A i i = m + 1 ∨ A i i = m + 2 := by
  have := hd i
  rcases rowT i with hX | hY
  · rcases hX.1 i with h' | h' <;> omega
  · rcases hY.1 i with h' | h' <;> omega

lemma off_le (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i)) (hd : ∀ i, m + 1 ≤ A i i) (hm : 2 ≤ m)
    {i l : ι} (hil : i ≠ l) : A i l ≤ 2 := by
  have hi := hd i
  rcases rowT i with hX | hY
  · rcases hX.1 l with h' | h'
    · exact h'
    · rcases hX.1 i with h'' | h''
      · omega
      · exact absurd (uniq (le_of_eq hX.2.1) h'' h') hil
  · rcases hY.1 l with h' | h'
    · exact h'
    · rcases hY.1 i with h'' | h''
      · omega
      · exact absurd (uniq (le_of_eq hY.2.1) h'' h') hil

lemma rowX (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i)) (hm : 1 ≤ m) {i : ι} (hi : A i i = m + 2) :
    IsX j m (A i) := by
  rcases rowT i with hX | hY
  · exact hX
  · rcases hY.1 i with h' | h' <;> omega

lemma rowY (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i)) (hm : 2 ≤ m) {i : ι} (hi : A i i = m + 1) :
    IsY j m (A i) := by
  rcases rowT i with hX | hY
  · rcases hX.1 i with h' | h' <;> omega
  · exact hY

lemma colY (colT : ∀ c, IsX j m (fun i => A i c) ∨ IsY j m (fun i => A i c)) (hm : 2 ≤ m) {i : ι}
    (hi : A i i = m + 1) : IsY j m (fun l => A l i) := by
  rcases colT i with hX | hY
  · rcases hX.1 i with h' | h' <;> simp only at h' <;> omega
  · exact hY

lemma one_X (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i))
    (colT : ∀ c, IsX j m (fun i => A i c) ∨ IsY j m (fun i => A i c)) (hd : ∀ i, m + 1 ≤ A i i)
    (hm : 2 ≤ m) {i l : ι} (h1 : A i l = 1) : A i i = m + 2 ∧ A l l = m + 2 := by
  constructor
  · rcases diag_cases rowT hd hm i with h' | h'
    · exact absurd h1 (cnt_zero (rowY rowT hm h').2.2.2 l)
    · exact h'
  · rcases diag_cases rowT hd hm l with h' | h'
    · exact absurd h1 (cnt_zero (colY colT hm h').2.2.2 i)
    · exact h'

lemma ip_split (h : Sol j m A) {i l : ι} (hil : i ≠ l) :
    A i i * A l i + A i l * A l l + po A i l = 2 * m + 2 + 2 * j := by
  have := row_ip h hil
  rw [split1 _ i, split2 _ _ (mem_erase.mpr ⟨hil.symm, mem_univ l⟩)] at this
  unfold po
  linarith

/-- Equation `(e:ip)` for two `X` indices (Lemma `l:famrel`(a)). -/
lemma XX (h : Sol j m A) {u w : ι} (hu : A u u = m + 2) (hw : A w w = m + 2) (huw : u ≠ w) :
    (m + 2) * (A u w + A w u) + po A u w = 2 * m + 2 + 2 * j := by
  have := ip_split h huw
  rw [hu, hw] at this
  linarith

lemma G_cases (H : Rng j m) {G P : ℕ} (e : (m + 2) * G + P = 2 * m + 2 + 2 * j) :
    (G = 0 ∧ P = 2 * m + 2 + 2 * j) ∨ (G = 1 ∧ P = m + 2 * j) ∨ (G = 2 ∧ P + 2 = 2 * j) := by
  have := H.hjm
  have : G ≤ 2 := by
    by_contra hc
    have := Nat.mul_le_mul_left (m + 2) (show 3 ≤ G by omega)
    linarith
  interval_cases G <;> omega

/-! ### Indicators -/

lemma sum_tI {u : ι} (hX : IsX j m (A u)) : ∑ l, tI A u l = j := by
  unfold tI; rw [← cnt_eq]; exact hX.2.2.1

lemma sum_sI (hm : 1 ≤ m) {u : ι} (hX : IsX j m (A u)) : ∑ l, sI A u l = 2 * m + 2 + j := by
  have : ∀ d, sI A u d = (if A u d = 1 then 1 else 0) + (if A u d = 2 then 1 else 0) +
      (if A u d = m + 2 then 1 else 0) := fun d => by
    unfold sI
    rcases hX.1 d with h' | h'
    · rcases (by omega : A u d = 0 ∨ A u d = 1 ∨ A u d = 2) with h'' | h'' | h'' <;>
        rw [h''] <;> split_ifs <;> omega
    · rw [h']; split_ifs <;> omega
  rw [sum_congr rfl fun d _ => this d, sum_add_distrib, sum_add_distrib, ← cnt_eq, ← cnt_eq,
    ← cnt_eq, hX.2.1, hX.2.2.1, hX.2.2.2]
  ring

lemma sum_rI (hm : 1 ≤ m) {u : ι} (hX : IsX j m (A u)) (hu : A u u = m + 2) :
    ∑ l, rI A u l = 2 * m + 1 + j := by
  have h1 := sum_sI hm hX
  rw [split1 _ u] at h1 ⊢
  have e1 : rI A u u = 0 := by simp [rI]
  have e2 : sI A u u = 1 := by simp [sI, hu]
  rw [e1, sum_congr rfl fun l hl => rI_eq A (ne_of_mem_erase hl)]
  omega

lemma po_le_rr (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i)) (hd : ∀ i, m + 1 ≤ A i i) (hm : 2 ≤ m)
    {u w : ι} (hXu : IsX j m (A u)) (hXw : IsX j m (A w)) : po A u w ≤ rr A u w + 3 * j := by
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
    _ = rr A u w + 3 * j := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hsu, hsw]
        unfold rr
        ring

omit [Fintype ι] in
lemma sI_le_A (A : ι → ι → ℕ) (u l : ι) : sI A u l ≤ A u l := by
  unfold sI; split_ifs <;> omega

/-- `|S(a) ∩ S(b)| ≤ |R_a ∩ R_b| + [b ∈ S(a)] + [a ∈ S(b)]`. -/
lemma SS_le' {a b : ι} : SS A a b ≤ rr A a b + sI A a b + sI A b a := by
  have hpt : ∀ l, sI A a l * sI A b l ≤
      rI A a l * rI A b l + (if l = b then sI A a b else 0) + (if l = a then sI A b a else 0) := by
    intro l
    have h1 := sI_le A a l
    have h2 := sI_le A b l
    split_ifs with hb ha ha
    · subst hb; subst ha; nlinarith
    · subst hb; nlinarith
    · subst ha; nlinarith
    · rw [rI_eq A ha, rI_eq A hb]
      omega
  calc SS A a b ≤ ∑ l, (rI A a l * rI A b l + (if l = b then sI A a b else 0) +
        (if l = a then sI A b a else 0)) := sum_le_sum fun l _ => hpt l
    _ = rr A a b + sI A a b + sI A b a := by
        rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
        simp [rr]

/-! ### Twins and partners (Lemmas `l:twins`, `l:famclasses`) -/

lemma twins_rr (H : Rng j m) (h : Sol j m A) (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i))
    (hd : ∀ i, m + 1 ≤ A i i) {u w : ι} (hu : A u u = m + 2) (hw : A w w = m + 2) (huw : u ≠ w)
    (h0 : A u w = 0) (h0' : A w u = 0) : 2 * m + 2 ≤ rr A u w + j := by
  have hm := H.hm
  have e := XX h hu hw huw
  rw [h0, h0'] at e
  have := po_le_rr rowT hd (by omega) (rowX rowT (by omega) hu) (rowX rowT (by omega) hw)
    (u := u) (w := w)
  simp only [add_zero, mul_zero, zero_add] at e
  omega

/-- Lemma `l:twins`(c): if `G(u, w) = 2` and `w'` is a twin of `w`, then `G(u, w') = 2`. -/
lemma twins_c (H : Rng j m) (h : Sol j m A) (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i))
    (hd : ∀ i, m + 1 ≤ A i i) {u w w' : ι}
    (hu : A u u = m + 2) (hw : A w w = m + 2) (hw' : A w' w' = m + 2)
    (huw : u ≠ w) (hww' : w ≠ w') (huw' : u ≠ w')
    (hG : A u w + A w u = 2) (h0 : A w w' = 0) (h0' : A w' w = 0) :
    A u w' + A w' u = 2 := by
  have hm := H.hm
  have hjm := H.hjm
  have e1 := XX h hu hw huw
  rw [hG] at e1
  have r1 := rr_le_po (A := A) huw
  have t2 := twins_rr H h rowT hd hw hw' hww' h0 h0'
  have s3 := sum_rI (by omega) (rowX rowT (by omega) hw') hw'
  have key : rr A u w' + rr A w w' ≤ rr A u w + ∑ l, rI A w' l := by
    unfold rr
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun l _ => ineq3 (rI_le A u l) (rI_le A w l) (rI_le A w' l)
  have p2 := po_le_rr rowT hd (by omega) (rowX rowT (by omega) hu) (rowX rowT (by omega) hw')
    (u := u) (w := w')
  rcases G_cases H (XX h hu hw' huw') with ⟨-, hp⟩ | ⟨-, hp⟩ | ⟨hp, -⟩
  · omega
  · omega
  · exact hp

/-- Lemma `l:famclasses`: two `X` indices `w, w'` with `G(u, w) = G(u, w') = 2` are twins. -/
lemma famclasses (H : Rng j m) (h : Sol j m A) (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i))
    {u w w' : ι}
    (hu : A u u = m + 2) (hw : A w w = m + 2) (hw' : A w' w' = m + 2)
    (huw : u ≠ w) (huw' : u ≠ w') (hww' : w ≠ w')
    (hG : A u w + A w u = 2) (hG' : A u w' + A w' u = 2) : A w w' + A w' w = 0 := by
  have hm := H.hm
  have hjm := H.hjm
  have k1 : SS A u w ≤ 2 * j := by
    have e := XX h hu hw huw
    rw [hG] at e
    have := SS_le' (A := A) (a := u) (b := w)
    have := rr_le_po (A := A) huw
    have := sI_le_A A u w
    have := sI_le_A A w u
    omega
  have k2 : SS A u w' ≤ 2 * j := by
    have e := XX h hu hw' huw'
    rw [hG'] at e
    have := SS_le' (A := A) (a := u) (b := w')
    have := rr_le_po (A := A) huw'
    have := sI_le_A A u w'
    have := sI_le_A A w' u
    omega
  have key : 3 * (2 * m + 2 + j) ≤ SS A u w + SS A u w' + SS A w w' + (4 * m + 3 + 2 * j) := by
    have hs1 := sum_sI (by omega) (rowX rowT (by omega) hu)
    have hs2 := sum_sI (by omega) (rowX rowT (by omega) hw)
    have hs3 := sum_sI (by omega) (rowX rowT (by omega) hw')
    have hc : ∑ _l : ι, (1 : ℕ) = 4 * m + 3 + 2 * j := by
      rw [sum_const, card_univ, h.card, smul_eq_mul, mul_one]
    have := sum_le_sum fun l (_ : l ∈ (univ : Finset ι)) =>
      ineq4 (sI_le A u l) (sI_le A w l) (sI_le A w' l)
    simp only [sum_add_distrib, hs1, hs2, hs3, hc] at this
    unfold SS
    omega
  have k3 : SS A w w' ≤ po A w w' + (A w w' + A w' w) := by
    have := SS_le' (A := A) (a := w) (b := w')
    have := rr_le_po (A := A) hww'
    have := sI_le_A A w w'
    have := sI_le_A A w' w
    omega
  rcases G_cases H (XX h hw hw' hww') with ⟨hp, -⟩ | ⟨hg, hp⟩ | ⟨hg, hp⟩
  · exact hp
  · omega
  · omega

/-! ### The count (Lemmas `l:famsizes`, `l:famX`) -/

/-- The `X` indices. -/
noncomputable def Xs (m : ℕ) (A : ι → ι → ℕ) : Finset ι := univ.filter fun i => A i i = m + 2
/-- `q(u)`: the number of arrows from `u` to `X` indices. -/
noncomputable def qX (m : ℕ) (A : ι → ι → ℕ) (u : ι) : ℕ := ∑ w ∈ Xs m A, tI A u w
/-- `s(u) = q(u) + p(u)`. -/
noncomputable def sX (m : ℕ) (A : ι → ι → ℕ) (u : ι) : ℕ := qX m A u + qX m (fun i l => A l i) u

lemma mem_Xs {i : ι} : i ∈ Xs m A ↔ A i i = m + 2 := by simp [Xs]

lemma rowsum_X (hm : 2 ≤ m) (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i))
    (colT : ∀ c, IsX j m (fun i => A i c) ∨ IsY j m (fun i => A i c)) (hd : ∀ i, m + 1 ≤ A i i)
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

lemma count_u (H : Rng j m) (h : Sol j m A) (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i))
    (colT : ∀ c, IsX j m (fun i => A i c) ∨ IsY j m (fun i => A i c)) (hd : ∀ i, m + 1 ≤ A i i)
    {u : ι} (hu : A u u = m + 2) :
    #(((Xs m A).erase u).filter fun w => A u w + A w u = 2) + #(Xs m A) =
      #(((Xs m A).erase u).filter fun w => A u w + A w u = 0) + 4 * m + 3 + 2 * sX m A u := by
  have hm := H.hm
  have hG : ∀ w ∈ (Xs m A).erase u, A u w + A w u ≤ 2 := fun w hw => by
    have hw' := mem_Xs.mp (mem_of_mem_erase hw)
    rcases G_cases H (XX h hu hw' (Ne.symm (ne_of_mem_erase hw))) with
      ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  have h1 : ∑ w ∈ (Xs m A).erase u, A u w = 2 * m + 1 + 2 * qX m A u :=
    rowsum_X (by omega) rowT colT hd hu
  have h2 : ∑ w ∈ (Xs m A).erase u, A w u = 2 * m + 1 + 2 * qX m (fun i l => A l i) u :=
    rowsum_X (A := fun i l => A l i) (by omega) colT rowT hd hu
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

lemma pair_card (H : Rng j m) (h : Sol j m A) (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i))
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
          famclasses H h rowT hu hw hw' huw (Ne.symm hw'u) (Ne.symm hww') hG hG'⟩
    · rintro (hh | ⟨⟨hww', hw'⟩, h0⟩)
      · subst hh
        exact ⟨⟨Ne.symm huw, hw⟩, hG⟩
      · have hw'u : w' ≠ u := by
          rintro rfl
          omega
        exact ⟨⟨hw'u, hw'⟩, twins_c H h rowT hd hu hw hw' huw (Ne.symm hww') (Ne.symm hw'u) hG
          (by omega) (by omega)⟩
  rw [e, card_insert_of_notMem]
  simp

/-- For `X` indices with `G(u, w) = 2`: `s(u) + s(w) = x - 4m - 2` (Lemma `l:famsizes`(a)). -/
lemma s_pair (H : Rng j m) (h : Sol j m A) (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i))
    (colT : ∀ c, IsX j m (fun i => A i c) ∨ IsY j m (fun i => A i c)) (hd : ∀ i, m + 1 ≤ A i i)
    {u w : ι} (hu : A u u = m + 2) (hw : A w w = m + 2) (huw : u ≠ w)
    (hG : A u w + A w u = 2) : sX m A u + sX m A w + 4 * m + 2 = #(Xs m A) := by
  have c1 := count_u H h rowT colT hd hu
  have c2 := count_u H h rowT colT hd hw
  have p1 := pair_card H h rowT hd hu hw huw hG
  have p2 := pair_card H h rowT hd hw hu (Ne.symm huw) (by omega)
  omega

/-- The final inequality of Lemma `l:famX`. -/
lemma famX_arith (H : Rng j m) {x y σ E : ℕ} (hx : x = σ + (4 * m + 2))
    (hxy : x + y = 4 * m + 3 + 2 * j) (hE : j * x ≤ E + (m + 1 + j) * y) (h4 : 4 * E ≤ x * σ) :
    False := by
  have hj := H.hj
  have hjm := H.hjm
  have hσ : σ ≤ 2 * j + 1 := by omega
  have hy : y + σ = 2 * j + 1 := by omega
  subst hx
  have h1 : 4 * (j * (σ + (4 * m + 2))) ≤ (σ + (4 * m + 2)) * σ + 4 * ((m + 1 + j) * y) := by
    nlinarith
  have hjr : (5 * j : ℤ) ≤ m + 1 := by exact_mod_cast hjm
  have hy' : (y : ℤ) = 2 * j + 1 - σ := by omega
  have h1' : 4 * ((j : ℤ) * (σ + (4 * m + 2))) ≤ (σ + (4 * m + 2)) * σ +
      4 * ((m + 1 + j) * y) := by exact_mod_cast h1
  rw [hy'] at h1'
  have hσr : (σ : ℤ) ≤ 2 * j + 1 := by exact_mod_cast hσ
  have hj3 : (3 : ℤ) ≤ j := by exact_mod_cast hj
  have hσ0 : (0 : ℤ) ≤ σ := by positivity
  nlinarith [mul_nonneg hσ0 (sub_nonneg.mpr hσr), mul_nonneg (sub_nonneg.mpr hσr)
    (by linarith : (0 : ℤ) ≤ m + 1 - 5 * j), mul_nonneg hσ0 (by linarith : (0 : ℤ) ≤ m + 1 - 5 * j),
    mul_nonneg (by linarith : (0 : ℤ) ≤ j - 3) (by linarith : (0 : ℤ) ≤ m + 1 - 5 * j)]

/-- **No matrix with an `X` row** (Section `s:famX`), in normal form. -/
theorem no_X (H : Rng j m) (h : Sol j m A) (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i))
    (colT : ∀ c, IsX j m (fun i => A i c) ∨ IsY j m (fun i => A i c)) (hd : ∀ i, m + 1 ≤ A i i)
    (hx : ∃ u, A u u = m + 2) : False := by
  have hm := H.hm
  have hsp : ∀ u w, A u u = m + 2 → A w w = m + 2 → u ≠ w → A u w + A w u = 2 →
      sX m A u + sX m A w + 4 * m + 2 = #(Xs m A) := fun u w hu hw huw hG =>
    s_pair H h rowT colT hd hu hw huw hG
  obtain ⟨u0, hu0⟩ := hx
  have hxbig : 4 * m + 2 ≤ #(Xs m A) := by
    by_cases hN : ∃ w, A w w = m + 2 ∧ u0 ≠ w ∧ A u0 w + A w u0 = 2
    · obtain ⟨w, hw, hne, hG⟩ := hN
      have := hsp u0 w hu0 hw hne hG
      omega
    · have c := count_u H h rowT colT hd hu0
      have h0 : #(((Xs m A).erase u0).filter fun w => A u0 w + A w u0 = 2) = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro w hw hG
        exact hN ⟨w, mem_Xs.mp (mem_of_mem_erase hw), Ne.symm (ne_of_mem_erase hw), hG⟩
      omega
  have hEp : ∑ u ∈ Xs m A, qX m (fun i l => A l i) u = ∑ u ∈ Xs m A, qX m A u := by
    show ∑ u ∈ Xs m A, ∑ w ∈ Xs m A, tI A w u = ∑ u ∈ Xs m A, ∑ w ∈ Xs m A, tI A u w
    exact sum_comm
  have hxy : #(Xs m A) + #(univ.filter fun i => ¬ A i i = m + 2) = 4 * m + 3 + 2 * j := by
    rw [Xs, card_filter_add_card_filter_not, card_univ, h.card]
  -- `jx ≤ E + (m + 1 + j) y`
  have hE2 : j * #(Xs m A) ≤
      ∑ u ∈ Xs m A, qX m A u + (m + 1 + j) * #(univ.filter fun i => ¬ A i i = m + 2) := by
    have h1 : ∀ u ∈ Xs m A,
        j = qX m A u + ∑ l ∈ univ.filter (fun i => ¬ A i i = m + 2), tI A u l := by
      intro u hu
      have := sum_tI (rowX rowT (by omega) (mem_Xs.mp hu))
      rw [← sum_filter_add_sum_filter_not univ (fun i => A i i = m + 2) (tI A u)] at this
      rw [qX, Xs]
      exact this.symm
    have h2 : ∀ l ∈ univ.filter (fun i => ¬ A i i = m + 2), ∑ u, tI A u l = m + 1 + j := by
      intro l hl
      have hl' := (mem_filter.mp hl).2
      have hY : A l l = m + 1 := (diag_cases rowT hd (by omega) l).resolve_right hl'
      unfold tI
      rw [← cnt_eq (fun u => A u l)]
      exact (colY colT (by omega) hY).2.2.1
    calc j * #(Xs m A) = ∑ _u ∈ Xs m A, j := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ u ∈ Xs m A, (qX m A u + ∑ l ∈ univ.filter (fun i => ¬ A i i = m + 2), tI A u l) :=
          sum_congr rfl h1
      _ = ∑ u ∈ Xs m A, qX m A u +
          ∑ l ∈ univ.filter (fun i => ¬ A i i = m + 2), ∑ u ∈ Xs m A, tI A u l := by
          rw [sum_add_distrib, sum_comm]
      _ ≤ ∑ u ∈ Xs m A, qX m A u +
          ∑ l ∈ univ.filter (fun i => ¬ A i i = m + 2), ∑ u, tI A u l :=
          Nat.add_le_add_left (sum_le_sum fun l _ => sum_le_sum_of_subset (subset_univ _)) _
      _ = ∑ u ∈ Xs m A, qX m A u + (m + 1 + j) * #(univ.filter fun i => ¬ A i i = m + 2) := by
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
          rcases G_cases H (XX h hu' hw' huw) with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
        have := hsp u w hu' hw' huw hG
        congr 1
        omega
      · simp [tI, h2]
    have hA : ∀ u, ∑ w ∈ Xs m A, tI A u w * sX m A u = sX m A u * qX m A u := fun u => by
      rw [← sum_mul, mul_comm]
      rfl
    have hB : ∑ u ∈ Xs m A, ∑ w ∈ Xs m A, tI A u w * sX m A w =
        ∑ w ∈ Xs m A, sX m A w * qX m (fun i l => A l i) w := by
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_mul, mul_comm]
      rfl
    calc ∑ u ∈ Xs m A, sX m A u * sX m A u
        = ∑ u ∈ Xs m A, (sX m A u * qX m A u + sX m A u * qX m (fun i l => A l i) u) := by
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
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ u ∈ Xs m A, qX m A u := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = #(univ.filter fun i => ¬ A i i = m + 2) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = #(Xs m A) := ⟨_, rfl⟩
  rw [← hE, ← hx] at hcs
  rw [← hE, ← hx, ← hy] at hE2
  rw [← hx, ← hy] at hxy
  rw [← hx] at hxbig
  obtain ⟨σ, rfl⟩ : ∃ σ, x = σ + (4 * m + 2) := ⟨x - (4 * m + 2), by omega⟩
  rw [Nat.add_sub_cancel] at hcs
  have h4 : 4 * E ≤ (σ + (4 * m + 2)) * σ := by
    rcases Nat.eq_zero_or_pos E with h0 | hEpos
    · rw [h0]; exact Nat.zero_le _
    · have : 4 * E * E ≤ (σ + (4 * m + 2)) * σ * E := by nlinarith [hcs]
      exact Nat.le_of_mul_le_mul_right this hEpos
  exact famX_arith H rfl hxy hE2 h4

/-! ## All rows of type `Y` -/

lemma Y_off (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i)) (hd : ∀ i, m + 1 ≤ A i i) (hm : 2 ≤ m)
    {w l : ι} (hw : A w w = m + 1) (hl : w ≠ l) : A w l = 0 ∨ A w l = 2 := by
  have h1 := off_le rowT hd hm hl
  have h2 := cnt_zero (rowY rowT hm hw).2.2.2 l
  omega

lemma po_four (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i)) (hd : ∀ i, m + 1 ≤ A i i) (hm : 2 ≤ m)
    (hall : ∀ i, A i i = m + 1) (w w' : ι) : 4 ∣ po A w w' := by
  refine dvd_sum fun l hl => ?_
  have hlw' := (mem_erase.mp hl).1
  have hlw := (mem_erase.mp (mem_erase.mp hl).2).1
  rcases Y_off rowT hd hm (hall w) (Ne.symm hlw) with h1 | h1 <;>
  rcases Y_off rowT hd hm (hall w') (Ne.symm hlw') with h2 | h2 <;>
  rw [h1, h2] <;> norm_num

/-- Lemma `l:famrel`(b) for odd `j`: no arrow between `Y` indices, so all rows `Y` is impossible. -/
theorem no_allY_oddj (H : Rng j m) (h : Sol j m A) (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i))
    (hd : ∀ i, m + 1 ≤ A i i) (hall : ∀ i, A i i = m + 1) (hodd : Odd j) : False := by
  have hm := H.hm
  have hjm := H.hjm
  have hne : (univ : Finset ι).Nonempty := by rw [← card_pos, card_univ, h.card]; omega
  obtain ⟨w, -⟩ := hne
  obtain ⟨l, hl⟩ := exists_of_cnt (by rw [(rowY rowT (by omega) (hall w)).2.2.1]; omega :
    0 < cnt (A w) 2)
  have hwl : w ≠ l := by
    rintro rfl
    rw [hall w] at hl
    omega
  have e := ip_split h hwl
  rw [hall w, hall l, hl] at e
  obtain ⟨t, ht⟩ := po_four rowT hd (by omega) hall w l
  obtain ⟨k, hk⟩ := hodd
  rcases Y_off rowT hd (by omega) (hall l) (Ne.symm hwl) with h2 | h2 <;>
  rw [h2] at e <;> omega

/-- Lemma `l:famrel`(b) for even `j` and even `m`: every two indices are joined by exactly one
arrow, which contradicts the row and column sums. -/
theorem no_allY_even (H : Rng j m) (h : Sol j m A) (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i))
    (hd : ∀ i, m + 1 ≤ A i i) (hall : ∀ i, A i i = m + 1) (hj : Even j) (hme : Even m) :
    False := by
  have hm := H.hm
  have hjm := H.hjm
  have hne : (univ : Finset ι).Nonempty := by rw [← card_pos, card_univ, h.card]; omega
  obtain ⟨w, -⟩ := hne
  have hpair : ∀ w', w ≠ w' → A w w' + A w' w = 2 := by
    intro w' hne
    have e := ip_split h hne
    rw [hall w, hall w'] at e
    obtain ⟨t, ht⟩ := po_four rowT hd (by omega) hall w w'
    obtain ⟨k, hk⟩ := hme
    obtain ⟨k', hk'⟩ := hj
    rcases Y_off rowT hd (by omega) (hall w) hne with h1 | h1 <;>
    rcases Y_off rowT hd (by omega) (hall w') (Ne.symm hne) with h2 | h2 <;>
    rw [h1, h2] at e ⊢ <;> omega
  have hs : ∑ w' ∈ univ.erase w, (A w w' + A w' w) = 2 * (4 * m + 2 + 2 * j) := by
    rw [sum_congr rfl fun w' hw' => hpair w' (ne_of_mem_erase hw').symm, sum_const,
      card_erase_of_mem (mem_univ _), card_univ, h.card, smul_eq_mul]
    omega
  have hr := h.row w
  have hc := h.col w
  rw [split1 _ w, hall w] at hr hc
  rw [sum_add_distrib] at hs
  omega

/-! ## The orbit matrix -/

/-- **Proposition `p:family`** (formalised part). For `j ≥ 3`, `m ≥ max {15, 5j - 1}` there is no
matrix as in Lemma `l:orbit` with `v = 4m + 3 + 2j`, `K = 3m + 3 + 2j`, `λ = 2m + 2 + 2j` that has
a row of type `X`; unless `j` is even and `m` odd, there is none at all. -/
theorem no_matrix (H : Rng j m) (h : Sol j m A)
    (hY : ¬ (Even j ∧ Odd m) ∨ ((∀ i, IsY j m (A i)) → False)) : False := by
  have hm := H.hm
  have rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i) := rowType H h
  have colT : ∀ c, IsX j m (fun i => A i c) ∨ IsY j m (fun i => A i c) := rowType H h.tr
  obtain ⟨π, hπ⟩ := exists_nf (by omega) rowT colT
  have hB := h.perm π
  have rowTB : ∀ i, IsX j m (fun l => A i (π l)) ∨ IsY j m (fun l => A i (π l)) := fun i => by
    rcases rowT i with hX | hY'
    · exact Or.inl (hX.comp π)
    · exact Or.inr (hY'.comp π)
  have colTB : ∀ c, IsX j m (fun i => A i (π c)) ∨ IsY j m (fun i => A i (π c)) :=
    fun c => colT (π c)
  by_cases hx : ∃ u, A u (π u) = m + 2
  · exact no_X (A := fun i l => A i (π l)) H hB rowTB colTB hπ hx
  · push_neg at hx
    have hall : ∀ i, A i (π i) = m + 1 := fun i =>
      (diag_cases (A := fun i l => A i (π l)) rowTB hπ (by omega) i).resolve_right (hx i)
    rcases hY with hpar | hY
    · rcases Nat.even_or_odd j with hje | hjo
      · rcases Nat.even_or_odd m with hme | hmo
        · exact no_allY_even (A := fun i l => A i (π l)) H hB rowTB hπ hall hje hme
        · exact hpar ⟨hje, hmo⟩
      · exact no_allY_oddj (A := fun i l => A i (π l)) H hB rowTB hπ hall hjo
    · refine hY fun i => ?_
      rcases rowT i with hX | hY'
      · rcases hX.1 (π i) with h' | h' <;> rw [hall i] at h' <;> omega
      · exact hY'

/-! ## All rows of type `Y`, `j` even, `m` odd: reduction to an oriented graph -/

/-- The oriented graph of Lemma `l:famallY`: `T` is a `0/1` matrix on `8μ - 1 - 4h` vertices with
zero diagonal and no two opposite arrows, all in- and out-degrees are `2μ`, and
`T Tᵀ = Tᵀ T = μ I + μ J - (μ - h) S`, `S = T + Tᵀ`: two distinct vertices have `h` common
out-neighbours (and `h` common in-neighbours) if they are joined by an arrow, and `μ` if not. -/
structure AllYGraphH (μ hh : ℕ) (T : ι → ι → ℕ) : Prop where
  card : Fintype.card ι + 1 + 4 * hh = 8 * μ
  le_one : ∀ i l, T i l ≤ 1
  diag : ∀ i, T i i = 0
  asym : ∀ i l, T i l + T l i ≤ 1
  out : ∀ i, ∑ l, T i l = 2 * μ
  inn : ∀ l, ∑ i, T i l = 2 * μ
  gram : ∀ i l, i ≠ l → ∑ x, T i x * T l x = if T i l + T l i = 1 then hh else μ
  cogram : ∀ i l, i ≠ l → ∑ x, T x i * T x l = if T i l + T l i = 1 then hh else μ

/-- No oriented graph as in `AllYGraphH μ h` exists. -/
def AllYGraphHExcluded (μ hh : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (T : κ → κ → ℕ), AllYGraphH μ hh T → False

/-- The range of Lemma `l:famrange`. -/
def AllYRange (μ hh : ℕ) : Prop := (hh = 2 ∧ 14 ≤ μ) ∨ (hh = 3 ∧ 18 ≤ μ) ∨ (4 ≤ hh ∧ 6 * hh ≤ μ)

section allY

variable (hm : 2 ≤ m) (h : Sol j m A) (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i))
  (hd : ∀ i, m + 1 ≤ A i i) (hall : ∀ i, A i i = m + 1)
include hm rowT hd hall

omit h in
lemma Tof_off {i l : ι} (hil : i ≠ l) : A i l = 2 * Three.Tof A i l ∧ Three.Tof A i l ≤ 1 := by
  rcases Y_off rowT hd hm (hall i) hil with h' | h' <;> simp [Three.Tof, hil, h']

include h in
lemma Tof_gram (hjm : j ≤ m) (hje : Even j) (hmo : Odd m) {i l : ι} (hil : i ≠ l) :
    Three.Tof A i l + Three.Tof A l i ≤ 1 ∧
    ∑ x, Three.Tof A i x * Three.Tof A l x =
      if Three.Tof A i l + Three.Tof A l i = 1 then j / 2 else (m + 1 + j) / 2 := by
  have e := ip_split h hil
  rw [hall i, hall l] at e
  have hpo : po A i l = 4 * ∑ x, Three.Tof A i x * Three.Tof A l x := by
    unfold po
    rw [split1 _ i, split2 _ _ (mem_erase.mpr ⟨hil.symm, mem_univ l⟩), Three.Tof_diag,
      Three.Tof_diag, zero_mul, mul_zero, zero_add, zero_add, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have hxl := (mem_erase.mp hx).1
    have hxi := (mem_erase.mp (mem_erase.mp hx).2).1
    rw [(Tof_off hm rowT hd hall (Ne.symm hxi)).1, (Tof_off hm rowT hd hall (Ne.symm hxl)).1]
    ring
  obtain ⟨a1, b1⟩ := Tof_off hm rowT hd hall hil
  obtain ⟨a2, b2⟩ := Tof_off hm rowT hd hall (Ne.symm hil)
  rw [hpo, a1, a2] at e
  obtain ⟨k, hk⟩ := hmo
  obtain ⟨k', hk'⟩ := hje
  subst hk hk'
  rcases (by omega : Three.Tof A i l = 0 ∨ Three.Tof A i l = 1) with c1 | c1 <;>
  rcases (by omega : Three.Tof A l i = 0 ∨ Three.Tof A l i = 1) with c2 | c2 <;>
  rw [c1, c2] at e ⊢ <;> norm_num <;> omega

lemma Tof_out (h : Sol j m A) (i : ι) : ∑ l, Three.Tof A i l = m + 1 + j := by
  have hr := h.row i
  rw [split1 _ i, hall i] at hr
  rw [split1 _ i, Three.Tof_diag, zero_add]
  have : ∑ l ∈ univ.erase i, A i l = 2 * ∑ l ∈ univ.erase i, Three.Tof A i l := by
    rw [mul_sum]
    exact sum_congr rfl fun l hl => (Tof_off hm rowT hd hall (Ne.symm (ne_of_mem_erase hl))).1
  omega

end allY

/-- **Lemma `l:famallY`.** If all rows of `A` have type `Y`, then `j` is even, `m` is odd, and
there is an oriented graph as in `AllYGraphH ((m + 1 + j) / 2) (j / 2)`. -/
theorem allY_graph (H : Rng j m) (h : Sol j m A) (hY : ∀ i, IsY j m (A i)) :
    Even j ∧ Odd m ∧ ∃ T : ι → ι → ℕ, AllYGraphH ((m + 1 + j) / 2) (j / 2) T := by
  have hm := H.hm
  have hjm' : j ≤ m := by have := H.hjm; omega
  have hpar : Even j ∧ Odd m := by
    by_contra hc
    exact no_matrix H h (Or.inl hc)
  obtain ⟨hje, hmo⟩ := hpar
  have rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i) := fun i => Or.inr (hY i)
  have colT : ∀ c, IsX j m (fun i => A i c) ∨ IsY j m (fun i => A i c) := rowType H h.tr
  obtain ⟨π, hπ⟩ := exists_nf (by omega) rowT colT
  set B : ι → ι → ℕ := fun i l => A i (π l) with hBdef
  have hB : Sol j m B := h.perm π
  have rowTB : ∀ i, IsX j m (B i) ∨ IsY j m (B i) := fun i => Or.inr ((hY i).comp π)
  have hall : ∀ i, B i i = m + 1 := fun i => by
    have := hπ i
    rcases (hY i).1 (π i) with h' | h' <;> simp only [hBdef] <;> omega
  have colTB : ∀ c, IsX j m (fun i => B i c) ∨ IsY j m (fun i => B i c) := fun c => colT (π c)
  have colY' : ∀ c, IsY j m (fun i => B i c) := fun c => colY colTB (by omega) (hall c)
  have rowTB' : ∀ i, IsX j m ((fun i l => B l i) i) ∨ IsY j m ((fun i l => B l i) i) :=
    fun i => Or.inr (colY' i)
  have hd : ∀ i, m + 1 ≤ B i i := fun i => (hall i).ge
  refine ⟨hje, hmo, Three.Tof B, ?_, fun i l => ?_, Three.Tof_diag, fun i l => ?_, fun i => ?_,
    fun l => ?_, fun i l hil => ?_, fun i l hil => ?_⟩
  · obtain ⟨k, hk⟩ := hmo
    obtain ⟨k', hk'⟩ := hje
    rw [hB.card]
    omega
  · by_cases hil : i = l
    · rw [hil, Three.Tof_diag]; omega
    · exact (Tof_off (by omega) rowTB hd hall hil).2
  · by_cases hil : i = l
    · rw [hil, Three.Tof_diag]; omega
    · exact (Tof_gram (by omega) hB rowTB hd hall hjm' hje hmo hil).1
  · obtain ⟨k, hk⟩ := hmo
    obtain ⟨k', hk'⟩ := hje
    rw [Tof_out (by omega) rowTB hd hall hB i]
    omega
  · obtain ⟨k, hk⟩ := hmo
    obtain ⟨k', hk'⟩ := hje
    have := Tof_out (A := fun i l => B l i) (by omega) rowTB' hd hall hB.tr l
    have e : ∀ i, Three.Tof (fun i l => B l i) l i = Three.Tof B i l := fun i => by
      unfold Three.Tof
      by_cases hil : i = l
      · simp [hil]
      · simp [hil, Ne.symm hil]
    simp only [e] at this
    rw [this]
    omega
  · exact (Tof_gram (by omega) hB rowTB hd hall hjm' hje hmo hil).2
  · have := (Tof_gram (A := fun i l => B l i) (by omega) hB.tr rowTB' hd hall hjm' hje hmo hil).2
    have e : ∀ i l, Three.Tof (fun i l => B l i) i l = Three.Tof B l i := fun i l => by
      unfold Three.Tof
      by_cases hil : i = l
      · simp [hil]
      · simp [hil, Ne.symm hil]
    simp only [e] at this
    rw [this, add_comm (Three.Tof B l i)]

end Family7

/-! ## Theorem 1.7 -/

/-- **Theorem 1.7**, with the spectral part as a hypothesis. Let `k ≥ 5` be odd,
`n = (m + 2)² + k`, `m ≥ max {15, (5k + 3)/2}`, and let `p = n - m` be prime. Assume
`Family7.AllYGraphHExcluded μ h` for `(μ, h)` in the range of Lemma `l:famrange`
(`Family7.AllYRange`; proved in `Plane26/Family7AllY.lean`). Then a projective plane of order `n`
has no collineation `σ` of order `p` (`σ ^ p = 1`, `σ ≠ 1`) that fixes a subplane of order `m`
pointwise. The hypothesis is used only for `k ≡ 3 (mod 4)`, odd `m`, and an orbit matrix all of
whose rows have type `Y`. -/
theorem Family7.no_collineation_of {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}
    (hAllY : ∀ μ hh, Family7.AllYRange μ hh → Family7.AllYGraphHExcluded μ hh)
    (pl : ProjectivePlane P L n) (σ : Collineation pl) (k m p : ℕ) [Fact p.Prime] (hk5 : 5 ≤ k)
    (hk : Odd k) (hm15 : 15 ≤ m) (hmk : 5 * k + 3 ≤ 2 * m) (hn : n = (m + 2) ^ 2 + k)
    (hp : p = n - m) (hσ : σ.toP ^ p = 1) (hσ1 : σ.toP ≠ 1)
    (S : Finset P) (T : Finset L) (hS : BandPlane.IsSubplane pl S T m)
    (hfix : ∀ x ∈ S, σ.toP x = x) : False := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j - 1 := ⟨(k + 1) / 2, by obtain ⟨a, ha⟩ := hk; omega⟩
  have H : Family7.Rng j m := ⟨by omega, hm15, by omega⟩
  have e1 : (m + 2) ^ 2 = m ^ 2 + 4 * m + 4 := by ring
  have e4 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
  have hn' : n = m + p := by omega
  have hmp : m ^ 2 + m < p := by omega
  have hσL := BandPlane.toL_pow_eq_one σ (by omega) hσ
  have hf : σ.fixedPts.card = m ^ 2 + m + 1 := by
    rw [hS.fixedPts_eq σ hfix p hn' hσ hσ1 (by omega)]; exact hS.card_S
  obtain ⟨A, hrow, hcol, hgram, hgram'⟩ :=
    BandPlane.orbit_matrix pl σ m p hn' (by omega) hmp hσ hσL hf
  have hsol : Family7.Sol j m A := ⟨?_, fun k => ?_, fun l => ?_, fun k k' => ?_, fun l l' => ?_⟩
  · refine Family7.no_matrix H hsol (Or.inr fun hY => ?_)
    obtain ⟨hje, hmo, T, hT⟩ := Family7.allY_graph H hsol hY
    obtain ⟨a, ha⟩ := hje
    obtain ⟨b, hb⟩ := hmo
    -- `j = 4`, `m = 19, 21` would give `p = 429 = 3 · 11 · 13`, `515 = 5 · 103`
    have h1921 : ¬ (j = 4 ∧ (m = 19 ∨ m = 21)) := by
      rintro ⟨rfl, rfl | rfl⟩
      · have hpr : p.Prime := Fact.out
        rw [show p = 429 by omega] at hpr
        norm_num at hpr
      · have hpr : p.Prime := Fact.out
        rw [show p = 515 by omega] at hpr
        norm_num at hpr
    refine hAllY _ _ ?_ _ T hT
    unfold Family7.AllYRange
    have : j / 2 = a := by omega
    rw [this]
    rcases (by omega : a = 2 ∨ a = 3 ∨ 4 ≤ a) with h2 | h3 | h4
    · left; constructor <;> omega
    · right; left; constructor <;> omega
    · right; right; constructor <;> omega
  · rw [Fintype.card_fin]; omega
  · rw [hrow]; omega
  · rw [hcol]; omega
  · rw [hgram]; split_ifs <;> omega
  · rw [hgram']; split_ifs <;> omega

end Plane26

#print axioms Plane26.Family7.no_matrix
#print axioms Plane26.Family7.allY_graph
#print axioms Plane26.Family7.no_collineation_of
