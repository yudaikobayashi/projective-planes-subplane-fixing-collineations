import Plane26.Derivation

/-!
# The matrix equation has no solution: a proof without computation

`Hand.no_sol : ¬ ∃ A, IsSol A`, proved by hand (no `native_decide`, no `decide` on large terms),
following the proof of Theorem 1.1 of the paper (`../paper/main.pdf`) with `m = 3`
(`λ = 10`, `K = 14`, `v = 17`).

1. **Row types** (`types`). A row has entries `≤ 5`, sum `14`, sum of squares `36`, and two entries
   of one row multiply to at most `10` (column inner products). Counting entries of each value:
   `X = {5, 2, 1^7}`, `Y = {4, 2^5}` or `Z = {3^3, 2^2, 1}`. The same holds for columns.
2. **At most one `Y` row** (`Y_unique`): all entries of a `Y` row are even, so the inner product of
   two `Y` rows is divisible by `4`, but it is `10`.
3. **No `Z` row** (`noZ`). Let `i` be a `Z` row with its `1` in column `e`, and `R` the set of `Z`
   rows with a `1` in column `e`. A row sharing a `3`-column with `i` is a `Z` row with its `1` in
   column `e`; counting the `3`s in the three `3`-columns of `i` (each a `Z` column with three `3`s)
   gives `#R ≥ 6`. Two rows of `R` meet in `e` (product `1`) and the remaining `9` is a sum of
   products from `{4, 6, 9}`, so a `2` of one row of `R` faces a `0` in every other row of `R`.
   Hence in each column `3 · #(2s from R) + #(3s from R) ≤ 3`; summing over the `17` columns,
   `9 · #R ≤ 51`, contradicting `#R ≥ 6`.
4. **Complement lemma and the count** (`cover`, `twoCol`, `no_sol`). If an `X` row `a` has its `2`
   where the `X` row `b` has its `5`, the supports of `a` and `b` (9 columns each) meet only there,
   so they cover all `17` columns. From this, the `2` of every `X` row lies in a non-`X` column.
   There is at most one non-`X` column (a `Y` column, with five `2`s), so there are at most five
   `X` rows; but at least `16` of the `17` rows are `X` rows.
-/

open Finset

namespace Plane26

lemma IsSol.transpose {A : Fin 17 → Fin 17 → ℕ} (hA : IsSol A) : IsSol fun i j => A j i :=
  ⟨hA.2.1, hA.1, hA.2.2.2, hA.2.2.1⟩

namespace Hand

variable {A : Fin 17 → Fin 17 → ℕ}

/-! ## Generalities -/

/-- Number of entries equal to `k`. -/
def cnt (v : Fin 17 → ℕ) (k : ℕ) : ℕ := #{c | v c = k}

lemma exists_of_cnt {v : Fin 17 → ℕ} {k : ℕ} (h : 0 < cnt v k) : ∃ c, v c = k := by
  obtain ⟨c, hc⟩ := card_pos.mp h
  exact ⟨c, (mem_filter.mp hc).2⟩

lemma cnt_zero {v : Fin 17 → ℕ} {k : ℕ} (h : cnt v k = 0) (c : Fin 17) : v c ≠ k := fun hc => by
  have hm : c ∈ univ.filter (fun c => v c = k) := mem_filter.mpr ⟨mem_univ _, hc⟩
  rw [cnt, card_eq_zero] at h
  rw [h] at hm
  simp at hm

lemma uniq {v : Fin 17 → ℕ} {k : ℕ} (h : cnt v k ≤ 1) {c c' : Fin 17} (hc : v c = k)
    (hc' : v c' = k) : c = c' :=
  card_le_one.mp h c (mem_filter.mpr ⟨mem_univ _, hc⟩) c' (mem_filter.mpr ⟨mem_univ _, hc'⟩)

lemma split1 (f : Fin 17 → ℕ) (c : Fin 17) : ∑ d, f d = f c + ∑ d ∈ univ.erase c, f d :=
  (add_sum_erase univ f (mem_univ c)).symm

lemma split2 (f : Fin 17 → ℕ) (s : Finset (Fin 17)) {c : Fin 17} (h : c ∈ s) :
    ∑ d ∈ s, f d = f c + ∑ d ∈ s.erase c, f d :=
  (add_sum_erase s f h).symm

lemma two_le_ip (u w : Fin 17 → ℕ) {a b : Fin 17} (hab : a ≠ b) :
    u a * w a + u b * w b ≤ ∑ d, u d * w d := by
  rw [← sum_pair (f := fun d => u d * w d) hab]
  exact sum_le_sum_of_subset (subset_univ _)

lemma sum_fiber (v : Fin 17 → ℕ) (hv : ∀ c, v c ≤ 5) (g : ℕ → ℕ) :
    ∑ c, g (v c) = ∑ k ∈ range 6, cnt v k * g k := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range 6) (g := v) (f := fun c => g (v c))
    (fun c _ => mem_range.mpr (Nat.lt_succ_of_le (hv c)))]
  refine sum_congr rfl fun k _ => ?_
  have : ∀ c ∈ univ.filter (fun c => v c = k), g (v c) = g k := fun c hc => by
    rw [(mem_filter.mp hc).2]
  rw [sum_congr rfl this, sum_const, smul_eq_mul, cnt]

/-! ## Rows and columns -/

lemma row_ip (hA : IsSol A) {i i' : Fin 17} (h : i ≠ i') : ∑ j, A i j * A i' j = 10 := by
  rw [hA.2.2.1, if_neg h]

lemma row_sq (hA : IsSol A) (i : Fin 17) : ∑ j, A i j * A i j = 36 := by
  rw [hA.2.2.1, if_pos rfl]

lemma row_prod (hA : IsSol A) (i : Fin 17) {c c' : Fin 17} (h : c ≠ c') :
    A i c * A i c' ≤ 10 := by
  have := hA.2.2.2 c c'
  rw [if_neg h] at this
  rw [← this]
  exact single_le_sum (f := fun i => A i c * A i c') (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma le_five (v : Fin 17 → ℕ) (hs : ∑ c, v c = 14) (hq : ∑ c, v c * v c = 36) (c : Fin 17) :
    v c ≤ 5 := by
  rw [split1 _ c] at hs hq
  have h3 : ∑ d ∈ univ.erase c, v d ≤ ∑ d ∈ univ.erase c, v d * v d :=
    sum_le_sum fun d _ => Nat.le_mul_self (v d)
  nlinarith

lemma entry_le (hA : IsSol A) (i c : Fin 17) : A i c ≤ 5 :=
  le_five (A i) (hA.1 i) (row_sq hA i) c

/-! ## 1. Row types -/

abbrev IsX (v : Fin 17 → ℕ) : Prop :=
  cnt v 5 = 1 ∧ cnt v 4 = 0 ∧ cnt v 3 = 0 ∧ cnt v 2 = 1 ∧ cnt v 1 = 7
abbrev IsY (v : Fin 17 → ℕ) : Prop :=
  cnt v 5 = 0 ∧ cnt v 4 = 1 ∧ cnt v 3 = 0 ∧ cnt v 2 = 5 ∧ cnt v 1 = 0
abbrev IsZ (v : Fin 17 → ℕ) : Prop :=
  cnt v 5 = 0 ∧ cnt v 4 = 0 ∧ cnt v 3 = 3 ∧ cnt v 2 = 2 ∧ cnt v 1 = 1

theorem types (v : Fin 17 → ℕ) (hs : ∑ c, v c = 14) (hq : ∑ c, v c * v c = 36)
    (hp : ∀ c c', c ≠ c' → v c * v c' ≤ 10) : IsX v ∨ IsY v ∨ IsZ v := by
  have h5 := le_five v hs hq
  have e1 := sum_fiber v h5 (fun k => k)
  have e2 := sum_fiber v h5 (fun k => k * k)
  simp only [sum_range_succ, sum_range_zero] at e1 e2
  have h43 : cnt v 4 = 0 ∨ cnt v 3 = 0 := by
    by_contra h
    push_neg at h
    obtain ⟨c, hc⟩ := exists_of_cnt (Nat.pos_of_ne_zero h.1)
    obtain ⟨c', hc'⟩ := exists_of_cnt (Nat.pos_of_ne_zero h.2)
    have hne : c ≠ c' := by rintro rfl; omega
    have := hp c c' hne
    rw [hc, hc'] at this
    norm_num at this
  have hk : cnt v 2 + 3 * cnt v 3 + 6 * cnt v 4 + 10 * cnt v 5 = 11 := by omega
  have hk1 : cnt v 1 + 2 * cnt v 2 + 3 * cnt v 3 + 4 * cnt v 4 + 5 * cnt v 5 = 14 := by omega
  by_cases h5' : cnt v 5 = 1
  · exact Or.inl ⟨h5', by omega, by omega, by omega, by omega⟩
  · by_cases h4' : cnt v 4 = 1
    · have h3' : cnt v 3 = 0 := by omega
      exact Or.inr (Or.inl ⟨by omega, h4', h3', by omega, by omega⟩)
    · have h5z : cnt v 5 = 0 := by omega
      have h4z : cnt v 4 = 0 := by omega
      have h3' : cnt v 3 = 3 := by omega
      exact Or.inr (Or.inr ⟨h5z, h4z, h3', by omega, by omega⟩)

lemma rowType (hA : IsSol A) (i : Fin 17) : IsX (A i) ∨ IsY (A i) ∨ IsZ (A i) :=
  types (A i) (hA.1 i) (row_sq hA i) fun _ _ h => row_prod hA i h

lemma colType (hA : IsSol A) (c : Fin 17) :
    IsX (fun i => A i c) ∨ IsY (fun i => A i c) ∨ IsZ (fun i => A i c) :=
  rowType hA.transpose c

lemma isX_of_five {v : Fin 17 → ℕ} (ht : IsX v ∨ IsY v ∨ IsZ v) {c : Fin 17} (h : v c = 5) :
    IsX v := by
  rcases ht with ht | ht | ht
  · exact ht
  · exact absurd h (cnt_zero ht.1 c)
  · exact absurd h (cnt_zero ht.1 c)

lemma isZ_of_three {v : Fin 17 → ℕ} (ht : IsX v ∨ IsY v ∨ IsZ v) {c : Fin 17} (h : v c = 3) :
    IsZ v := by
  rcases ht with ht | ht | ht
  · exact absurd h (cnt_zero ht.2.2.1 c)
  · exact absurd h (cnt_zero ht.2.2.1 c)
  · exact ht

lemma cnt3_le {v : Fin 17 → ℕ} (ht : IsX v ∨ IsY v ∨ IsZ v) : cnt v 3 ≤ 3 := by
  rcases ht with ht | ht | ht <;> simp [ht.2.2.1]

/-! ## 2. At most one `Y` row -/

theorem Y_unique (hA : IsSol A) {i i' : Fin 17} (hi : IsY (A i)) (hi' : IsY (A i')) : i = i' := by
  by_contra h
  have hip := row_ip hA h
  have hev : ∀ w, IsY (A w) → ∀ d, 2 ∣ A w d := fun w hw d => by
    have h5 := entry_le hA w d
    have n5 := cnt_zero hw.1 d
    have n3 := cnt_zero hw.2.2.1 d
    have n1 := cnt_zero hw.2.2.2.2 d
    exact ⟨A w d / 2, by omega⟩
  have h4 : 4 ∣ ∑ d, A i d * A i' d := dvd_sum fun d _ => by
    obtain ⟨a, ha⟩ := hev i hi d
    obtain ⟨b, hb⟩ := hev i' hi' d
    rw [ha, hb]
    exact ⟨a * b, by ring⟩
  rw [hip] at h4
  norm_num at h4

/-! ## 3. No `Z` row -/

lemma no_sum (s : Finset (Fin 17)) (f : Fin 17 → ℕ)
    (hf : ∀ d ∈ s, f d = 0 ∨ f d = 4 ∨ f d = 6 ∨ f d = 9)
    (h : ∑ d ∈ s, f d = 3 ∨ ∑ d ∈ s, f d = 5) : False := by
  have hle : ∀ d ∈ s, f d ≤ 5 := fun d hd => by
    have := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hd
    omega
  have h4 : 4 ∣ ∑ d ∈ s, f d := dvd_sum fun d hd => by
    have := hf d hd
    have := hle d hd
    have : f d = 0 ∨ f d = 4 := by omega
    rcases this with h0 | h0 <;> rw [h0] <;> norm_num
  omega

/-- Entries of a `Z` row away from its `1`. -/
lemma zval (hA : IsSol A) {w e d : Fin 17} (hw : IsZ (A w)) (he : A w e = 1) (hd : d ≠ e) :
    A w d = 0 ∨ A w d = 2 ∨ A w d = 3 := by
  have h5 := entry_le hA w d
  have n4 := cnt_zero hw.2.1 d
  have n5 := cnt_zero hw.1 d
  have n1 : A w d ≠ 1 := fun h => hd (uniq (le_of_eq hw.2.2.2.2) h he)
  omega

/-- Two `Z` rows with their `1` in the same column: a `2` of one faces a `0` of the other. -/
lemma zpair (hA : IsSol A) {r r' e c : Fin 17} (hne : r ≠ r') (hr : IsZ (A r)) (hr' : IsZ (A r'))
    (hre : A r e = 1) (hre' : A r' e = 1) (hc : A r c = 2) : A r' c = 0 := by
  have hce : c ≠ e := by rintro rfl; omega
  have hip := row_ip hA hne
  rw [split1 _ e, split2 _ _ (mem_erase.mpr ⟨hce, mem_univ c⟩), hre, hre', hc] at hip
  by_contra h0
  have hprod : ∀ d ∈ (univ.erase e).erase c,
      A r d * A r' d = 0 ∨ A r d * A r' d = 4 ∨ A r d * A r' d = 6 ∨ A r d * A r' d = 9 := by
    intro d hd
    have hde : d ≠ e := (mem_erase.mp (mem_erase.mp hd).2).1
    rcases zval hA hr hre hde with h | h | h <;> rcases zval hA hr' hre' hde with h' | h' | h' <;>
      rw [h, h'] <;> norm_num
  apply no_sum _ (fun d => A r d * A r' d) hprod
  rcases zval hA hr' hre' hce with h | h | h
  · exact absurd h h0
  · right; rw [h] at hip; omega
  · left; rw [h] at hip; omega

/-- A row sharing a `3`-column with the `Z` row `i` has its `1` where `i` has. -/
lemma one_col (hA : IsSol A) {i r c e : Fin 17} (hri : r ≠ i) (hi : IsZ (A i)) (he : A i e = 1)
    (hic : A i c = 3) (hrc : A r c = 3) : A r e = 1 := by
  have hip := row_ip hA (Ne.symm hri)
  rw [split1 _ c, hic, hrc] at hip
  have hrest : ∑ d ∈ univ.erase c, A i d * A r d = 1 := by omega
  obtain ⟨d, hd, hd0⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hrest]; norm_num :
    ∑ d ∈ univ.erase c, A i d * A r d ≠ 0)
  have hle : A i d * A r d ≤ 1 := by
    have := single_le_sum (f := fun d => A i d * A r d) (fun _ _ => Nat.zero_le _) hd
    omega
  have h1 : A i d * A r d = 1 := by omega
  have h1i : A i d = 1 := Nat.eq_one_of_mul_eq_one_right h1
  have h1r : A r d = 1 := Nat.eq_one_of_mul_eq_one_left h1
  have : d = e := uniq (le_of_eq hi.2.2.2.2) h1i he
  rw [← this]
  exact h1r

lemma dc (R : Finset (Fin 17)) (k : ℕ) :
    ∑ c, #(R.filter fun r => A r c = k) = ∑ r ∈ R, cnt (A r) k := by
  simp only [cnt, card_filter]
  exact sum_comm

theorem noZ (hA : IsSol A) (i : Fin 17) (hi : IsZ (A i)) : False := by
  obtain ⟨e, he⟩ := exists_of_cnt (by rw [hi.2.2.2.2]; norm_num : 0 < cnt (A i) 1)
  obtain ⟨R, hR⟩ : ∃ R : Finset (Fin 17), R = univ.filter fun r => IsZ (A r) ∧ A r e = 1 :=
    ⟨_, rfl⟩
  have memR : ∀ r ∈ R, IsZ (A r) ∧ A r e = 1 := fun r hr => by
    rw [hR] at hr
    exact (mem_filter.mp hr).2
  -- `#R ≥ 6`
  obtain ⟨C3, hC3⟩ : ∃ C3 : Finset (Fin 17), C3 = univ.filter fun c => A i c = 3 := ⟨_, rfl⟩
  have hC3card : #C3 = 3 := by rw [hC3]; exact hi.2.2.1
  have memC3 : ∀ c ∈ C3, A i c = 3 := fun c hc => by
    rw [hC3] at hc
    exact (mem_filter.mp hc).2
  have h9 : ∑ c ∈ C3, cnt (fun r => A r c) 3 = 9 := by
    rw [sum_congr rfl fun (c : Fin 17) (hc : c ∈ C3) =>
      (isZ_of_three (colType hA c) (memC3 c hc)).2.2.1, sum_const, hC3card]
    rfl
  have hswap : ∑ c ∈ C3, cnt (fun r => A r c) 3 = ∑ r, #(C3.filter fun c => A r c = 3) := by
    simp only [cnt, card_filter]
    exact sum_comm
  have hrow : ∀ r, #(C3.filter fun c => A r c = 3) ≤
      (if r = i then 3 else 0) + (if IsZ (A r) ∧ A r e = 1 then 1 else 0) := by
    intro r
    by_cases hri : r = i
    · rw [if_pos hri]
      calc #(C3.filter fun c => A r c = 3) ≤ #C3 := card_le_card (filter_subset _ _)
        _ = 3 := hC3card
        _ ≤ _ := Nat.le_add_right _ _
    · rw [if_neg hri, zero_add]
      by_cases hz : ∃ c ∈ C3, A r c = 3
      · obtain ⟨c, hc, hrc⟩ := hz
        have hrZ : IsZ (A r) := isZ_of_three (rowType hA r) hrc
        have hre : A r e = 1 := one_col hA hri hi he (memC3 c hc) hrc
        rw [if_pos ⟨hrZ, hre⟩]
        refine card_le_one.mpr fun a ha b hb => ?_
        by_contra hab
        have ha' := mem_filter.mp ha
        have hb' := mem_filter.mp hb
        have := two_le_ip (A i) (A r) hab
        rw [row_ip hA (Ne.symm hri), memC3 a ha'.1, memC3 b hb'.1, ha'.2, hb'.2] at this
        omega
      · push_neg at hz
        have : C3.filter (fun c => A r c = 3) = ∅ := filter_eq_empty_iff.mpr fun c hc => hz c hc
        rw [this, card_empty]
        exact Nat.zero_le _
  have hsumrow := sum_le_sum fun r (_ : r ∈ (univ : Finset (Fin 17))) => hrow r
  rw [← hswap, h9, sum_add_distrib] at hsumrow
  simp only [sum_ite_eq, sum_ite_eq', mem_univ, if_true] at hsumrow
  have hR6 : 6 ≤ #R := by
    rw [hR, card_filter]
    omega
  -- column bound
  have hcol : ∀ c, 3 * #(R.filter fun r => A r c = 2) + #(R.filter fun r => A r c = 3) ≤ 3 := by
    intro c
    by_cases h2 : ∃ r ∈ R, A r c = 2
    · obtain ⟨r, hr, hrc⟩ := h2
      have hoth : ∀ r' ∈ R, r' ≠ r → A r' c = 0 := fun r' hr' hne =>
        zpair hA (Ne.symm hne) (memR r hr).1 (memR r' hr').1 (memR r hr).2 (memR r' hr').2 hrc
      have hf2 : #(R.filter fun r => A r c = 2) ≤ 1 := card_le_one.mpr fun a ha b hb => by
        have ha' := mem_filter.mp ha
        have hb' := mem_filter.mp hb
        have h1 : a = r := by
          by_contra h
          have := hoth a ha'.1 h
          omega
        have h2 : b = r := by
          by_contra h
          have := hoth b hb'.1 h
          omega
        rw [h1, h2]
      have hf3 : #(R.filter fun r => A r c = 3) = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro a ha h3
        by_cases h : a = r
        · rw [h] at h3
          omega
        · have := hoth a ha h
          omega
      omega
    · push_neg at h2
      have hf2 : #(R.filter fun r => A r c = 2) = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact h2
      have hf3 : #(R.filter fun r => A r c = 3) ≤ 3 :=
        (card_le_card (filter_subset_filter _ (subset_univ R))).trans (cnt3_le (colType hA c))
      omega
  have hsum2 : ∑ c, #(R.filter fun r => A r c = 2) = 2 * #R := by
    rw [dc, sum_congr rfl fun (r : Fin 17) (hr : r ∈ R) => (memR r hr).1.2.2.2.1, sum_const,
      smul_eq_mul]
    omega
  have hsum3 : ∑ c, #(R.filter fun r => A r c = 3) = 3 * #R := by
    rw [dc, sum_congr rfl fun (r : Fin 17) (hr : r ∈ R) => (memR r hr).1.2.2.1, sum_const,
      smul_eq_mul]
    omega
  have htot := sum_le_sum fun c (_ : c ∈ (univ : Finset (Fin 17))) => hcol c
  rw [sum_add_distrib, ← mul_sum, hsum2, hsum3, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at htot
  omega

/-! ## 4. Complement lemma and the count -/

lemma nz9 (hA : IsSol A) {a : Fin 17} (hX : IsX (A a)) :
    ∑ d, (if A a d = 0 then 0 else 1) = 9 := by
  have := sum_fiber (A a) (entry_le hA a) (fun k => if k = 0 then 0 else 1)
  simp only [sum_range_succ, sum_range_zero] at this
  rw [this]
  obtain ⟨h5, h4, h3, h2, h1⟩ := hX
  rw [h5, h4, h3, h2, h1]
  norm_num

/-- Off the column `c`, the rows `a` and `b` (`A a c * A b c = 10`) have disjoint supports. -/
lemma off_zero (hA : IsSol A) {a b c : Fin 17} (hab : a ≠ b) (h10 : A a c * A b c = 10) :
    ∀ d, d ≠ c → A a d * A b d = 0 := by
  have hip := row_ip hA hab
  rw [split1 _ c, h10] at hip
  have : ∑ d ∈ univ.erase c, A a d * A b d = 0 := by omega
  intro d hd
  exact (sum_eq_zero_iff.mp this) d (mem_erase.mpr ⟨hd, mem_univ d⟩)

/-- **Complement lemma.** If the `X` row `a` has a `2` where the `X` row `b` has its `5`, every
column carries an entry of `a` or of `b`. -/
lemma cover (hA : IsSol A) {a b c : Fin 17} (ha : IsX (A a)) (hb : IsX (A b)) (hab : a ≠ b)
    (hac : A a c = 2) (hbc : A b c = 5) : ∀ d, A a d ≠ 0 ∨ A b d ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨d0, h0a, h0b⟩ := hcon
  have hz := off_zero hA hab (by rw [hac, hbc])
  have hd0c : d0 ≠ c := by rintro rfl; omega
  have hsum : ∑ d, ((if A a d = 0 then 0 else 1) + (if A b d = 0 then 0 else 1)) = 18 := by
    rw [sum_add_distrib, nz9 hA ha, nz9 hA hb]
  have hle : ∀ d ∈ (univ.erase c).erase d0,
      (if A a d = 0 then 0 else 1) + (if A b d = 0 then 0 else 1) ≤ 1 := by
    intro d hd
    have := hz d (mem_erase.mp (mem_erase.mp hd).2).1
    rcases Nat.mul_eq_zero.mp this with h | h
    · rw [if_pos h]
      split_ifs <;> norm_num
    · rw [if_pos h]
      split_ifs <;> norm_num
  have hrest := sum_le_card_nsmul _ _ 1 hle
  have hc15 : #((univ.erase c).erase d0) = 15 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hd0c, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
  rw [hc15, smul_eq_mul] at hrest
  rw [split1 _ c, split2 _ _ (mem_erase.mpr ⟨hd0c, mem_univ d0⟩), hac, hbc, h0a, h0b] at hsum
  norm_num at hsum
  omega

/-- The `2` of an `X` row lies in a non-`X` column. -/
theorem twoCol (hA : IsSol A) (r : Fin 17) (hr : IsX (A r)) :
    ∃ c', A r c' = 2 ∧ ¬ IsX (fun i => A i c') := by
  obtain ⟨c, hc⟩ := exists_of_cnt (by rw [hr.1]; norm_num : 0 < cnt (A r) 5)
  obtain ⟨c', hc'⟩ := exists_of_cnt (by rw [hr.2.2.2.1]; norm_num : 0 < cnt (A r) 2)
  refine ⟨c', hc', fun hX' => ?_⟩
  have hXc : IsX (fun i => A i c) := isX_of_five (colType hA c) (c := r) hc
  obtain ⟨u, hu⟩ := exists_of_cnt (by rw [hXc.2.2.2.1]; norm_num : 0 < cnt (fun i => A i c) 2)
  obtain ⟨r', hr'⟩ := exists_of_cnt (by rw [hX'.1]; norm_num : 0 < cnt (fun i => A i c') 5)
  have hu' : A u c = 2 := hu
  have hr'' : A r' c' = 5 := hr'
  have hr'X : IsX (A r') := isX_of_five (rowType hA r') hr''
  have hcc' : c ≠ c' := by rintro rfl; omega
  have hur : u ≠ r := by rintro rfl; omega
  have hrr' : r ≠ r' := by rintro rfl; omega
  have hz := off_zero hA hur (by rw [hu', hc])
  have huc' : A u c' = 0 := by
    have := hz c' (Ne.symm hcc')
    rw [hc'] at this
    omega
  have hur' : u ≠ r' := by rintro rfl; omega
  have hcov := cover hA hr hr'X hrr' hc' hr''
  have hip := row_ip hA hur'
  have h12 : ∑ d ∈ univ.erase c, A u d = 12 := by
    have := hA.1 u
    rw [split1 _ c, hu'] at this
    omega
  have hle : ∑ d ∈ univ.erase c, A u d ≤ ∑ d ∈ univ.erase c, A u d * A r' d :=
    sum_le_sum fun d hd => by
      have hdc := (mem_erase.mp hd).1
      by_cases h0 : A u d = 0
      · rw [h0]
        simp
      · have hrd : A r d = 0 := by
          rcases Nat.mul_eq_zero.mp (hz d hdc) with h | h
          · exact absurd h h0
          · exact h
        have hr'd : A r' d ≠ 0 := (hcov d).resolve_left (by simpa using hrd)
        calc A u d = A u d * 1 := (mul_one _).symm
          _ ≤ A u d * A r' d := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hr'd)
  have hle2 : ∑ d ∈ univ.erase c, A u d * A r' d ≤ ∑ d, A u d * A r' d :=
    sum_le_sum_of_subset (subset_univ _)
  omega

/-- **No solution**, by hand. -/
theorem no_sol : ¬ ∃ A, IsSol A := by
  rintro ⟨A, hA⟩
  have hT : IsSol fun i j => A j i := hA.transpose
  have rowXY : ∀ i, IsX (A i) ∨ IsY (A i) := fun i => by
    rcases rowType hA i with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (noZ hA i h).elim
  have colXY : ∀ c, IsX (fun i => A i c) ∨ IsY (fun i => A i c) := fun c => by
    rcases colType hA c with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (noZ hT c h).elim
  obtain ⟨r0, hr0⟩ : ∃ r, IsX (A r) := by
    by_contra h
    push_neg at h
    have := Y_unique hA ((rowXY 0).resolve_left (h 0)) ((rowXY 1).resolve_left (h 1))
    exact absurd this (by decide)
  obtain ⟨c0, -, hc0⟩ := twoCol hA r0 hr0
  have hY0 : IsY (fun i => A i c0) := (colXY c0).resolve_left hc0
  have hsub : ∀ r, IsX (A r) → A r c0 = 2 := fun r hr => by
    obtain ⟨c, hc, hcX⟩ := twoCol hA r hr
    have : c = c0 := Y_unique hT ((colXY c).resolve_left hcX) hY0
    rw [← this]
    exact hc
  have h1 : #(univ.filter fun r => IsX (A r)) ≤ 5 := by
    calc #(univ.filter fun r => IsX (A r)) ≤ #(univ.filter fun r => A r c0 = 2) :=
          card_le_card fun r hr => mem_filter.mpr ⟨mem_univ _, hsub r (mem_filter.mp hr).2⟩
      _ = 5 := hY0.2.2.2.1
  have h2 : #(univ.filter fun r => ¬ IsX (A r)) ≤ 1 := card_le_one.mpr fun a ha b hb =>
    Y_unique hA ((rowXY a).resolve_left (mem_filter.mp ha).2)
      ((rowXY b).resolve_left (mem_filter.mp hb).2)
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 17)))
    (p := fun r => IsX (A r))
  rw [card_univ, Fintype.card_fin] at h3
  omega

end Hand

/-- **Main theorem, hand-proof version** (same statement as `no_collineation_order23_fixing_13`,
no `native_decide`). -/
theorem no_collineation_order23_fixing_13_hand {P L : Type*} [Fintype P] [Fintype L]
    (pl : ProjectivePlane P L 26) (σ : Collineation pl) (hσP : σ.toP ^ 23 = 1)
    (hσL : σ.toL ^ 23 = 1) (hf : σ.fixedPts.card = 13) : False :=
  Hand.no_sol (orbit_matrix_exists pl σ hσP hσL hf)

end Plane26
