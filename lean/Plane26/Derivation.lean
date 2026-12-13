import Plane26.Basic
import Plane26.SearchSpec

/-!
# From the collineation to the orbit matrix

Setting: a projective plane `pl` of order `26` and a collineation `σ` with `σ ^ 23 = 1` (on points
and on lines) having exactly `13` fixed points.

* `13` fixed lines; every fixed line carries exactly `4` fixed points and every fixed point lies on
  exactly `4` fixed lines (counting modulo `23`; so the fixed points and lines form a subplane of
  order `3`, but this is not needed).
* A fixed line carries `23` non-fixed points (one orbit); these sets are disjoint. The remaining
  `703 - 13 - 13 · 23 = 391` points lie on no fixed line ("free points"): `17` orbits `Q_l`.
  Dually `17` orbits `M_k` of free lines.
* `A k l = #(m_k ∩ Q_l)` (with representatives `m_k`) satisfies `IsSol A`: row sums `14` and
  `A Aᵀ = 26 I + 10 J` by double counting, columns by duality (`ProjectivePlane.dual`).
-/

open Finset
open scoped Classical

namespace Plane26

instance fact23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-! ## Duality -/

section dual

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

/-- The dual plane: lines become points. -/
def ProjectivePlane.dual (pl : ProjectivePlane P L n) : ProjectivePlane L P n where
  inc ℓ x := pl.inc x ℓ
  line_through ℓ m h := pl.point_on ℓ m h
  point_on x y h := pl.line_through x y h
  card_on_line x := pl.card_through x
  card_through ℓ := pl.card_on_line ℓ
  card_points := pl.card_lines
  card_lines := pl.card_points

/-- The dual collineation. -/
def Collineation.dual {pl : ProjectivePlane P L n} (σ : Collineation pl) : Collineation pl.dual where
  toP := σ.toL
  toL := σ.toP
  inc_iff ℓ x := σ.inc_iff x ℓ

end dual

/-! ## Reindexing sums over orbits -/

lemma sum_reps {α ι : Type*} [Fintype α] [Fintype ι] (g : Equiv.Perm α) {p : ℕ} [NeZero p]
    (S : Finset α) (x : ι → α) (hmem : ∀ i (k : ZMod p), zact g k (x i) ∈ S)
    (hcov : ∀ z ∈ S, ∃! ik : ι × ZMod p, z = zact g ik.2 (x ik.1)) (F : α → ℕ) :
    ∑ z ∈ S, F z = ∑ i, ∑ k : ZMod p, F (zact g k (x i)) := by
  have hinj : ∀ a b : ι × ZMod p, zact g a.2 (x a.1) = zact g b.2 (x b.1) → a = b := by
    intro a b hab
    obtain ⟨c, _, hu⟩ := hcov _ (hmem a.1 a.2)
    exact (hu a rfl).trans (hu b hab).symm
  have himg : (univ : Finset (ι × ZMod p)).image (fun ik => zact g ik.2 (x ik.1)) = S := by
    ext z
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨ik, rfl⟩; exact hmem _ _
    · intro hz
      obtain ⟨ik, h, -⟩ := hcov z hz
      exact ⟨ik, h.symm⟩
  rw [← himg, sum_image (fun a _ b _ h => hinj a b h)]
  exact Fintype.sum_prod_type _

lemma sum_one_orbit {α : Type*} [Fintype α] (g : Equiv.Perm α) {p : ℕ} [NeZero p]
    (S : Finset α) (s : α) (hmem : ∀ k : ZMod p, zact g k s ∈ S)
    (hcov : ∀ z ∈ S, ∃! k : ZMod p, z = zact g k s) (F : α → ℕ) :
    ∑ z ∈ S, F z = ∑ k : ZMod p, F (zact g k s) := by
  have := sum_reps g S (fun _ : Unit => s) (fun _ k => hmem k) (fun z hz => by
    obtain ⟨k, hk, hu⟩ := hcov z hz
    exact ⟨((), k), hk, fun ik h => Prod.ext rfl (hu ik.2 h)⟩) F
  simpa using this

/-! ## The fixed structure -/

section fixed

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26} (σ : Collineation pl)

/-- `1` if incident, else `0`. -/
noncomputable def chi {n : ℕ} (pl : ProjectivePlane P L n) (x : P) (ℓ : L) : ℕ := if pl.inc x ℓ then 1 else 0

/-- Non-fixed points on a line. -/
noncomputable def nfOn (ℓ : L) : Finset P := univ.filter fun x => pl.inc x ℓ ∧ σ.toP x ≠ x

/-- Points on no fixed line. -/
noncomputable def freePts : Finset P := univ.filter fun x => ¬ ∃ ℓ, σ.toL ℓ = ℓ ∧ pl.inc x ℓ

/-- The orbit-matrix entry `#{t : σ^t q ∈ m}`. -/
noncomputable def orbCount (q : P) (m : L) : ℕ := ∑ t : ZMod 23, chi pl (zact σ.toP t q) m

variable (hσP : σ.toP ^ 23 = 1) (hσL : σ.toL ^ 23 = 1) (hf : σ.fixedPts.card = 13)

include hf in
lemma card_fixedLines : σ.fixedLines.card = 13 := by
  rw [← σ.card_fixedPts_eq_card_fixedLines (by norm_num), hf]

include hσP hf in
lemma fixed_on_line_four (ℓ : L) (hℓ : σ.toL ℓ = ℓ) :
    (σ.fixedPts.filter fun x => pl.inc x ℓ).card = 4 := by
  have h := σ.card_fixed_on_line_modEq 23 hσP ℓ hℓ
  have hle : (σ.fixedPts.filter fun x => pl.inc x ℓ).card ≤ 13 := (card_filter_le _ _).trans hf.le
  unfold Nat.ModEq at h
  omega

include hσL hf in
lemma fixed_through_point_four (x : P) (hx : σ.toP x = x) :
    (σ.fixedLines.filter fun ℓ => pl.inc x ℓ).card = 4 :=
  fixed_on_line_four σ.dual hσL (card_fixedLines σ hf) x hx

include hσL hf in
lemma exists_fixed_line (x : P) (hx : σ.toP x = x) : ∃ ℓ, σ.toL ℓ = ℓ ∧ pl.inc x ℓ := by
  have h := fixed_through_point_four σ hσL hf x hx
  obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp (by omega : 0 < (σ.fixedLines.filter fun ℓ => pl.inc x ℓ).card)
  simp only [mem_filter, Collineation.fixedLines, mem_univ, true_and] at hℓ
  exact ⟨ℓ, hℓ⟩

include hσP hf in
lemma exists_fixed_point_on (ℓ : L) (hℓ : σ.toL ℓ = ℓ) : ∃ x, σ.toP x = x ∧ pl.inc x ℓ := by
  have h := fixed_on_line_four σ hσP hf ℓ hℓ
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (σ.fixedPts.filter fun x => pl.inc x ℓ).card)
  simp only [mem_filter, Collineation.fixedPts, mem_univ, true_and] at hx
  exact ⟨x, hx⟩

include hσP hf in
lemma card_nfOn (ℓ : L) (hℓ : σ.toL ℓ = ℓ) : (nfOn σ ℓ).card = 23 := by
  have h4 := fixed_on_line_four σ hσP hf ℓ hℓ
  have h27 := pl.card_on_line ℓ
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun x => pl.inc x ℓ) (fun x => σ.toP x = x)
  have e1 : ((univ.filter fun x => pl.inc x ℓ).filter fun x => σ.toP x = x)
      = σ.fixedPts.filter fun x => pl.inc x ℓ := by
    ext x; simp [Collineation.fixedPts, and_comm]
  have e2 : ((univ.filter fun x => pl.inc x ℓ).filter fun x => ¬ σ.toP x = x) = nfOn σ ℓ := by
    ext x; simp [nfOn]
  rw [e1, e2, h4, h27] at hsplit
  omega

lemma nfOn_disjoint {ℓ ℓ' : L} (hℓ : σ.toL ℓ = ℓ) (hℓ' : σ.toL ℓ' = ℓ') (hne : ℓ ≠ ℓ') :
    Disjoint (nfOn σ ℓ) (nfOn σ ℓ') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [nfOn, mem_filter, mem_univ, true_and] at hx hx'
  exact hx.2 (σ.fixed_point_of_fixed_lines hℓ hℓ' hne hx.1 hx'.1)

include hσL hf in
/-- Splitting a sum over all points: fixed points, non-fixed points on fixed lines, free points. -/
lemma sum_split (F : P → ℕ) :
    ∑ x, F x = ∑ x ∈ σ.fixedPts, F x + ∑ ℓ ∈ σ.fixedLines, ∑ x ∈ nfOn σ ℓ, F x
      + ∑ x ∈ freePts σ, F x := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun x => ∃ ℓ, σ.toL ℓ = ℓ ∧ pl.inc x ℓ)]
  congr 1
  have hOn : (univ.filter fun x => ∃ ℓ, σ.toL ℓ = ℓ ∧ pl.inc x ℓ)
      = σ.fixedPts ∪ σ.fixedLines.biUnion (nfOn σ) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion, Collineation.fixedPts,
      Collineation.fixedLines, nfOn]
    constructor
    · rintro ⟨ℓ, hℓ, hx⟩
      by_cases h : σ.toP x = x
      · exact Or.inl h
      · exact Or.inr ⟨ℓ, hℓ, hx, h⟩
    · rintro (h | ⟨ℓ, hℓ, hx, -⟩)
      · exact exists_fixed_line σ hσL hf x h
      · exact ⟨ℓ, hℓ, hx⟩
  have hdisj : Disjoint σ.fixedPts (σ.fixedLines.biUnion (nfOn σ)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_biUnion, nfOn, mem_filter, mem_univ, true_and] at hx'
    obtain ⟨ℓ, -, -, hnf⟩ := hx'
    simp only [Collineation.fixedPts, mem_filter, mem_univ, true_and] at hx
    exact hnf hx
  rw [hOn, sum_union hdisj, sum_biUnion]
  intro ℓ hℓ ℓ' hℓ' hne
  simp only [Collineation.fixedLines, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hℓ hℓ'
  exact nfOn_disjoint σ hℓ hℓ' hne

include hσP hσL hf in
lemma card_freePts : (freePts σ).card = 391 := by
  have h := sum_split σ hσL hf (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one, Finset.card_univ, pl.card_points, hf] at h
  have hnf : ∑ ℓ ∈ σ.fixedLines, (nfOn σ ℓ).card = 13 * 23 := by
    have := Finset.sum_const_nat (s := σ.fixedLines) (m := 23) (f := fun ℓ => (nfOn σ ℓ).card)
      (fun ℓ hℓ => card_nfOn σ hσP hf ℓ (by simpa [Collineation.fixedLines] using hℓ))
    rw [this, card_fixedLines σ hf]
  rw [hnf] at h
  norm_num at h
  omega

lemma freePts_inv (x : P) (hx : x ∈ freePts σ) : σ.toP x ∈ freePts σ := by
  simp only [freePts, mem_filter, mem_univ, true_and, not_exists, not_and] at hx ⊢
  intro ℓ hℓ hinc
  apply hx ℓ hℓ
  have := (σ.inc_iff x ℓ).mp (by rwa [hℓ])
  exact this

include hσL hf in
lemma freePts_moved (x : P) (hx : x ∈ freePts σ) : σ.toP x ≠ x := by
  intro h
  simp only [freePts, mem_filter, mem_univ, true_and] at hx
  exact hx (exists_fixed_line σ hσL hf x h)

/-- A line through no fixed point. -/
def IsFreeLine (m : L) : Prop := ∀ x, σ.toP x = x → ¬ pl.inc x m

include hσP hf in
/-- A free line meets the non-fixed part of a fixed line once. -/
lemma sum_nfOn_free (ℓ : L) (hℓ : σ.toL ℓ = ℓ) (m : L) (hm : IsFreeLine σ m) :
    ∑ x ∈ nfOn σ ℓ, chi pl x m = 1 := by
  obtain ⟨x0, hx0, hx0ℓ⟩ := exists_fixed_point_on σ hσP hf ℓ hℓ
  have hne : ℓ ≠ m := by rintro rfl; exact hm x0 hx0 hx0ℓ
  obtain ⟨y, ⟨hyℓ, hym⟩, huniq⟩ := pl.point_on ℓ m hne
  have hy : σ.toP y ≠ y := fun h => hm y h hym
  rw [show ∑ x ∈ nfOn σ ℓ, chi pl x m = ((nfOn σ ℓ).filter fun x => pl.inc x m).card by
    rw [Finset.card_filter]; rfl]
  rw [Finset.card_eq_one]
  refine ⟨y, ?_⟩
  ext z
  simp only [nfOn, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨⟨hzℓ, -⟩, hzm⟩; exact huniq z ⟨hzℓ, hzm⟩
  · rintro rfl; exact ⟨⟨hyℓ, hy⟩, hym⟩

include hσL in
/-- Moving a line along its orbit is moving the point back. -/
lemma chi_zact (x : P) (m : L) (s : ZMod 23) :
    chi pl x (zact σ.toL s m) = chi pl (zact σ.toP (-s) x) m := by
  unfold chi
  have h := inc_zact σ (-s) x (zact σ.toL s m)
  rw [← Equiv.Perm.mul_apply, ← zact_add σ.toL hσL, neg_add_cancel, zact_zero] at h
  simp only [Equiv.Perm.one_apply] at h
  rw [if_congr h.symm rfl rfl]

include hσL in
lemma orbit_sum_line (x : P) (m : L) :
    ∑ s : ZMod 23, chi pl x (zact σ.toL s m) = ∑ u : ZMod 23, chi pl (zact σ.toP u x) m := by
  simp only [chi_zact σ hσL]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun s => rfl)

include hσP in
lemma orbit_sum_shift (q : P) (t : ZMod 23) (m : L) :
    ∑ u : ZMod 23, chi pl (zact σ.toP u (zact σ.toP t q)) m
      = ∑ u : ZMod 23, chi pl (zact σ.toP u q) m := by
  have : ∀ u : ZMod 23, zact σ.toP u (zact σ.toP t q) = zact σ.toP (u + t) q := by
    intro u; rw [zact_add σ.toP hσP, Equiv.Perm.mul_apply]
  simp only [this]
  exact Fintype.sum_equiv (Equiv.addRight t) _ _ (fun u => rfl)

/-! ## The orbit matrix of `σ` -/

variable (q : Fin 17 → P) (hq : ∀ l, q l ∈ freePts σ)
  (hqc : ∀ z ∈ freePts σ, ∃! lt : Fin 17 × ZMod 23, z = zact σ.toP lt.2 (q lt.1))

include hσP hq hqc in
lemma sum_free (F : P → ℕ) :
    ∑ x ∈ freePts σ, F x = ∑ l, ∑ t : ZMod 23, F (zact σ.toP t (q l)) :=
  sum_reps σ.toP (freePts σ) q
    (fun l k => zact_mem σ.toP 23 (fun z hz => freePts_inv σ z hz) (hq l) k) hqc F

include hσP hσL hf hq hqc in
/-- Row sums. -/
theorem row_sum (m : L) (hm : IsFreeLine σ m) : ∑ l, orbCount σ (q l) m = 14 := by
  have h := sum_split σ hσL hf (fun x => chi pl x m)
  have h27 : ∑ x, chi pl x m = 27 := by
    rw [show ∑ x, chi pl x m = (univ.filter fun x => pl.inc x m).card by
      rw [Finset.card_filter]; rfl, pl.card_on_line]
  have h0 : ∑ x ∈ σ.fixedPts, chi pl x m = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Collineation.fixedPts, mem_filter, mem_univ, true_and] at hx
    simp [chi, hm x hx]
  have h13 : ∑ ℓ ∈ σ.fixedLines, ∑ x ∈ nfOn σ ℓ, chi pl x m = 13 := by
    have := Finset.sum_const_nat (s := σ.fixedLines) (m := 1)
      (f := fun ℓ => ∑ x ∈ nfOn σ ℓ, chi pl x m)
      (fun ℓ hℓ => sum_nfOn_free σ hσP hf ℓ (by simpa [Collineation.fixedLines] using hℓ) m hm)
    rw [this, card_fixedLines σ hf]
  rw [h27, h0, h13, sum_free σ hσP q hq hqc] at h
  unfold orbCount
  omega

variable (m : Fin 17 → L) (hm : ∀ k, IsFreeLine σ (m k))
  (hmu : ∀ k k' (s : ZMod 23), m k = zact σ.toL s (m k') → k = k' ∧ s = 0)

include hσP hσL hf hq hqc hm hmu in
/-- `A Aᵀ = 26 I + 10 J`. -/
theorem row_gram (k k' : Fin 17) :
    ∑ l, orbCount σ (q l) (m k) * orbCount σ (q l) (m k') = if k = k' then 36 else 10 := by
  -- count pairs (x, s) with x on `m k` and on `σ^s (m k')`
  have hL : ∑ s : ZMod 23, ∑ x, chi pl x (m k) * chi pl x (zact σ.toL s (m k'))
      = if k = k' then 49 else 23 := by
    have e : ∀ s : ZMod 23, ∑ x, chi pl x (m k) * chi pl x (zact σ.toL s (m k'))
        = if k = k' ∧ s = 0 then 27 else 1 := by
      intro s
      have hc := pl.card_points_on (m k) (zact σ.toL s (m k'))
      rw [show ∑ x, chi pl x (m k) * chi pl x (zact σ.toL s (m k'))
          = (univ.filter fun x => pl.inc x (m k) ∧ pl.inc x (zact σ.toL s (m k'))).card by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold chi; split_ifs <;> simp_all, hc]
      have hiff : m k = zact σ.toL s (m k') ↔ (k = k' ∧ s = 0) := by
        constructor
        · exact hmu k k' s
        · rintro ⟨rfl, rfl⟩; rw [zact_zero]; rfl
      simp [hiff]
    simp only [e]
    rcases eq_or_ne k k' with rfl | hkk
    · have : ∀ s : ZMod 23, (if k = k ∧ s = 0 then 27 else 1) = 1 + (if s = 0 then 26 else 0) := by
        intro s; by_cases hs : s = 0 <;> simp [hs]
      rw [Finset.sum_congr rfl fun s _ => this s, Finset.sum_add_distrib,
        Finset.sum_ite_eq' univ (0 : ZMod 23) (fun _ => 26)]
      simp [ZMod.card]
    · simp [hkk, ZMod.card]
  -- the same count, summed over points first
  have hR : ∑ s : ZMod 23, ∑ x, chi pl x (m k) * chi pl x (zact σ.toL s (m k'))
      = ∑ x, chi pl x (m k) * ∑ u : ZMod 23, chi pl (zact σ.toP u x) (m k') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, orbit_sum_line σ hσL]
  rw [hR, sum_split σ hσL hf] at hL
  have h0 : ∑ x ∈ σ.fixedPts, chi pl x (m k) * ∑ u : ZMod 23, chi pl (zact σ.toP u x) (m k') = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Collineation.fixedPts, mem_filter, mem_univ, true_and] at hx
    simp [chi, hm k x hx]
  have h13 : ∑ ℓ ∈ σ.fixedLines, ∑ x ∈ nfOn σ ℓ,
      chi pl x (m k) * ∑ u : ZMod 23, chi pl (zact σ.toP u x) (m k') = 13 := by
    have : ∀ ℓ ∈ σ.fixedLines, ∑ x ∈ nfOn σ ℓ,
        chi pl x (m k) * ∑ u : ZMod 23, chi pl (zact σ.toP u x) (m k') = 1 := by
      intro ℓ hℓ
      have hℓ' : σ.toL ℓ = ℓ := by simpa [Collineation.fixedLines] using hℓ
      have hinv : ∀ z ∈ nfOn σ ℓ, σ.toP z ∈ nfOn σ ℓ := by
        intro z hz
        simp only [nfOn, mem_filter, mem_univ, true_and] at hz ⊢
        refine ⟨?_, fun h => hz.2 (σ.toP.injective h)⟩
        have := (σ.inc_iff z ℓ).mpr hz.1
        rwa [hℓ'] at this
      have hmov : ∀ z ∈ nfOn σ ℓ, σ.toP z ≠ z := by
        intro z hz; simp only [nfOn, mem_filter, mem_univ, true_and] at hz; exact hz.2
      have hone : ∀ x ∈ nfOn σ ℓ, ∑ u : ZMod 23, chi pl (zact σ.toP u x) (m k') = 1 := by
        intro x hx
        rw [← sum_one_orbit σ.toP (nfOn σ ℓ) x (fun u => zact_mem σ.toP 23 hinv hx u)
          (single_orbit σ.toP 23 hσP hinv hmov (card_nfOn σ hσP hf ℓ hℓ') hx)
          (fun z => chi pl z (m k'))]
        exact sum_nfOn_free σ hσP hf ℓ hℓ' (m k') (hm k')
      calc ∑ x ∈ nfOn σ ℓ, chi pl x (m k) * ∑ u : ZMod 23, chi pl (zact σ.toP u x) (m k')
          = ∑ x ∈ nfOn σ ℓ, chi pl x (m k) :=
            Finset.sum_congr rfl fun x hx => by rw [hone x hx, mul_one]
        _ = 1 := sum_nfOn_free σ hσP hf ℓ hℓ' (m k) (hm k)
    rw [Finset.sum_const_nat (s := σ.fixedLines) (m := 1) this, card_fixedLines σ hf]
  rw [h0, h13, sum_free σ hσP q hq hqc] at hL
  have hfree : ∑ l, ∑ t : ZMod 23, chi pl (zact σ.toP t (q l)) (m k) *
      ∑ u : ZMod 23, chi pl (zact σ.toP u (zact σ.toP t (q l))) (m k')
      = ∑ l, orbCount σ (q l) (m k) * orbCount σ (q l) (m k') := by
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [orbit_sum_shift σ hσP, orbCount, Finset.sum_mul]
  rw [hfree] at hL
  split_ifs at hL ⊢ <;> omega

end fixed

/-! ## Transposition through duality -/

section transpose

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26} (σ : Collineation pl)
  (hσL : σ.toL ^ 23 = 1)

include hσL in
lemma orbCount_dual (q : P) (m : L) : orbCount σ.dual m q = orbCount σ q m :=
  orbit_sum_line σ hσL q m

end transpose

/-! ## The orbit matrix exists -/

section existence

variable {P L : Type*} [Fintype P] [Fintype L]

/-- **Derivation.** A collineation of order `23` (`σ ^ 23 = 1` on points and lines) of a plane of
order `26` with exactly `13` fixed points gives a matrix `A` with `IsSol A`. -/
theorem orbit_matrix_exists (pl : ProjectivePlane P L 26) (σ : Collineation pl)
    (hσP : σ.toP ^ 23 = 1) (hσL : σ.toL ^ 23 = 1) (hf : σ.fixedPts.card = 13) :
    ∃ A, IsSol A := by
  have hfL : σ.dual.fixedPts.card = 13 := card_fixedLines σ hf
  obtain ⟨r, q, hr, hq, hqc⟩ := exists_reps_on σ.toP 23 hσP (freePts σ)
    (fun z hz => freePts_inv σ z hz) (fun z hz => freePts_moved σ hσL hf z hz)
  rw [card_freePts σ hσP hσL hf] at hr
  obtain rfl : r = 17 := by omega
  obtain ⟨r', m, hr', hm, hmc⟩ := exists_reps_on σ.dual.toP 23 hσL (freePts σ.dual)
    (fun z hz => freePts_inv σ.dual z hz) (fun z hz => freePts_moved σ.dual hσP hfL z hz)
  rw [card_freePts σ.dual hσL hσP hfL] at hr'
  obtain rfl : r' = 17 := by omega
  have hmfree : ∀ k, IsFreeLine σ (m k) := by
    intro k x hx hinc
    have := hm k
    simp only [freePts, mem_filter, mem_univ, true_and] at this
    exact this ⟨x, hx, hinc⟩
  have hqfree : ∀ l, IsFreeLine σ.dual (q l) := by
    intro l ℓ hℓ hinc
    have := hq l
    simp only [freePts, mem_filter, mem_univ, true_and] at this
    exact this ⟨ℓ, hℓ, hinc⟩
  have hmu : ∀ k k' (s : ZMod 23), m k = zact σ.toL s (m k') → k = k' ∧ s = 0 := by
    intro k k' s h
    obtain ⟨c, -, hu⟩ := hmc (m k) (hm k)
    have h1 := hu (k, 0) (by show m k = zact σ.dual.toP 0 (m k); rw [zact_zero]; rfl)
    have h2 := hu (k', s) h
    have := h2.trans h1.symm
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2⟩
  have hqu : ∀ l l' (s : ZMod 23), q l = zact σ.toP s (q l') → l = l' ∧ s = 0 := by
    intro l l' s h
    obtain ⟨c, -, hu⟩ := hqc (q l) (hq l)
    have h1 := hu (l, 0) (by show q l = zact σ.toP 0 (q l); rw [zact_zero]; rfl)
    have h2 := hu (l', s) h
    have := h2.trans h1.symm
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2⟩
  refine ⟨fun k l => orbCount σ (q l) (m k), fun k => ?_, fun l => ?_, fun k k' => ?_,
    fun l l' => ?_⟩
  · exact row_sum σ hσP hσL hf q hq hqc (m k) (hmfree k)
  · have := row_sum σ.dual hσL hσP hfL m hm hmc (q l) (hqfree l)
    simpa only [orbCount_dual σ hσL] using this
  · exact row_gram σ hσP hσL hf q hq hqc m hmfree hmu k k'
  · have := row_gram σ.dual hσL hσP hfL m hm hmc q hqfree hqu l l'
    simpa only [orbCount_dual σ hσL] using this

end existence

end Plane26
