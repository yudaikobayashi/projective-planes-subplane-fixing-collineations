import Plane26.Derivation
import Plane26.Band

/-!
# Theorem 1.4 from the collineation

General form of `Plane26.Derivation` (Lemmas `l:fixed` and `l:orbit` of the paper), for a plane of
order `n` and a collineation `σ` of prime order `p = n - m` fixing a subplane of order `m ≥ 2`
pointwise, combined with `Band.no_row`.

* `BandPlane.fixedPts_eq` (Lemma `l:fixed`, for points): the fixed points of `σ` are exactly the
  points of the subplane.
* `BandPlane.orbit_matrix` (Lemma `l:orbit`): if `σ ^ p = 1` on points and lines, `n = m + p`,
  `σ` has `m² + m + 1` fixed points and `m² + m < p`, there is a `v × v` matrix `A`, `v = n - m²`, with
  row and column sums `K = n - m² - m`, `A Aᵀ = Aᵀ A = n I + λ J`, `λ = n - (m + 1)²`.
* `BandPlane.no_collineation` (Theorem 1.4): for `m ≥ 2`, `(m+1)² < n < (m+2)² - 1` and `p = n - m`
  prime, no collineation of order `p` fixes a subplane of order `m` pointwise.
-/

open Finset
open scoped Classical

namespace Plane26

namespace BandPlane

variable {P L : Type*} [Fintype P] [Fintype L]

/-! ## Definitions -/

section defs

variable {n : ℕ} {pl : ProjectivePlane P L n} (σ : Collineation pl)

/-- Non-fixed points on a line. -/
noncomputable def nfOn (ℓ : L) : Finset P := univ.filter fun x => pl.inc x ℓ ∧ σ.toP x ≠ x

/-- Points on no fixed line. -/
noncomputable def freePts : Finset P := univ.filter fun x => ¬ ∃ ℓ, σ.toL ℓ = ℓ ∧ pl.inc x ℓ

/-- The orbit-matrix entry `#{t : σ^t q ∈ g}`. -/
noncomputable def orbCount (p : ℕ) [NeZero p] (q : P) (g : L) : ℕ :=
  ∑ t : ZMod p, chi pl (zact σ.toP t q) g

/-- A line through no fixed point. -/
def IsFreeLine (g : L) : Prop := ∀ x, σ.toP x = x → ¬ pl.inc x g

end defs

/-! ## The fixed structure -/

section fixed

variable {n : ℕ} {pl : ProjectivePlane P L n} (σ : Collineation pl) (m p : ℕ) [hp : Fact p.Prime]
  (hn : n = m + p) (hm : 2 ≤ m) (hmp : m ^ 2 + m < p)
  (hσP : σ.toP ^ p = 1) (hσL : σ.toL ^ p = 1) (hf : σ.fixedPts.card = m ^ 2 + m + 1)

include hn hf in
lemma card_fixedLines : σ.fixedLines.card = m ^ 2 + m + 1 := by
  have := hp.out.two_le
  rw [← σ.card_fixedPts_eq_card_fixedLines (by omega), hf]

include hn hm hmp hσP hf in
lemma fixed_on_line (ℓ : L) (hℓ : σ.toL ℓ = ℓ) :
    (σ.fixedPts.filter fun x => pl.inc x ℓ).card = m + 1 := by
  have h := (σ.card_fixed_on_line_modEq p hσP ℓ hℓ).symm
  set c := (σ.fixedPts.filter fun x => pl.inc x ℓ).card
  have hc : c ≤ m ^ 2 + m + 1 := (card_filter_le _ _).trans hf.le
  have hm1 : m + 1 < p := by nlinarith
  have hle : c ≤ n + 1 := by omega
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp h
  have hpos : 0 < n + 1 - c := by omega
  have hlt : n + 1 - c < 2 * p := by omega
  rcases k with _ | _ | k
  · omega
  · omega
  · nlinarith

include hn hm hmp hσL hf in
lemma fixed_through_point (x : P) (hx : σ.toP x = x) :
    (σ.fixedLines.filter fun ℓ => pl.inc x ℓ).card = m + 1 :=
  fixed_on_line σ.dual m p hn hm hmp hσL (card_fixedLines σ m p hn hf) x hx

include hn hm hmp hσL hf in
lemma exists_fixed_line (x : P) (hx : σ.toP x = x) : ∃ ℓ, σ.toL ℓ = ℓ ∧ pl.inc x ℓ := by
  have h := fixed_through_point σ m p hn hm hmp hσL hf x hx
  obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp (by omega : 0 < (σ.fixedLines.filter fun ℓ => pl.inc x ℓ).card)
  simp only [mem_filter, Collineation.fixedLines, mem_univ, true_and] at hℓ
  exact ⟨ℓ, hℓ⟩

include hn hm hmp hσP hf in
lemma exists_fixed_point_on (ℓ : L) (hℓ : σ.toL ℓ = ℓ) : ∃ x, σ.toP x = x ∧ pl.inc x ℓ := by
  have h := fixed_on_line σ m p hn hm hmp hσP hf ℓ hℓ
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (σ.fixedPts.filter fun x => pl.inc x ℓ).card)
  simp only [mem_filter, Collineation.fixedPts, mem_univ, true_and] at hx
  exact ⟨x, hx⟩

include hn hm hmp hσP hf in
lemma card_nfOn (ℓ : L) (hℓ : σ.toL ℓ = ℓ) : (nfOn σ ℓ).card = p := by
  have h4 := fixed_on_line σ m p hn hm hmp hσP hf ℓ hℓ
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

include hn hm hmp hσL hf in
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
      · exact exists_fixed_line σ m p hn hm hmp hσL hf x h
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

include hn hm hmp hσP hσL hf in
lemma card_freePts : (freePts σ).card = p * (n - m ^ 2) := by
  have h := sum_split σ m p hn hm hmp hσL hf (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one, Finset.card_univ, pl.card_points, hf] at h
  have hnf : ∑ ℓ ∈ σ.fixedLines, (nfOn σ ℓ).card = (m ^ 2 + m + 1) * p := by
    have := Finset.sum_const_nat (s := σ.fixedLines) (m := p) (f := fun ℓ => (nfOn σ ℓ).card)
      (fun ℓ hℓ => card_nfOn σ m p hn hm hmp hσP hf ℓ (by simpa [Collineation.fixedLines] using hℓ))
    rw [this, card_fixedLines σ m p hn hf]
  rw [hnf] at h
  have hle : m ^ 2 ≤ n := by omega
  subst hn
  zify [hle] at h ⊢
  linear_combination -h

lemma freePts_inv (x : P) (hx : x ∈ freePts σ) : σ.toP x ∈ freePts σ := by
  simp only [freePts, mem_filter, mem_univ, true_and, not_exists, not_and] at hx ⊢
  intro ℓ hℓ hinc
  apply hx ℓ hℓ
  have := (σ.inc_iff x ℓ).mp (by rwa [hℓ])
  exact this

include hn hm hmp hσL hf in
lemma freePts_moved (x : P) (hx : x ∈ freePts σ) : σ.toP x ≠ x := by
  intro h
  simp only [freePts, mem_filter, mem_univ, true_and] at hx
  exact hx (exists_fixed_line σ m p hn hm hmp hσL hf x h)

include hn hm hmp hσP hf in
/-- A free line meets the non-fixed part of a fixed line once. -/
lemma sum_nfOn_free (ℓ : L) (hℓ : σ.toL ℓ = ℓ) (g : L) (hg : IsFreeLine σ g) :
    ∑ x ∈ nfOn σ ℓ, chi pl x g = 1 := by
  obtain ⟨x0, hx0, hx0ℓ⟩ := exists_fixed_point_on σ m p hn hm hmp hσP hf ℓ hℓ
  have hne : ℓ ≠ g := by rintro rfl; exact hg x0 hx0 hx0ℓ
  obtain ⟨y, ⟨hyℓ, hyg⟩, huniq⟩ := pl.point_on ℓ g hne
  have hy : σ.toP y ≠ y := fun h => hg y h hyg
  rw [show ∑ x ∈ nfOn σ ℓ, chi pl x g = ((nfOn σ ℓ).filter fun x => pl.inc x g).card by
    rw [Finset.card_filter]; rfl]
  rw [Finset.card_eq_one]
  refine ⟨y, ?_⟩
  ext z
  simp only [nfOn, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨⟨hzℓ, -⟩, hzg⟩; exact huniq z ⟨hzℓ, hzg⟩
  · rintro rfl; exact ⟨⟨hyℓ, hy⟩, hyg⟩

include hσL in
/-- Moving a line along its orbit is moving the point back. -/
lemma chi_zact (x : P) (g : L) (s : ZMod p) :
    chi pl x (zact σ.toL s g) = chi pl (zact σ.toP (-s) x) g := by
  unfold chi
  have h := inc_zact σ (-s) x (zact σ.toL s g)
  rw [← Equiv.Perm.mul_apply, ← zact_add σ.toL hσL, neg_add_cancel, zact_zero] at h
  simp only [Equiv.Perm.one_apply] at h
  rw [if_congr h.symm rfl rfl]

include hσL in
lemma orbit_sum_line (x : P) (g : L) :
    ∑ s : ZMod p, chi pl x (zact σ.toL s g) = ∑ u : ZMod p, chi pl (zact σ.toP u x) g := by
  simp only [chi_zact σ p hσL]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun s => rfl)

include hσP in
lemma orbit_sum_shift (q : P) (t : ZMod p) (g : L) :
    ∑ u : ZMod p, chi pl (zact σ.toP u (zact σ.toP t q)) g
      = ∑ u : ZMod p, chi pl (zact σ.toP u q) g := by
  have : ∀ u : ZMod p, zact σ.toP u (zact σ.toP t q) = zact σ.toP (u + t) q := by
    intro u; rw [zact_add σ.toP hσP, Equiv.Perm.mul_apply]
  simp only [this]
  exact Fintype.sum_equiv (Equiv.addRight t) _ _ (fun u => rfl)

/-! ## The orbit matrix of `σ` -/

variable {r : ℕ} (q : Fin r → P) (hq : ∀ l, q l ∈ freePts σ)
  (hqc : ∀ z ∈ freePts σ, ∃! lt : Fin r × ZMod p, z = zact σ.toP lt.2 (q lt.1))

include hq hqc in
lemma sum_free (F : P → ℕ) :
    ∑ x ∈ freePts σ, F x = ∑ l, ∑ t : ZMod p, F (zact σ.toP t (q l)) :=
  sum_reps σ.toP (freePts σ) q
    (fun l k => zact_mem σ.toP p (fun z hz => freePts_inv σ z hz) (hq l) k) hqc F

include hn hm hmp hσP hσL hf hq hqc in
/-- Row sums. -/
theorem row_sum (g : L) (hg : IsFreeLine σ g) : ∑ l, orbCount σ p (q l) g = n - m ^ 2 - m := by
  have h := sum_split σ m p hn hm hmp hσL hf (fun x => chi pl x g)
  have h27 : ∑ x, chi pl x g = n + 1 := by
    rw [show ∑ x, chi pl x g = (univ.filter fun x => pl.inc x g).card by
      rw [Finset.card_filter]; rfl, pl.card_on_line]
  have h0 : ∑ x ∈ σ.fixedPts, chi pl x g = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Collineation.fixedPts, mem_filter, mem_univ, true_and] at hx
    simp [chi, hg x hx]
  have h13 : ∑ ℓ ∈ σ.fixedLines, ∑ x ∈ nfOn σ ℓ, chi pl x g = m ^ 2 + m + 1 := by
    have := Finset.sum_const_nat (s := σ.fixedLines) (m := 1)
      (f := fun ℓ => ∑ x ∈ nfOn σ ℓ, chi pl x g)
      (fun ℓ hℓ => sum_nfOn_free σ m p hn hm hmp hσP hf ℓ
        (by simpa [Collineation.fixedLines] using hℓ) g hg)
    rw [this, card_fixedLines σ m p hn hf, mul_one]
  rw [h27, h0, h13, sum_free σ p q hq hqc] at h
  unfold orbCount
  omega

variable (g : Fin r → L) (hg : ∀ k, IsFreeLine σ (g k))
  (hgu : ∀ k k' (s : ZMod p), g k = zact σ.toL s (g k') → k = k' ∧ s = 0)

include hn hm hmp hσP hσL hf hq hqc hg hgu in
/-- `A Aᵀ = n I + λ J`. -/
theorem row_gram (k k' : Fin r) :
    ∑ l, orbCount σ p (q l) (g k) * orbCount σ p (q l) (g k')
      = if k = k' then n + (n - (m + 1) ^ 2) else n - (m + 1) ^ 2 := by
  -- count pairs (x, s) with x on `g k` and on `σ^s (g k')`
  have hL : ∑ s : ZMod p, ∑ x, chi pl x (g k) * chi pl x (zact σ.toL s (g k'))
      = if k = k' then n + p else p := by
    have e : ∀ s : ZMod p, ∑ x, chi pl x (g k) * chi pl x (zact σ.toL s (g k'))
        = if k = k' ∧ s = 0 then n + 1 else 1 := by
      intro s
      have hc := pl.card_points_on (g k) (zact σ.toL s (g k'))
      rw [show ∑ x, chi pl x (g k) * chi pl x (zact σ.toL s (g k'))
          = (univ.filter fun x => pl.inc x (g k) ∧ pl.inc x (zact σ.toL s (g k'))).card by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold chi; split_ifs <;> simp_all, hc]
      have hiff : g k = zact σ.toL s (g k') ↔ (k = k' ∧ s = 0) := by
        constructor
        · exact hgu k k' s
        · rintro ⟨rfl, rfl⟩; rw [zact_zero]; rfl
      simp [hiff]
    simp only [e]
    rcases eq_or_ne k k' with rfl | hkk
    · have : ∀ s : ZMod p, (if k = k ∧ s = 0 then n + 1 else 1) = 1 + (if s = 0 then n else 0) := by
        intro s; by_cases hs : s = 0 <;> simp [hs, add_comm]
      rw [Finset.sum_congr rfl fun s _ => this s, Finset.sum_add_distrib,
        Finset.sum_ite_eq' univ (0 : ZMod p) (fun _ => n)]
      simp [ZMod.card, add_comm]
    · simp [hkk, ZMod.card]
  -- the same count, summed over points first
  have hR : ∑ s : ZMod p, ∑ x, chi pl x (g k) * chi pl x (zact σ.toL s (g k'))
      = ∑ x, chi pl x (g k) * ∑ u : ZMod p, chi pl (zact σ.toP u x) (g k') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, orbit_sum_line σ p hσL]
  rw [hR, sum_split σ m p hn hm hmp hσL hf] at hL
  have h0 : ∑ x ∈ σ.fixedPts, chi pl x (g k) * ∑ u : ZMod p, chi pl (zact σ.toP u x) (g k') = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Collineation.fixedPts, mem_filter, mem_univ, true_and] at hx
    simp [chi, hg k x hx]
  have h13 : ∑ ℓ ∈ σ.fixedLines, ∑ x ∈ nfOn σ ℓ,
      chi pl x (g k) * ∑ u : ZMod p, chi pl (zact σ.toP u x) (g k') = m ^ 2 + m + 1 := by
    have : ∀ ℓ ∈ σ.fixedLines, ∑ x ∈ nfOn σ ℓ,
        chi pl x (g k) * ∑ u : ZMod p, chi pl (zact σ.toP u x) (g k') = 1 := by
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
      have hone : ∀ x ∈ nfOn σ ℓ, ∑ u : ZMod p, chi pl (zact σ.toP u x) (g k') = 1 := by
        intro x hx
        rw [← sum_one_orbit σ.toP (nfOn σ ℓ) x (fun u => zact_mem σ.toP p hinv hx u)
          (single_orbit σ.toP p hσP hinv hmov (card_nfOn σ m p hn hm hmp hσP hf ℓ hℓ') hx)
          (fun z => chi pl z (g k'))]
        exact sum_nfOn_free σ m p hn hm hmp hσP hf ℓ hℓ' (g k') (hg k')
      calc ∑ x ∈ nfOn σ ℓ, chi pl x (g k) * ∑ u : ZMod p, chi pl (zact σ.toP u x) (g k')
          = ∑ x ∈ nfOn σ ℓ, chi pl x (g k) :=
            Finset.sum_congr rfl fun x hx => by rw [hone x hx, mul_one]
        _ = 1 := sum_nfOn_free σ m p hn hm hmp hσP hf ℓ hℓ' (g k) (hg k)
    rw [Finset.sum_const_nat (s := σ.fixedLines) (m := 1) this, card_fixedLines σ m p hn hf,
      mul_one]
  rw [h0, h13, sum_free σ p q hq hqc] at hL
  have hfree : ∑ l, ∑ t : ZMod p, chi pl (zact σ.toP t (q l)) (g k) *
      ∑ u : ZMod p, chi pl (zact σ.toP u (zact σ.toP t (q l))) (g k')
      = ∑ l, orbCount σ p (q l) (g k) * orbCount σ p (q l) (g k') := by
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [orbit_sum_shift σ p hσP, orbCount, Finset.sum_mul]
  rw [hfree] at hL
  have e1 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
  split_ifs at hL ⊢ <;> omega

end fixed

/-! ## The orbit matrix exists (Lemma `l:orbit`) -/

section existence

/-- **Lemma `l:orbit`.** Let `σ` be a collineation of a plane of order `n` with `σ ^ p = 1` on points
and lines, `p` prime, `n = m + p`, `m ≥ 2`, `m² + m < p` (that is, `(m + 1)² ≤ n`), having
`m² + m + 1` fixed points. Then there is a `v × v` matrix `A` (`v = n - m²`) of natural numbers with
all row and column sums `n - m² - m` and `A Aᵀ = Aᵀ A = n I + λ J`, `λ = n - (m + 1)²`. -/
theorem orbit_matrix {n : ℕ} (pl : ProjectivePlane P L n) (σ : Collineation pl) (m p : ℕ)
    [Fact p.Prime] (hn : n = m + p) (hm : 2 ≤ m) (hmp : m ^ 2 + m < p)
    (hσP : σ.toP ^ p = 1) (hσL : σ.toL ^ p = 1) (hf : σ.fixedPts.card = m ^ 2 + m + 1) :
    ∃ A : Fin (n - m ^ 2) → Fin (n - m ^ 2) → ℕ,
      (∀ k, ∑ l, A k l = n - m ^ 2 - m) ∧ (∀ l, ∑ k, A k l = n - m ^ 2 - m) ∧
      (∀ k k', ∑ l, A k l * A k' l = if k = k' then n + (n - (m + 1) ^ 2) else n - (m + 1) ^ 2) ∧
      (∀ l l', ∑ k, A k l * A k l' = if l = l' then n + (n - (m + 1) ^ 2) else n - (m + 1) ^ 2) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hfL : σ.dual.fixedPts.card = m ^ 2 + m + 1 := card_fixedLines σ m p hn hf
  obtain ⟨r, q, hr, hq, hqc⟩ := exists_reps_on σ.toP p hσP (freePts σ)
    (fun z hz => freePts_inv σ z hz) (fun z hz => freePts_moved σ m p hn hm hmp hσL hf z hz)
  rw [card_freePts σ m p hn hm hmp hσP hσL hf, mul_comm] at hr
  obtain rfl : r = n - m ^ 2 := Nat.eq_of_mul_eq_mul_left hp0 hr
  obtain ⟨r', g, hr', hg, hgc⟩ := exists_reps_on σ.dual.toP p hσL (freePts σ.dual)
    (fun z hz => freePts_inv σ.dual z hz)
    (fun z hz => freePts_moved σ.dual m p hn hm hmp hσP hfL z hz)
  rw [card_freePts σ.dual m p hn hm hmp hσL hσP hfL, mul_comm] at hr'
  obtain rfl : r' = n - m ^ 2 := Nat.eq_of_mul_eq_mul_left hp0 hr'
  have hgfree : ∀ k, IsFreeLine σ (g k) := by
    intro k x hx hinc
    have := hg k
    simp only [freePts, mem_filter, mem_univ, true_and] at this
    exact this ⟨x, hx, hinc⟩
  have hqfree : ∀ l, IsFreeLine σ.dual (q l) := by
    intro l ℓ hℓ hinc
    have := hq l
    simp only [freePts, mem_filter, mem_univ, true_and] at this
    exact this ⟨ℓ, hℓ, hinc⟩
  have hgu : ∀ k k' (s : ZMod p), g k = zact σ.toL s (g k') → k = k' ∧ s = 0 := by
    intro k k' s h
    obtain ⟨c, -, hu⟩ := hgc (g k) (hg k)
    have h1 := hu (k, 0) (by show g k = zact σ.dual.toP 0 (g k); rw [zact_zero]; rfl)
    have h2 := hu (k', s) h
    have := h2.trans h1.symm
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2⟩
  have hqu : ∀ l l' (s : ZMod p), q l = zact σ.toP s (q l') → l = l' ∧ s = 0 := by
    intro l l' s h
    obtain ⟨c, -, hu⟩ := hqc (q l) (hq l)
    have h1 := hu (l, 0) (by show q l = zact σ.toP 0 (q l); rw [zact_zero]; rfl)
    have h2 := hu (l', s) h
    have := h2.trans h1.symm
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2⟩
  have hdual : ∀ (x : P) (ℓ : L), orbCount σ.dual p ℓ x = orbCount σ p x ℓ :=
    fun x ℓ => orbit_sum_line σ p hσL x ℓ
  refine ⟨fun k l => orbCount σ p (q l) (g k), fun k => ?_, fun l => ?_, fun k k' => ?_,
    fun l l' => ?_⟩
  · exact row_sum σ m p hn hm hmp hσP hσL hf q hq hqc (g k) (hgfree k)
  · have := row_sum σ.dual m p hn hm hmp hσL hσP hfL g hg hgc (q l) (hqfree l)
    simpa only [hdual] using this
  · exact row_gram σ m p hn hm hmp hσP hσL hf q hq hqc g hgfree hgu k k'
  · have := row_gram σ.dual m p hn hm hmp hσL hσP hfL g hg hgc q hqfree hqu l l'
    simpa only [hdual] using this

end existence

/-! ## Subplanes (Lemma `l:fixed`) -/

section subplane

variable {n : ℕ} (pl : ProjectivePlane P L n)

/-- `S` and `T`, with the induced incidence, form a projective plane of order `m`. -/
def IsSubplane (S : Finset P) (T : Finset L) (m : ℕ) : Prop :=
  ∃ sub : ProjectivePlane {x // x ∈ S} {ℓ // ℓ ∈ T} m, ∀ x ℓ, sub.inc x ℓ ↔ pl.inc x.1 ℓ.1

variable {pl} {S : Finset P} {T : Finset L} {m : ℕ}

lemma IsSubplane.card_S (hS : IsSubplane pl S T m) : S.card = m ^ 2 + m + 1 := by
  obtain ⟨sub, -⟩ := hS
  have := sub.card_points
  rwa [Fintype.card_coe] at this

lemma IsSubplane.card_T (hS : IsSubplane pl S T m) : T.card = m ^ 2 + m + 1 := by
  obtain ⟨sub, -⟩ := hS
  have := sub.card_lines
  rwa [Fintype.card_coe] at this

lemma IsSubplane.card_on (hS : IsSubplane pl S T m) {ℓ : L} (hℓ : ℓ ∈ T) :
    (S.filter fun x => pl.inc x ℓ).card = m + 1 := by
  obtain ⟨sub, hinc⟩ := hS
  calc (S.filter fun x => pl.inc x ℓ).card
      = ((univ.filter fun x : {x // x ∈ S} => sub.inc x ⟨ℓ, hℓ⟩).map
          (Function.Embedding.subtype _)).card := by
        congr 1
        ext x
        simp only [mem_filter, mem_map, mem_univ, true_and, Function.Embedding.coe_subtype, hinc]
        constructor
        · rintro ⟨hx, hi⟩; exact ⟨⟨x, hx⟩, hi, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    _ = m + 1 := by rw [card_map]; exact sub.card_on_line _

lemma IsSubplane.card_through (hS : IsSubplane pl S T m) {x : P} (hx : x ∈ S) :
    (T.filter fun ℓ => pl.inc x ℓ).card = m + 1 := by
  obtain ⟨sub, hinc⟩ := hS
  calc (T.filter fun ℓ => pl.inc x ℓ).card
      = ((univ.filter fun ℓ : {ℓ // ℓ ∈ T} => sub.inc ⟨x, hx⟩ ℓ).map
          (Function.Embedding.subtype _)).card := by
        congr 1
        ext ℓ
        simp only [mem_filter, mem_map, mem_univ, true_and, Function.Embedding.coe_subtype, hinc]
        constructor
        · rintro ⟨hℓ, hi⟩; exact ⟨⟨ℓ, hℓ⟩, hi, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    _ = m + 1 := by rw [card_map]; exact sub.card_through _

/-- The line through two points of the subplane is a line of the subplane. -/
lemma IsSubplane.mem_T (hS : IsSubplane pl S T m) {x y : P} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) {g : L} (hxg : pl.inc x g) (hyg : pl.inc y g) : g ∈ T := by
  obtain ⟨sub, hinc⟩ := hS
  obtain ⟨ℓ, ⟨h1, h2⟩, -⟩ := sub.line_through ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hxy (congrArg Subtype.val h))
  rw [hinc] at h1 h2
  obtain ⟨g', -, hu⟩ := pl.line_through x y hxy
  rw [(hu g ⟨hxg, hyg⟩).trans (hu ℓ.1 ⟨h1, h2⟩).symm]
  exact ℓ.2

/-- Any line carries at most `m + 1` points of the subplane. -/
lemma IsSubplane.card_on_le (hS : IsSubplane pl S T m) (g : L) :
    (S.filter fun x => pl.inc x g).card ≤ m + 1 := by
  by_cases h : 1 < (S.filter fun x => pl.inc x g).card
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h
    simp only [mem_filter] at hx hy
    rw [hS.card_on (hS.mem_T hx.1 hy.1 hxy hx.2 hy.2)]
  · omega

/-- For `m ≥ 2`, some point of the subplane lies on neither of two given lines. -/
lemma IsSubplane.exists_off (hS : IsSubplane pl S T m) (hm : 2 ≤ m) (ℓ g : L) :
    ∃ w ∈ S, ¬ pl.inc w ℓ ∧ ¬ pl.inc w g := by
  by_contra hcon
  have hsub : S ⊆ (S.filter fun x => pl.inc x ℓ) ∪ (S.filter fun x => pl.inc x g) := by
    intro w hw
    by_cases h1 : pl.inc w ℓ
    · exact mem_union_left _ (mem_filter.mpr ⟨hw, h1⟩)
    · by_cases h2 : pl.inc w g
      · exact mem_union_right _ (mem_filter.mpr ⟨hw, h2⟩)
      · exact absurd ⟨w, hw, h1, h2⟩ hcon
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have h1 := hS.card_on_le ℓ
  have h2 := hS.card_on_le g
  rw [hS.card_S] at h
  nlinarith

/-- A point of the subplane is off some line of the subplane. -/
lemma IsSubplane.exists_T_off (hS : IsSubplane pl S T m) (hm : 1 ≤ m) {x : P} (hx : x ∈ S) :
    ∃ ℓ ∈ T, ¬ pl.inc x ℓ := by
  have h1 := hS.card_through hx
  have h2 := hS.card_T
  obtain ⟨ℓ, hℓ, hn⟩ := exists_mem_notMem_of_card_lt_card
    (s := T.filter fun ℓ => pl.inc x ℓ) (t := T) (by nlinarith)
  exact ⟨ℓ, hℓ, fun h => hn (mem_filter.mpr ⟨hℓ, h⟩)⟩

variable (σ : Collineation pl) (hfix : ∀ x ∈ S, σ.toP x = x)
include hfix

/-- The lines of a pointwise fixed subplane are fixed. -/
lemma IsSubplane.T_fixed (hS : IsSubplane pl S T m) (hm : 1 ≤ m) {ℓ : L} (hℓ : ℓ ∈ T) :
    σ.toL ℓ = ℓ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
    (by rw [hS.card_on hℓ]; omega : 1 < (S.filter fun x => pl.inc x ℓ).card)
  simp only [mem_filter] at hx hy
  exact σ.fixed_line_of_fixed_points (hfix x hx.1) (hfix y hy.1) hxy hx.2 hy.2

/-- If all points of a line of the subplane are fixed, `σ` is the identity on points. -/
lemma IsSubplane.toP_eq_one (hS : IsSubplane pl S T m) (hm : 2 ≤ m) {ℓ : L}
    (hall : ∀ z, pl.inc z ℓ → σ.toP z = z) : σ.toP = 1 := by
  -- every line through a fixed point off `ℓ` is fixed
  have hlines : ∀ u, σ.toP u = u → ¬ pl.inc u ℓ → ∀ h, pl.inc u h → σ.toL h = h := by
    intro u hu huℓ h huh
    have hne : h ≠ ℓ := by rintro rfl; exact huℓ huh
    obtain ⟨y, ⟨hyh, hyℓ⟩, -⟩ := pl.point_on h ℓ hne
    have huy : u ≠ y := by rintro rfl; exact huℓ hyℓ
    exact σ.fixed_line_of_fixed_points hu (hall y hyℓ) huy huh hyh
  refine Equiv.ext fun z => ?_
  rw [Equiv.Perm.one_apply]
  by_cases hz : pl.inc z ℓ
  · exact hall z hz
  obtain ⟨h0, hh0⟩ : ∃ h, pl.inc z h := by
    have := pl.card_through z
    obtain ⟨h, hh⟩ := Finset.card_pos.mp (by omega : 0 < (univ.filter fun h => pl.inc z h).card)
    exact ⟨h, (mem_filter.mp hh).2⟩
  obtain ⟨u, huS, huℓ, huh0⟩ := hS.exists_off hm ℓ h0
  have hzu : z ≠ u := by rintro rfl; exact huh0 hh0
  obtain ⟨g, ⟨hzg, hug⟩, -⟩ := pl.line_through z u hzu
  obtain ⟨w, hwS, hwℓ, hwg⟩ := hS.exists_off hm ℓ g
  have hzw : z ≠ w := by rintro rfl; exact hwg hzg
  obtain ⟨g', ⟨hzg', hwg'⟩, -⟩ := pl.line_through z w hzw
  have hgg' : g ≠ g' := by rintro rfl; exact hwg hwg'
  exact σ.fixed_point_of_fixed_lines (hlines u (hfix u huS) huℓ g hug)
    (hlines w (hfix w hwS) hwℓ g' hwg') hgg' hzg hzg'

variable (p : ℕ) [Fact p.Prime] (hn : n = m + p) (hσ : σ.toP ^ p = 1) (hσ1 : σ.toP ≠ 1)
include hn hσ hσ1

/-- A fixed point on a line of the subplane belongs to the subplane. -/
lemma IsSubplane.mem_S_of_fixed (hS : IsSubplane pl S T m) (hm : 2 ≤ m) {ℓ : L} (hℓ : ℓ ∈ T)
    {x : P} (hx : σ.toP x = x) (hxℓ : pl.inc x ℓ) : x ∈ S := by
  by_contra hxS
  have hℓf := hS.T_fixed σ hfix (by omega) hℓ
  have h := σ.card_fixed_on_line_modEq p hσ ℓ hℓf
  set c := (σ.fixedPts.filter fun y => pl.inc y ℓ).card with hc
  have hsub : (S.filter fun y => pl.inc y ℓ) ⊂ σ.fixedPts.filter fun y => pl.inc y ℓ := by
    refine ⟨fun y hy => ?_, fun h' => ?_⟩
    · simp only [mem_filter, Collineation.fixedPts, mem_univ, true_and] at hy ⊢
      exact ⟨hfix y hy.1, hy.2⟩
    · have : x ∈ σ.fixedPts.filter fun y => pl.inc y ℓ := by
        simp only [mem_filter, Collineation.fixedPts, mem_univ, true_and]; exact ⟨hx, hxℓ⟩
      exact hxS (mem_filter.mp (h' this)).1
  have hlt : m + 1 < c := by rw [← hS.card_on hℓ]; exact card_lt_card hsub
  have hsub2 : (σ.fixedPts.filter fun y => pl.inc y ℓ) ⊆ univ.filter fun y => pl.inc y ℓ := by
    intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy.2
  have hle : c ≤ n + 1 := (card_le_card hsub2).trans_eq (pl.card_on_line ℓ)
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp h.symm
  have hk0 : k = 0 := by
    rcases k with _ | k
    · rfl
    · have hlt2 : n + 1 - c < p := by omega
      rw [hk] at hlt2; nlinarith
  have hcn : c = n + 1 := by subst hk0; omega
  apply hσ1
  apply hS.toP_eq_one σ hfix hm (ℓ := ℓ)
  intro z hz
  have heq := eq_of_subset_of_card_le hsub2 (by rw [pl.card_on_line, ← hc, hcn])
  have hz' : z ∈ univ.filter fun y => pl.inc y ℓ := by simp [hz]
  rw [← heq] at hz'
  simp only [mem_filter, Collineation.fixedPts, mem_univ, true_and] at hz'
  exact hz'.1

/-- **Lemma `l:fixed`** (for points). The fixed points of `σ` are exactly the points of the
subplane. -/
theorem IsSubplane.fixedPts_eq (hS : IsSubplane pl S T m) (hm : 2 ≤ m) : σ.fixedPts = S := by
  ext x
  simp only [Collineation.fixedPts, mem_filter, mem_univ, true_and]
  refine ⟨fun hx => ?_, hfix x⟩
  by_contra hxS
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [hS.card_S]; omega : 0 < S.card)
  have hxy : x ≠ y := by rintro rfl; exact hxS hy
  obtain ⟨g, ⟨hxg, hyg⟩, -⟩ := pl.line_through x y hxy
  have hgf := σ.fixed_line_of_fixed_points hx (hfix y hy) hxy hxg hyg
  obtain ⟨ℓ, hℓT, hyℓ⟩ := hS.exists_T_off (by omega) hy
  have hgℓ : g ≠ ℓ := by rintro rfl; exact hyℓ hyg
  obtain ⟨z, ⟨hzg, hzℓ⟩, -⟩ := pl.point_on g ℓ hgℓ
  have hzf := σ.fixed_point_of_fixed_lines hgf (hS.T_fixed σ hfix (by omega) hℓT) hgℓ hzg hzℓ
  have hzS := hS.mem_S_of_fixed σ hfix p hn hσ hσ1 hm hℓT hzf hzℓ
  have hyz : y ≠ z := by rintro rfl; exact hyℓ hzℓ
  have hgT := hS.mem_T hy hzS hyz hyg hzg
  exact hxS (hS.mem_S_of_fixed σ hfix p hn hσ hσ1 hm hgT hx hxg)

end subplane

/-- `σ ^ k = 1` on points gives `σ ^ k = 1` on lines. -/
lemma toL_pow_eq_one {n : ℕ} {pl : ProjectivePlane P L n} (σ : Collineation pl) (hn : 1 ≤ n)
    {k : ℕ} (hσ : σ.toP ^ k = 1) : σ.toL ^ k = 1 := by
  refine Equiv.ext fun ℓ => ?_
  rw [Equiv.Perm.one_apply]
  by_contra hne
  have hiff : ∀ x, pl.inc x ((σ.toL ^ k) ℓ) ↔ pl.inc x ℓ := by
    intro x; have := inc_pow σ k x ℓ; rwa [hσ, Equiv.Perm.one_apply] at this
  obtain ⟨y, -, hu⟩ := pl.point_on _ _ hne
  have hc := pl.card_on_line ℓ
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (univ.filter fun x => pl.inc x ℓ).card)
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact hab ((hu a ⟨(hiff a).mpr ha, ha⟩).trans (hu b ⟨(hiff b).mpr hb, hb⟩).symm)

/-! ## Theorem 1.4 -/

/-- **Theorem 1.4.** Let `m ≥ 2` and `(m+1)² < n < (m+2)² - 1`, and let `p = n - m` be prime. A
projective plane of order `n` has no collineation `σ` of order `p` (`σ ^ p = 1`, `σ ≠ 1`) that
fixes a subplane of order `m` pointwise. -/
theorem no_collineation {n : ℕ} (pl : ProjectivePlane P L n) (σ : Collineation pl) (m p : ℕ)
    [Fact p.Prime] (hp : p = n - m) (hm : 2 ≤ m) (h1 : (m + 1) ^ 2 < n)
    (h2 : n < (m + 2) ^ 2 - 1) (hσ : σ.toP ^ p = 1) (hσ1 : σ.toP ≠ 1)
    (S : Finset P) (T : Finset L) (hS : IsSubplane pl S T m) (hfix : ∀ x ∈ S, σ.toP x = x) :
    False := by
  have e1 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
  have hn : n = m + p := by omega
  have hmp : m ^ 2 + m < p := by omega
  have hσL := toL_pow_eq_one σ (by omega) hσ
  have hf : σ.fixedPts.card = m ^ 2 + m + 1 := by
    rw [hS.fixedPts_eq σ hfix p hn hσ hσ1 hm]; exact hS.card_S
  obtain ⟨A, hrow, -, hgram, hcol⟩ := orbit_matrix pl σ m p hn hm hmp hσ hσL hf
  have hv : 0 < n - m ^ 2 := by omega
  let k0 : Fin (n - m ^ 2) := ⟨0, hv⟩
  refine Band.no_row m n hm h1 h2 (A k0) (hrow k0) ?_ ?_
  · have hg := hgram k0 k0
    rw [if_pos rfl] at hg
    have hr := hrow k0
    have e : ∑ i, A k0 i * (A k0 i - 1) + ∑ i, A k0 i = ∑ i, A k0 i * A k0 i := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases A k0 i with _ | a
      · rfl
      · simp only [Nat.add_sub_cancel]; ring
    omega
  · intro i j hij
    have h := hcol i j
    rw [if_neg hij] at h
    rw [← h]
    exact Finset.single_le_sum (f := fun k => A k i * A k j) (fun _ _ => Nat.zero_le _)
      (mem_univ k0)

end BandPlane

end Plane26

#print axioms Plane26.BandPlane.orbit_matrix
#print axioms Plane26.BandPlane.IsSubplane.fixedPts_eq
#print axioms Plane26.BandPlane.no_collineation
