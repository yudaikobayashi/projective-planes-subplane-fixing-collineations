import Plane26.Family7
import Plane26.ClassTest
import Plane26.Cert17Pass

/-!
# Theorem 1.7(c) for `k ≡ 1 (mod 4)`: `k ≥ 13`, `m ≥ 3(k+1)/2`

With `k = 2j - 1`, `j ≥ 7` odd and `m ≥ 3j`. Section 6.6 of the paper (Lemmas `l:famtypes2`,
`l:famy0all`, `l:famlink`, `l:famA`, `l:famtest`, Proposition `p:famall`(a)) and Section 6.7.

1. **Row types** (`types`): for `j ≥ 7`, `m ≥ 3j` every row and column has type `X` or `Y`
   (one inequality in the two largest entries, as in `Family7.types`).
2. **Normal form** (`Family7.exists_nf`); `NF j m A` collects what is used below.
3. **Classes** (Lemma `l:famtri`, `tri_ineq`; Lemma `l:famtwo`(b), `no_tri`): the hypotheses
   `ClassTest.Hyp` of the abstract test hold for `X` and `G(u, w) = A u w + A w u`.
4. **The Gram identity** (Lemma `l:famgram`(a), `gram`): for `z` on the `X` indices,
   `‖∑ z_u B_u‖² = (m + 2j)(∑ z)² + (m + 2)(θ ∑ z² + zᵀ Φ z)`, `θ = (2j - 1)/(m + 2)`.
5. **`r(u)`** (`rs_val`, `rs_ell`): `r(u) = -(2j - 1) - y + 2 ℓ(u)`, `ℓ(u)` the number of `Y` indices linked
   to `u` (Lemma `l:famlink`(a) and `(e:Gsum)`).
6. **`Y` indices for odd `j`** (Lemmas `l:famrel`(b), `l:famlink`(b), (c), `l:famA`): no arrow
   between `Y` indices; every `X` index is linked to all or to none of the `Y` indices; the set `P`
   of those linked to all has `2M` elements, `M = m + 1 + j`; partners lie on opposite sides; and
   `y (m + 1) = j (2j + 1)` (`famA`).
7. **The test** (`no_X`): with the test vector of `ClassTest` at an index of largest class,
   `0 ≤ θ ∑ z² + zᵀ Φ z ≤ V`, and `V < 0` (`Cert17.passA`, `passB`); for `σ = +1` the Gram matrix
   with the sum of the `Y` rows gives a penalty (`penalty`, Cauchy–Schwarz; `Cert17.passC`).
8. **All rows `Y`** is impossible for odd `j` (`no_allY`).

Main results: `Family7Odd.no_matrix` and `Family7.no_collineation_c1`.
-/

open Finset
open scoped Classical

namespace Plane26
namespace Family7Odd

open Family (cnt cnt_eq exists_of_cnt cnt_zero uniq split1 split2 small_rest)
open Three (po rI sI tI rr rI_le sI_le rI_eq rr_le_po ineq4)
open Family7 (Sol IsX IsY Xs qX sX mem_Xs diag_cases off_le rowX rowY colY one_X ip_split XX
  sum_tI sum_rI rowsum_X Y_off row_sq)
open ClassTest (Tw Hyp cls par Φ rs cs mem_cls mem_par ζ ζ_nonneg sum_ζ_side)

variable {ι : Type*} [Fintype ι] {j m : ℕ} {A : ι → ι → ℕ}

/-- The orbit matrix in normal form, with rows and columns of types `X` and `Y`, `m ≥ 3j`. -/
structure NF (j m : ℕ) (A : ι → ι → ℕ) : Prop where
  sol : Sol j m A
  rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i)
  colT : ∀ c, IsX j m (fun i => A i c) ∨ IsY j m (fun i => A i c)
  hd : ∀ i, m + 1 ≤ A i i
  hj : 1 ≤ j
  hjm : 3 * j ≤ m

/-- The `Y` indices. -/
noncomputable def Ys (m : ℕ) (A : ι → ι → ℕ) : Finset ι := univ.filter fun i => A i i = m + 1

lemma mem_Ys {i : ι} : i ∈ Ys m A ↔ A i i = m + 1 := by simp [Ys]

/-- Row `u` of `B = A - D`. -/
noncomputable def Bn (A : ι → ι → ℕ) (u l : ι) : ℕ := if l = u then 0 else A u l

omit [Fintype ι] in
lemma Bn_self (A : ι → ι → ℕ) (u : ι) : Bn A u u = 0 := by simp [Bn]

omit [Fintype ι] in
lemma Bn_of_ne (A : ι → ι → ℕ) {u l : ι} (h : l ≠ u) : Bn A u l = A u l := by simp [Bn, h]

/-- Linked: an arrow between `u` and `r`. -/
def Lk (A : ι → ι → ℕ) (u r : ι) : Prop := A u r + A r u = 2

lemma tri_pt (x y z : ℕ) (hx : x ≤ 2) (hy : y ≤ 2) (hz : z ≤ 2) :
    ((x : ℤ) - y) * ((y : ℤ) - z) ≤
      ((if x = 2 then 1 else 0 : ℕ) : ℤ) + ((if z = 2 then 1 else 0 : ℕ) : ℤ) -
        ((if y = 2 then 1 else 0 : ℕ) : ℤ) := by
  interval_cases x <;> interval_cases y <;> interval_cases z <;> simp

namespace NF

variable (N : NF j m A)
include N

lemma hm : 3 ≤ m := by have := N.hj; have := N.hjm; omega

lemma tr : NF j m (fun i l => A l i) := ⟨N.sol.tr, N.colT, N.rowT, N.hd, N.hj, N.hjm⟩

lemma diag (i : ι) : A i i = m + 1 ∨ A i i = m + 2 :=
  diag_cases N.rowT N.hd (by have := N.hm; omega) i

lemma off {i l : ι} (h : i ≠ l) : A i l ≤ 2 := off_le N.rowT N.hd (by have := N.hm; omega) h

lemma Bn_le (u l : ι) : Bn A u l ≤ 2 := by
  by_cases h : l = u
  · simp [Bn, h]
  · rw [Bn_of_ne A h]; exact N.off (Ne.symm h)

lemma isX {u : ι} (hu : A u u = m + 2) : IsX j m (A u) := rowX N.rowT (by have := N.hm; omega) hu
lemma isY {u : ι} (hu : A u u = m + 1) : IsY j m (A u) := rowY N.rowT (by have := N.hm; omega) hu
lemma isYc {u : ι} (hu : A u u = m + 1) : IsY j m (fun i => A i u) :=
  colY N.colT (by have := N.hm; omega) hu

lemma XY_cover (i : ι) : i ∈ Xs m A ∨ i ∈ Ys m A := by
  rcases N.diag i with h | h
  · exact Or.inr (mem_Ys.mpr h)
  · exact Or.inl (mem_Xs.mpr h)

lemma not_X_of_Y {i : ι} (h : i ∈ Ys m A) : i ∉ Xs m A := by
  rw [mem_Ys] at h; rw [mem_Xs]; omega

/-- `∑_l B_il B_i'l = po(i, i')` for `i ≠ i'`. -/
lemma ip_Bn {i i' : ι} (h : i ≠ i') : ∑ l, Bn A i l * Bn A i' l = po A i i' := by
  unfold po
  symm
  rw [← sum_subset (subset_univ ((univ.erase i).erase i'))]
  · refine sum_congr rfl fun l hl => ?_
    have h1 := (mem_erase.mp hl).1
    have h2 := (mem_erase.mp (mem_erase.mp hl).2).1
    rw [Bn_of_ne A h2, Bn_of_ne A h1]
  · intro l _ hl
    simp only [mem_erase, mem_univ, and_true, not_and_or, not_not] at hl
    rcases hl with hl | hl
    · rw [hl, Bn_self, mul_zero]
    · rw [hl, Bn_self, zero_mul]

lemma sq_Bn (i : ι) : ∑ l, Bn A i l * Bn A i l + A i i * A i i = m ^ 2 + 6 * m + 5 + 4 * j := by
  have h := row_sq N.sol i
  rw [split1 _ i] at h
  rw [split1 _ i, Bn_self, zero_mul, zero_add]
  rw [sum_congr rfl fun l hl => by rw [Bn_of_ne A (ne_of_mem_erase hl)]]
  omega

lemma sum_Bn2 {u : ι} (hu : A u u = m + 2) : ∑ l, (if Bn A u l = 2 then 1 else 0) = j := by
  rw [← sum_tI (N.isX hu)]
  refine sum_congr rfl fun l _ => ?_
  unfold tI
  by_cases h : l = u
  · subst h; rw [Bn_self, hu]; have := N.hm; simp; omega
  · rw [Bn_of_ne A h]

/-- `po(u, w) + (m + 2) G(u, w) = λ` for `X` indices. -/
lemma po_X {u w : ι} (hu : A u u = m + 2) (hw : A w w = m + 2) (huw : u ≠ w) :
    po A u w + (m + 2) * (A u w + A w u) = 2 * m + 2 + 2 * j := by
  have := XX N.sol hu hw huw; linarith

lemma G_le {u w : ι} (hu : A u u = m + 2) (hw : A w w = m + 2) (huw : u ≠ w) :
    A u w + A w u ≤ 2 := by
  have e := N.po_X hu hw huw
  have := N.hjm
  by_contra hc
  have : (m + 2) * 3 ≤ (m + 2) * (A u w + A w u) := Nat.mul_le_mul_left _ (by omega)
  omega

/-! ### Lemma `l:famtri`: the triangle inequality -/

lemma tri_ineq {a b c : ι} (ha : A a a = m + 2) (hb : A b b = m + 2) (hc : A c c = m + 2)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    A a c + A c a ≤ (A a b + A b a) + (A b c + A c b) := by
  have hpt := fun l => tri_pt (Bn A a l) (Bn A b l) (Bn A c l) (N.Bn_le a l) (N.Bn_le b l)
    (N.Bn_le c l)
  have hs := sum_le_sum fun l (_ : l ∈ (univ : Finset ι)) => hpt l
  rw [sum_sub_distrib, sum_add_distrib] at hs
  simp only [← Nat.cast_sum, N.sum_Bn2 ha, N.sum_Bn2 hb, N.sum_Bn2 hc] at hs
  have e : ∑ l, ((Bn A a l : ℤ) - Bn A b l) * ((Bn A b l : ℤ) - Bn A c l) =
      ((∑ l, Bn A a l * Bn A b l : ℕ) : ℤ) - ((∑ l, Bn A a l * Bn A c l : ℕ) : ℤ) -
        ((∑ l, Bn A b l * Bn A b l : ℕ) : ℤ) + ((∑ l, Bn A b l * Bn A c l : ℕ) : ℤ) := by
    push_cast
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by ring
  rw [e, N.ip_Bn hab, N.ip_Bn hac, N.ip_Bn hbc] at hs
  have e1 := N.po_X ha hb hab
  have e2 := N.po_X ha hc hac
  have e3 := N.po_X hb hc hbc
  have e4 := N.sq_Bn b
  rw [hb] at e4
  have hjm := N.hjm
  have hj := N.hj
  -- `(m + 2) (G_ac - G_ab - G_bc) ≤ 3j - 1`
  have key : ((m : ℤ) + 2) * ((A a c + A c a : ℕ) - (A a b + A b a : ℕ) - (A b c + A c b : ℕ)) ≤
      3 * j - 1 := by
    have e1' : (po A a b : ℤ) + (m + 2) * (A a b + A b a : ℕ) = 2 * m + 2 + 2 * j := by
      exact_mod_cast e1
    have e2' : (po A a c : ℤ) + (m + 2) * (A a c + A c a : ℕ) = 2 * m + 2 + 2 * j := by
      exact_mod_cast e2
    have e3' : (po A b c : ℤ) + (m + 2) * (A b c + A c b : ℕ) = 2 * m + 2 + 2 * j := by
      exact_mod_cast e3
    have e4' : ((∑ l, Bn A b l * Bn A b l : ℕ) : ℤ) + (m + 2) * (m + 2) =
        m ^ 2 + 6 * m + 5 + 4 * j := by exact_mod_cast e4
    nlinarith
  by_contra hcon
  push_neg at hcon
  have : ((A a b + A b a : ℕ) : ℤ) + (A b c + A c b : ℕ) + 1 ≤ (A a c + A c a : ℕ) := by
    exact_mod_cast hcon
  have hjm' : (3 * j : ℤ) ≤ m := by exact_mod_cast hjm
  nlinarith

/-! ### Lemma `l:famtwo`(b): no triangle of partners -/

lemma no_tri {u a b : ι} (hu : A u u = m + 2) (ha : A a a = m + 2) (hb : A b b = m + 2)
    (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b) (h1 : A u a + A a u = 2) (h2 : A u b + A b u = 2)
    (h3 : A a b + A b a = 2) : False := by
  have r1 : rr A u a ≤ 2 * j - 2 := by
    have e := N.po_X hu ha hua; rw [h1] at e; have := rr_le_po (A := A) hua; omega
  have r2 : rr A u b ≤ 2 * j - 2 := by
    have e := N.po_X hu hb hub; rw [h2] at e; have := rr_le_po (A := A) hub; omega
  have r3 : rr A a b ≤ 2 * j - 2 := by
    have e := N.po_X ha hb hab; rw [h3] at e; have := rr_le_po (A := A) hab; omega
  have s1 := sum_rI (by have := N.hm; omega) (N.isX hu) hu
  have s2 := sum_rI (by have := N.hm; omega) (N.isX ha) ha
  have s3 := sum_rI (by have := N.hm; omega) (N.isX hb) hb
  have hc : ∑ _l : ι, (1 : ℕ) = 4 * m + 3 + 2 * j := by
    rw [sum_const, card_univ, N.sol.card, smul_eq_mul, mul_one]
  have := sum_le_sum fun l (_ : l ∈ (univ : Finset ι)) =>
    ineq4 (rI_le A u l) (rI_le A a l) (rI_le A b l)
  simp only [sum_add_distrib, s1, s2, s3, hc] at this
  unfold rr at r1 r2 r3
  have := N.hjm
  have := N.hj
  omega

/-- The hypotheses of the abstract test. -/
theorem hyp : Hyp (Xs m A) (fun u w => A u w + A w u) where
  symm u w := add_comm _ _
  le2 u hu w hw huw := N.G_le (mem_Xs.mp hu) (mem_Xs.mp hw) huw
  const a ha b hb c hc hab hac hbc h0 := by
    have t1 := N.tri_ineq (mem_Xs.mp ha) (mem_Xs.mp hb) (mem_Xs.mp hc) hab hbc hac
    have t2 := N.tri_ineq (mem_Xs.mp hb) (mem_Xs.mp ha) (mem_Xs.mp hc) (Ne.symm hab) hac hbc
    omega
  tri u hu a ha b hb hua hub hab h1 h2 h3 :=
    N.no_tri (mem_Xs.mp hu) (mem_Xs.mp ha) (mem_Xs.mp hb) hua hub hab h1 h2 h3


/-! ### The Gram identity (Lemma `l:famgram`(a)) -/

lemma Φ_ne {u w : ι} (hu : A u u = m + 2) (hw : A w w = m + 2) (huw : u ≠ w) :
    Φ (fun u w => A u w + A w u) u w = 1 - ((A u w + A w u : ℕ) : ℝ) := by
  have hG := N.G_le hu hw huw
  have hwu : w ≠ u := Ne.symm huw
  rcases (by omega : A u w + A w u = 0 ∨ A u w + A w u = 1 ∨ A u w + A w u = 2) with h | h | h <;>
  (rw [h]; simp [Φ, Tw, h, hwu]; try norm_num)

omit N in
lemma Φ_self (G : ι → ι → ℕ) (u : ι) : Φ G u u = 1 := by simp [Φ, Tw]

lemma ipX {u w : ι} (hu : A u u = m + 2) (hw : A w w = m + 2) :
    ((∑ l, Bn A u l * Bn A w l : ℕ) : ℝ) = (m + 2 * j) + (if u = w then (2 * j - 1 : ℝ) else 0) +
      (m + 2) * Φ (fun u w => A u w + A w u) u w := by
  by_cases huw : u = w
  · subst huw
    have e := N.sq_Bn u
    rw [hu] at e
    have e' : ((∑ l, Bn A u l * Bn A u l : ℕ) : ℝ) + (m + 2) * (m + 2) =
        m ^ 2 + 6 * m + 5 + 4 * j := by exact_mod_cast e
    rw [if_pos rfl, Φ_self]
    linear_combination e'
  · rw [N.ip_Bn huw, if_neg huw, N.Φ_ne hu hw huw]
    have e := N.po_X hu hw huw
    have e' : (po A u w : ℝ) + (m + 2) * ((A u w + A w u : ℕ) : ℝ) = 2 * m + 2 + 2 * j := by
      exact_mod_cast e
    linear_combination e'

omit N in
lemma sum_sq_lin (S : Finset ι) (z : ι → ℝ) (B : ι → ι → ℝ) :
    ∑ l, (∑ u ∈ S, z u * B u l) ^ 2 = ∑ u ∈ S, z u * ∑ w ∈ S, z w * ∑ l, B u l * B w l := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  refine sum_congr rfl fun l _ => ?_
  ring

omit N in
lemma sum_mul_lin (S T : Finset ι) (z : ι → ℝ) (B : ι → ι → ℝ) :
    ∑ l, (∑ u ∈ S, z u * B u l) * (∑ r ∈ T, B r l) =
      ∑ u ∈ S, z u * ∑ r ∈ T, ∑ l, B u l * B r l := by
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  ring

/-- **Lemma `l:famgram`(a)**: `‖∑ z_u B_u‖² = (m+2j)(∑ z)² + (2j-1) ∑ z² + (m+2) zᵀ Φ z`. -/
lemma gram (z : ι → ℝ) :
    ∑ l, (∑ u ∈ Xs m A, z u * (Bn A u l : ℝ)) ^ 2 =
      (m + 2 * j) * (∑ u ∈ Xs m A, z u) ^ 2 + (2 * j - 1) * ∑ u ∈ Xs m A, z u ^ 2 +
        (m + 2) * ∑ u ∈ Xs m A, z u * ∑ w ∈ Xs m A, z w * Φ (fun u w => A u w + A w u) u w := by
  rw [sum_sq_lin]
  have inner : ∀ u ∈ Xs m A, ∑ w ∈ Xs m A, z w * ∑ l, (Bn A u l : ℝ) * (Bn A w l : ℝ) =
      (m + 2 * j) * ∑ w ∈ Xs m A, z w + (2 * j - 1) * z u +
        (m + 2) * ∑ w ∈ Xs m A, z w * Φ (fun u w => A u w + A w u) u w := by
    intro u hu
    have e : ∀ w ∈ Xs m A, z w * ∑ l, (Bn A u l : ℝ) * (Bn A w l : ℝ) =
        (m + 2 * j) * z w + (if u = w then (2 * j - 1) * z w else 0) +
          (m + 2) * (z w * Φ (fun u w => A u w + A w u) u w) := by
      intro w hw
      have := N.ipX (mem_Xs.mp hu) (mem_Xs.mp hw)
      push_cast at this
      rw [this]
      split_ifs <;> ring
    rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_eq,
      if_pos hu]
  have e1 : ∑ u ∈ Xs m A, z u * ∑ w ∈ Xs m A, z w * ∑ l, (Bn A u l : ℝ) * (Bn A w l : ℝ) =
      ∑ u ∈ Xs m A, z u * ((m + 2 * j) * ∑ w ∈ Xs m A, z w + (2 * j - 1) * z u +
        (m + 2) * ∑ w ∈ Xs m A, z w * Φ (fun u w => A u w + A w u) u w) :=
    sum_congr rfl fun u hu => by rw [inner u hu]
  rw [e1]
  have e2 : ∀ u ∈ Xs m A, z u * ((m + 2 * j) * ∑ w ∈ Xs m A, z w + (2 * j - 1) * z u +
      (m + 2) * ∑ w ∈ Xs m A, z w * Φ (fun u w => A u w + A w u) u w) =
      (m + 2 * j) * (∑ w ∈ Xs m A, z w) * z u + (2 * j - 1) * z u ^ 2 +
        (m + 2) * (z u * ∑ w ∈ Xs m A, z w * Φ (fun u w => A u w + A w u) u w) := by
    intro u _; ring
  rw [sum_congr rfl e2, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  ring

/-- The quadratic form is non-negative on vectors with sum `0`. -/
lemma quad_nonneg (z : ι → ℝ) (hz : ∑ u ∈ Xs m A, z u = 0) :
    0 ≤ (2 * j - 1 : ℝ) / (m + 2) * ∑ u ∈ Xs m A, z u ^ 2 +
      ∑ u ∈ Xs m A, z u * ∑ w ∈ Xs m A, z w * Φ (fun u w => A u w + A w u) u w := by
  have h := N.gram z
  rw [hz] at h
  have h0 : 0 ≤ ∑ l, (∑ u ∈ Xs m A, z u * (Bn A u l : ℝ)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hm2 : (0 : ℝ) < m + 2 := by positivity
  have e : (2 * j - 1 : ℝ) / (m + 2) * ∑ u ∈ Xs m A, z u ^ 2 +
      ∑ u ∈ Xs m A, z u * ∑ w ∈ Xs m A, z w * Φ (fun u w => A u w + A w u) u w =
      (∑ l, (∑ u ∈ Xs m A, z u * (Bn A u l : ℝ)) ^ 2) / (m + 2) := by
    rw [h]; field_simp; ring
  rw [e]
  positivity

/-! ### `r(u)` -/

lemma col_isX {u : ι} (hu : A u u = m + 2) : IsX j m (fun i => A i u) := by
  rcases N.colT u with h | h
  · exact h
  · have h' : A u u ≤ 2 ∨ A u u = m + 1 := h.1 u
    have := N.hm
    omega

lemma filter_not_X : univ.filter (fun i => ¬ A i i = m + 2) = Ys m A := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_Ys]
  rcases N.diag i with h | h <;> omega

/-- `r(u) = x - (4m + 2 + 2 s(u))` (`(e:Gsum)`). -/
lemma rs_val {u : ι} (hu : A u u = m + 2) :
    rs (Xs m A) (fun u w => A u w + A w u) u = #(Xs m A) - (4 * m + 2 + 2 * sX m A u) := by
  have hm := N.hm
  have h1 := rowsum_X (j := j) (by omega) N.rowT N.colT N.hd hu
  have h2 := rowsum_X (j := j) (A := fun i l => A l i) (by omega) N.colT N.rowT N.hd hu
  rw [show Xs m (fun i l => A l i) = Xs m A from rfl] at h2
  have hu' : u ∈ Xs m A := mem_Xs.mpr hu
  unfold rs
  rw [← add_sum_erase _ _ hu', Φ_self]
  have e : ∀ w ∈ (Xs m A).erase u, Φ (fun u w => A u w + A w u) u w =
      1 - ((A u w + A w u : ℕ) : ℝ) := fun w hw =>
    N.Φ_ne hu (mem_Xs.mp (mem_of_mem_erase hw)) (Ne.symm (ne_of_mem_erase hw))
  rw [sum_congr rfl e, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum,
    sum_add_distrib, h1]
  rw [h2]
  have hc := card_erase_add_one hu'
  have hc' : (#((Xs m A).erase u) : ℝ) + 1 = #(Xs m A) := by exact_mod_cast hc
  unfold sX
  push_cast
  linarith

/-! ### Entries between `X` and `Y` indices -/

lemma XY_vals {u r : ι} (hu : A u u = m + 2) (hr : A r r = m + 1) :
    (A u r = 0 ∨ A u r = 2) ∧ (A r u = 0 ∨ A r u = 2) ∧
      po A u r + (m + 2) * A r u + (m + 1) * A u r = 2 * m + 2 + 2 * j := by
  have hm := N.hm
  have hur : u ≠ r := by rintro rfl; omega
  have e := ip_split N.sol hur
  rw [hu, hr] at e
  have a1 : A u r ≠ 1 := cnt_zero (N.isYc hr).2.2.2 u
  have a2 := N.off hur
  have b := Y_off N.rowT N.hd (by omega) hr (Ne.symm hur)
  refine ⟨by omega, b, by linarith⟩

lemma XY_le {u r : ι} (hu : A u u = m + 2) (hr : A r r = m + 1) : A u r + A r u ≤ 2 := by
  obtain ⟨h1, h2, e⟩ := N.XY_vals hu hr
  have := N.hjm
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at e ⊢ <;> omega

lemma tI_link {u r : ι} (hu : A u u = m + 2) (hr : A r r = m + 1) :
    tI A u r + tI A r u = if Lk A u r then 1 else 0 := by
  obtain ⟨h1, h2, -⟩ := N.XY_vals hu hr
  have h3 := N.XY_le hu hr
  unfold tI Lk
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] <;> omega

/-- `s(u) + ℓ(u) = 2j`, `ℓ(u)` the number of `Y` indices linked to `u` (Lemma `l:famlink`(a)). -/
lemma sX_link {u : ι} (hu : A u u = m + 2) :
    sX m A u + #((Ys m A).filter (Lk A u)) = 2 * j := by
  have hm := N.hm
  have h1 := sum_tI (N.isX hu)
  have h2 := sum_tI (A := fun i l => A l i) (N.col_isX hu)
  rw [← sum_filter_add_sum_filter_not univ (fun i => A i i = m + 2), N.filter_not_X] at h1 h2
  have e : #((Ys m A).filter (Lk A u)) = ∑ r ∈ Ys m A, (tI A u r + tI A r u) := by
    rw [card_filter]
    exact sum_congr rfl fun r hr => (N.tI_link hu (mem_Ys.mp hr)).symm
  rw [e, sum_add_distrib]
  unfold sX qX
  rw [show Xs m (fun i l => A l i) = Xs m A from rfl]
  have e1 : univ.filter (fun i => A i i = m + 2) = Xs m A := rfl
  rw [e1] at h1 h2
  have e2 : ∑ x ∈ Ys m A, tI (fun i l => A l i) u x = ∑ r ∈ Ys m A, tI A r u := rfl
  rw [e2] at h2
  omega


/-! ### `Y` indices for odd `j` -/

omit N in
lemma tI_le (u l : ι) : tI A u l ≤ 1 := by unfold tI; split_ifs <;> omega

omit N in
lemma pt_a (a b x : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hx : x ≤ 2) :
    a * b ≤ a * (if x = 0 then 1 else 0) + b * x := by
  interval_cases a <;> interval_cases b <;> interval_cases x <;> simp

omit N in
lemma pt_b (a x : ℕ) (hx : x ≤ 2) :
    a * (if x = 0 then 1 else 0) + a * x = a + a * (if x = 2 then 1 else 0) := by
  interval_cases x <;> simp <;> ring

omit N in
lemma pt_c (a x y : ℕ) (ha : a ≤ 1) (hx : x ≤ 2) (hy : y ≤ 2) :
    a * (x + y) ≤ a + (if x = 2 then 1 else 0) + (if y = 2 then 1 else 0) +
      (if x = 0 then 0 else 1) * (if y = 0 then 0 else 1) := by
  interval_cases a <;> interval_cases x <;> interval_cases y <;> simp

omit N in
lemma pt_d (a x y : ℕ) (ha : a ≤ 1) :
    a ≤ a * x + a * y + (if x = 0 ∧ y = 0 then 1 else 0) := by
  interval_cases a
  · simp
  · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy] <;> omega

omit N in
lemma pt_e (x y : ℕ) :
    (if x = 0 ∧ y = 0 then 1 else 0) + (if x = 0 then 0 else 1) + (if y = 0 then 0 else 1) =
      1 + (if x = 0 then 0 else 1) * (if y = 0 then 0 else 1) := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]

omit N in
lemma rI_Bn (u l : ι) : rI A u l = if Bn A u l = 0 then 0 else 1 := by
  unfold rI
  by_cases h : l = u
  · simp [h, Bn_self]
  · rw [Bn_of_ne A h]; by_cases h0 : A u l = 0 <;> simp [h, h0]

lemma Bn_Y {r : ι} (hr : A r r = m + 1) (l : ι) : Bn A r l = 2 * tI A r l := by
  have hm := N.hm
  by_cases h : l = r
  · subst h; rw [Bn_self]; unfold tI; rw [hr]; simp; omega
  · rw [Bn_of_ne A h]
    have := Y_off N.rowT N.hd (by omega) hr (Ne.symm h)
    unfold tI
    rcases this with h' | h' <;> simp [h']

/-- Lemma `l:famrel`(b) for odd `j`: no arrow between `Y` indices. -/
lemma YY_zero (hjo : Odd j) {r r' : ι} (hr : A r r = m + 1) (hr' : A r' r' = m + 1)
    (hne : r ≠ r') : A r r' = 0 := by
  have hm := N.hm
  have hjm := N.hjm
  have e := ip_split N.sol hne
  rw [hr, hr'] at e
  have h4 : 4 ∣ po A r r' := by
    rw [← N.ip_Bn hne]
    refine dvd_sum fun l _ => ?_
    rw [N.Bn_Y hr, N.Bn_Y hr']
    exact ⟨tI A r l * tI A r' l, by ring⟩
  obtain ⟨t, ht⟩ := h4
  have a1 := Y_off N.rowT N.hd (by omega) hr hne
  have a2 := Y_off N.rowT N.hd (by omega) hr' (Ne.symm hne)
  obtain ⟨a, ha⟩ := hjo
  rcases a1 with a1 | a1
  · exact a1
  · exfalso
    rcases a2 with a2 | a2 <;> rw [a1, a2] at e <;> omega

lemma sum_tI_Y {r : ι} (hr : A r r = m + 1) : ∑ l, tI A r l = m + 1 + j := by
  have := (N.isY hr).2.2.1
  rw [cnt_eq] at this
  exact this

lemma sum_tI_Yc {r : ι} (hr : A r r = m + 1) : ∑ l, tI A l r = m + 1 + j := by
  have := (N.isYc hr).2.2.1
  rw [cnt_eq] at this
  exact this

/-- A `Y` index is linked to exactly `2M` indices, all of type `X` (odd `j`). -/
lemma card_link (hjo : Odd j) {r : ι} (hr : A r r = m + 1) :
    #((Xs m A).filter fun u => Lk A u r) = 2 * (m + 1 + j) := by
  have hm := N.hm
  rw [card_filter]
  have e : ∀ u ∈ Xs m A, (if Lk A u r then 1 else 0) = tI A u r + tI A r u := fun u hu =>
    (N.tI_link (mem_Xs.mp hu) hr).symm
  rw [sum_congr rfl e, sum_add_distrib]
  have hz : ∀ u ∉ Xs m A, tI A u r = 0 ∧ tI A r u = 0 := by
    intro u hu
    have hY : A u u = m + 1 := (N.diag u).resolve_right (fun h => hu (mem_Xs.mpr h))
    by_cases hur : u = r
    · subst hur; unfold tI; rw [hr]; simp; omega
    · unfold tI; rw [N.YY_zero hjo hY hr hur, N.YY_zero hjo hr hY (Ne.symm hur)]; simp
  have z1 : ∑ u ∈ Xs m A, tI A u r = ∑ u, tI A u r :=
    sum_subset (subset_univ _) fun u _ hu => (hz u hu).1
  have z2 : ∑ u ∈ Xs m A, tI A r u = ∑ u, tI A r u :=
    sum_subset (subset_univ _) fun u _ hu => (hz u hu).2
  rw [z1, z2, N.sum_tI_Y hr, N.sum_tI_Yc hr]
  ring

/-- `po(u, r) = 2 ∑_{l ∈ O_r} B_ul`. -/
lemma po_XY {u r : ι} (hu : A u u = m + 2) (hr : A r r = m + 1) :
    po A u r = 2 * ∑ l, tI A r l * Bn A u l := by
  have hur : u ≠ r := by rintro rfl; omega
  rw [← N.ip_Bn hur, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [N.Bn_Y hr]; ring

lemma Lk_cases {u r : ι} (hu : A u u = m + 2) (hr : A r r = m + 1) :
    (A u r = 0 ∧ A r u = 0 ∧ ¬ Lk A u r) ∨ (A u r = 2 ∧ A r u = 0 ∧ Lk A u r) ∨
      (A u r = 0 ∧ A r u = 2 ∧ Lk A u r) := by
  obtain ⟨a1, a2, -⟩ := N.XY_vals hu hr
  have := N.XY_le hu hr
  unfold Lk
  omega

lemma S_unlinked {u r : ι} (hu : A u u = m + 2) (hr : A r r = m + 1) (h : ¬ Lk A u r) :
    ∑ l, tI A r l * Bn A u l = m + 1 + j := by
  obtain ⟨-, -, e⟩ := N.XY_vals hu hr
  rw [N.po_XY hu hr] at e
  rcases N.Lk_cases hu hr with ⟨h1, h2, -⟩ | ⟨-, -, h3⟩ | ⟨-, -, h3⟩
  · rw [h1, h2] at e; omega
  · exact absurd h3 h
  · exact absurd h3 h

lemma S_linked {u r : ι} (hu : A u u = m + 2) (hr : A r r = m + 1) (h : Lk A u r) :
    ∑ l, tI A r l * Bn A u l ≤ j := by
  obtain ⟨-, -, e⟩ := N.XY_vals hu hr
  rw [N.po_XY hu hr] at e
  rcases N.Lk_cases hu hr with ⟨-, -, h3⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact absurd h h3
  · rw [h1, h2] at e; omega
  · rw [h1, h2] at e; omega

/-- **Lemma `l:famlink`(c)** for odd `j`: an `X` index is linked to all `Y` indices or to none. -/
lemma link_all (hjo : Odd j) {w r r' : ι} (hw : A w w = m + 2) (hr : A r r = m + 1)
    (hr' : A r' r' = m + 1) (h1 : ¬ Lk A w r) (h2 : Lk A w r') : False := by
  have hne : r ≠ r' := by rintro rfl; exact h1 h2
  have hm := N.hm
  have hjm := N.hjm
  have S1 := N.S_unlinked hw hr h1
  have S2 := N.S_linked hw hr' h2
  have hT : 4 * ∑ l, tI A r l * tI A r' l = 2 * m + 2 + 2 * j := by
    have e := ip_split N.sol hne
    rw [N.YY_zero hjo hr hr' hne, N.YY_zero hjo hr' hr (Ne.symm hne), ← N.ip_Bn hne] at e
    have e2 : ∑ l, Bn A r l * Bn A r' l = 4 * ∑ l, tI A r l * tI A r' l := by
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by rw [N.Bn_Y hr, N.Bn_Y hr']; ring
    omega
  have hM := N.sum_tI_Y hr
  have hB2 := N.sum_Bn2 hw
  have p1 := sum_le_sum fun l (_ : l ∈ (univ : Finset ι)) =>
    pt_a (tI A r l) (tI A r' l) (Bn A w l) (tI_le r l) (tI_le r' l) (N.Bn_le w l)
  have p2 : ∑ l, (tI A r l * (if Bn A w l = 0 then 1 else 0) + tI A r l * Bn A w l) =
      ∑ l, (tI A r l + tI A r l * (if Bn A w l = 2 then 1 else 0)) :=
    sum_congr rfl fun l _ => pt_b _ _ (N.Bn_le w l)
  have p3 : ∑ l, tI A r l * (if Bn A w l = 2 then 1 else 0) ≤
      ∑ l, (if Bn A w l = 2 then 1 else 0) :=
    sum_le_sum fun l _ => by
      have := tI_le (A := A) r l
      split_ifs <;> simp <;> omega
  rw [sum_add_distrib] at p1
  rw [sum_add_distrib, sum_add_distrib, S1, hM] at p2
  omega

/-- **Lemma `l:famlink`(b)**: a `Y` index is linked to exactly one of two partners. -/
lemma link_xor {u w r : ι} (hu : A u u = m + 2) (hw : A w w = m + 2) (huw : u ≠ w)
    (hG : A u w + A w u = 2) (hr : A r r = m + 1) : (Lk A u r ↔ ¬ Lk A w r) := by
  have hm := N.hm
  have hjm := N.hjm
  have hj := N.hj
  have hrr : rr A u w + 2 ≤ 2 * j := by
    have e := N.po_X hu hw huw
    rw [hG] at e
    have := rr_le_po (A := A) huw
    omega
  have sru := sum_rI (by omega) (N.isX hu) hu
  have srw := sum_rI (by omega) (N.isX hw) hw
  have hM := N.sum_tI_Y hr
  have hcard : ∑ _l : ι, (1 : ℕ) = 4 * m + 3 + 2 * j := by
    rw [sum_const, card_univ, N.sol.card, smul_eq_mul, mul_one]
  simp only [rI_Bn] at sru srw
  unfold rr at hrr
  simp only [rI_Bn] at hrr
  constructor
  · intro h1 h2
    have S1 := N.S_linked hu hr h1
    have S2 := N.S_linked hw hr h2
    have p1 := sum_le_sum fun l (_ : l ∈ (univ : Finset ι)) =>
      pt_d (tI A r l) (Bn A u l) (Bn A w l) (tI_le r l)
    have p2 : ∑ l, ((if Bn A u l = 0 ∧ Bn A w l = 0 then 1 else 0) +
        (if Bn A u l = 0 then 0 else 1) + (if Bn A w l = 0 then 0 else 1)) =
        ∑ l, (1 + (if Bn A u l = 0 then 0 else 1) * (if Bn A w l = 0 then 0 else 1)) :=
      sum_congr rfl fun l _ => pt_e _ _
    rw [sum_add_distrib, sum_add_distrib] at p1
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sru, srw, hcard] at p2
    omega
  · intro h
    by_contra h1
    have S1 := N.S_unlinked hu hr h1
    have S2 := N.S_unlinked hw hr h
    have hB1 := N.sum_Bn2 hu
    have hB2 := N.sum_Bn2 hw
    have p1 := sum_le_sum fun l (_ : l ∈ (univ : Finset ι)) =>
      pt_c (tI A r l) (Bn A u l) (Bn A w l) (tI_le r l) (N.Bn_le u l) (N.Bn_le w l)
    simp only [mul_add, sum_add_distrib] at p1
    omega

/-! ### The sides `P` and `Q`, and `y (m + 1) = j (2j + 1)` (Lemma `l:famA`) -/

lemma Lk_iff (hjo : Odd j) {u r r' : ι} (hu : A u u = m + 2) (hr : A r r = m + 1)
    (hr' : A r' r' = m + 1) : Lk A u r ↔ Lk A u r' :=
  ⟨fun h => by by_contra h'; exact N.link_all hjo hu hr' hr h' h,
   fun h => by by_contra h'; exact N.link_all hjo hu hr hr' h' h⟩

lemma ell_P (hjo : Odd j) {u r0 : ι} (hu : A u u = m + 2) (hr0 : A r0 r0 = m + 1)
    (h : Lk A u r0) : (Ys m A).filter (Lk A u) = Ys m A :=
  filter_true_of_mem fun r hr => (N.Lk_iff hjo hu hr0 (mem_Ys.mp hr)).mp h

lemma ell_Q (hjo : Odd j) {u r0 : ι} (hu : A u u = m + 2) (hr0 : A r0 r0 = m + 1)
    (h : ¬ Lk A u r0) : (Ys m A).filter (Lk A u) = ∅ :=
  filter_false_of_mem fun r hr h' => h ((N.Lk_iff hjo hu (mem_Ys.mp hr) hr0).mp h')

lemma card_XY : #(Xs m A) + #(Ys m A) = 4 * m + 3 + 2 * j := by
  rw [← N.filter_not_X]
  have := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => A i i = m + 2)
  rw [card_univ, N.sol.card] at this
  exact this

/-- `r(u) = -(2j - 1) - y + 2 ℓ(u)`. -/
lemma rs_ell {u : ι} (hu : A u u = m + 2) :
    rs (Xs m A) (fun u w => A u w + A w u) u =
      -(2 * j - 1 : ℝ) - #(Ys m A) + 2 * #((Ys m A).filter (Lk A u)) := by
  rw [N.rs_val hu]
  have h1' : (sX m A u : ℝ) + #((Ys m A).filter (Lk A u)) = 2 * j := by
    exact_mod_cast N.sX_link hu
  have h2' : (#(Xs m A) : ℝ) + #(Ys m A) = 4 * m + 3 + 2 * j := by exact_mod_cast N.card_XY
  linarith

lemma rs_P (hjo : Odd j) {u r0 : ι} (hu : A u u = m + 2) (hr0 : A r0 r0 = m + 1)
    (h : Lk A u r0) :
    rs (Xs m A) (fun u w => A u w + A w u) u = -(2 * j - 1 : ℝ) + #(Ys m A) := by
  rw [N.rs_ell hu, N.ell_P hjo hu hr0 h]; ring

lemma rs_Q (hjo : Odd j) {u r0 : ι} (hu : A u u = m + 2) (hr0 : A r0 r0 = m + 1)
    (h : ¬ Lk A u r0) :
    rs (Xs m A) (fun u w => A u w + A w u) u = -(2 * j - 1 : ℝ) - #(Ys m A) := by
  rw [N.rs_ell hu, N.ell_Q hjo hu hr0 h]; simp

omit N in
lemma sX_eq (u : ι) : sX m A u = ∑ w ∈ Xs m A, (tI A u w + tI A w u) := by
  unfold sX qX; rw [sum_add_distrib]; rfl

lemma t_same {u w r0 : ι} (hu : A u u = m + 2) (hw : A w w = m + 2) (hr0 : A r0 r0 = m + 1)
    (hs : Lk A u r0 ↔ Lk A w r0) : tI A u w = 0 := by
  have hm := N.hm
  by_cases huw : u = w
  · subst huw; unfold tI; rw [hu]; split_ifs <;> omega
  · unfold tI
    split_ifs with h
    · exfalso
      have hG := N.G_le hu hw huw
      have hG2 : A u w + A w u = 2 := by omega
      have := N.link_xor hu hw huw hG2 hr0
      tauto
    · rfl

/-- Partners lie on opposite sides, so the arrows between `X` indices go between `P` and `Q`. -/
lemma arrows {r0 : ι} (hr0 : A r0 r0 = m + 1) :
    ∑ u ∈ (Xs m A).filter (fun u => Lk A u r0), sX m A u =
      ∑ u ∈ (Xs m A).filter (fun u => ¬ Lk A u r0), sX m A u := by
  have hP : ∀ u ∈ (Xs m A).filter (fun u => Lk A u r0), sX m A u =
      ∑ w ∈ (Xs m A).filter (fun u => ¬ Lk A u r0), (tI A u w + tI A w u) := by
    intro u hu
    have hu' := mem_filter.mp hu
    rw [sX_eq, ← sum_filter_add_sum_filter_not (Xs m A) (fun w => Lk A w r0)]
    have : ∑ w ∈ (Xs m A).filter (fun u => Lk A u r0), (tI A u w + tI A w u) = 0 :=
      sum_eq_zero fun w hw => by
        have hw' := mem_filter.mp hw
        rw [N.t_same (mem_Xs.mp hu'.1) (mem_Xs.mp hw'.1) hr0 (iff_of_true hu'.2 hw'.2),
          N.t_same (mem_Xs.mp hw'.1) (mem_Xs.mp hu'.1) hr0 (iff_of_true hw'.2 hu'.2)]
        rfl
    rw [this, zero_add]
  have hQ : ∀ u ∈ (Xs m A).filter (fun u => ¬ Lk A u r0), sX m A u =
      ∑ w ∈ (Xs m A).filter (fun u => Lk A u r0), (tI A u w + tI A w u) := by
    intro u hu
    have hu' := mem_filter.mp hu
    rw [sX_eq, ← sum_filter_add_sum_filter_not (Xs m A) (fun w => Lk A w r0)]
    have : ∑ w ∈ (Xs m A).filter (fun u => ¬ Lk A u r0), (tI A u w + tI A w u) = 0 :=
      sum_eq_zero fun w hw => by
        have hw' := mem_filter.mp hw
        rw [N.t_same (mem_Xs.mp hu'.1) (mem_Xs.mp hw'.1) hr0 (iff_of_false hu'.2 hw'.2),
          N.t_same (mem_Xs.mp hw'.1) (mem_Xs.mp hu'.1) hr0 (iff_of_false hw'.2 hu'.2)]
        rfl
    rw [this, add_zero]
  rw [sum_congr rfl hP, sum_congr rfl hQ, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => add_comm _ _

/-- **Lemma `l:famA`** for odd `j`: `y (m + 1) = j (2j + 1)`. -/
lemma famA (hjo : Odd j) {r0 : ι} (hr0 : A r0 r0 = m + 1) :
    #(Ys m A) * (m + 1) = j * (2 * j + 1) := by
  have hc := N.card_XY
  have hP := N.card_link hjo hr0
  have hPQ := card_filter_add_card_filter_not (s := Xs m A) (fun u => Lk A u r0)
  have ar := N.arrows hr0
  have e1 : ∀ u ∈ (Xs m A).filter (fun u => Lk A u r0), sX m A u + #(Ys m A) = 2 * j := by
    intro u hu
    have hu' := mem_filter.mp hu
    have := N.sX_link (mem_Xs.mp hu'.1)
    rwa [N.ell_P hjo (mem_Xs.mp hu'.1) hr0 hu'.2] at this
  have e2 : ∀ u ∈ (Xs m A).filter (fun u => ¬ Lk A u r0), sX m A u = 2 * j := by
    intro u hu
    have hu' := mem_filter.mp hu
    have := N.sX_link (mem_Xs.mp hu'.1)
    rwa [N.ell_Q hjo (mem_Xs.mp hu'.1) hr0 hu'.2, card_empty, add_zero] at this
  have s1 : ∑ u ∈ (Xs m A).filter (fun u => Lk A u r0), (sX m A u + #(Ys m A)) =
      #((Xs m A).filter (fun u => Lk A u r0)) * (2 * j) := by
    rw [sum_congr rfl e1, sum_const, smul_eq_mul]
  rw [sum_add_distrib, sum_const, smul_eq_mul] at s1
  rw [sum_congr rfl e2, sum_const, smul_eq_mul] at ar
  rw [hP] at s1 hPQ
  zify at s1 ar hPQ hc ⊢
  have key : 2 * ((#(Ys m A) : ℤ) * (m + 1) - j * (2 * j + 1)) = 0 := by
    linear_combination s1 - ar - 2 * (j : ℤ) * hPQ - 2 * (j : ℤ) * hc
  linarith

/-! ### The penalty for `σ = +1` (Lemma `l:famtest`, last part) -/

lemma S_linked' {u r : ι} (hu : A u u = m + 2) (hr : A r r = m + 1) (h : Lk A u r) :
    j ≤ ∑ l, tI A r l * Bn A u l + 1 := by
  obtain ⟨-, -, e⟩ := N.XY_vals hu hr
  rw [N.po_XY hu hr] at e
  rcases N.Lk_cases hu hr with ⟨-, -, h3⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact absurd h h3
  · rw [h1, h2] at e; omega
  · rw [h1, h2] at e; omega

lemma YY_ip (hjo : Odd j) {r r' : ι} (hr : A r r = m + 1) (hr' : A r' r' = m + 1) :
    ((∑ l, Bn A r l * Bn A r' l : ℕ) : ℝ) =
      2 * ((m : ℝ) + 1 + j) + if r = r' then 2 * ((m : ℝ) + 1 + j) else 0 := by
  by_cases hne : r = r'
  · subst hne
    rw [if_pos rfl]
    have e : ∑ l, Bn A r l * Bn A r l = 4 * ∑ l, tI A r l := by
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [N.Bn_Y hr]
      have := tI_le (A := A) r l
      interval_cases (tI A r l) <;> ring
    rw [e, N.sum_tI_Y hr]
    push_cast; ring
  · rw [if_neg hne]
    have e := ip_split N.sol hne
    rw [N.YY_zero hjo hr hr' hne, N.YY_zero hjo hr' hr (Ne.symm hne), ← N.ip_Bn hne] at e
    have e' : ∑ l, Bn A r l * Bn A r' l = 2 * m + 2 + 2 * j := by omega
    rw [e']
    push_cast; ring

lemma XY_ip {u r : ι} (hu : A u u = m + 2) (hr : A r r = m + 1) :
    ((∑ l, Bn A u l * Bn A r l : ℕ) : ℝ) = 2 * ((∑ l, tI A r l * Bn A u l : ℕ) : ℝ) := by
  have hur : u ≠ r := by rintro rfl; omega
  rw [N.ip_Bn hur, N.po_XY hu hr]
  push_cast; ring

/-- The penalty: with `V = ∑_{r ∈ Y} B_r`, Cauchy–Schwarz gives a lower bound for the quadratic
form when the largest class lies on the side `P`. -/
theorem penalty (hjo : Odd j) {r0 u0 : ι} (hr0 : A r0 r0 = m + 1) (hu0 : u0 ∈ Xs m A)
    (hL : Lk A u0 r0) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ)
    (hN : (par (Xs m A) (fun u w => A u w + A w u) u0).Nonempty)
    (hz : ∑ u ∈ Xs m A, (ζ (Xs m A) (fun u w => A u w + A w u) u0
      ((2 * j - 1 : ℝ) / (m + 2)) s u - τ) = 0)
    (hbr : 0 ≤ ((m : ℝ) + 1 + j - j) * (τ * (2 * ((m : ℝ) + 1 + j)) - 1) -
      (1 + τ * (2 * ((m : ℝ) + 1 + j)))) :
    2 * (#(Ys m A) : ℝ) * (((m : ℝ) + 1 + j - j) * (τ * (2 * ((m : ℝ) + 1 + j)) - 1) -
      (1 + τ * (2 * ((m : ℝ) + 1 + j)))) ^ 2 / (((m : ℝ) + 2) * ((m : ℝ) + 1 + j) *
        ((#(Ys m A) : ℝ) + 1)) ≤
      (2 * j - 1 : ℝ) / (m + 2) * ∑ u ∈ Xs m A, (ζ (Xs m A) (fun u w => A u w + A w u) u0
        ((2 * j - 1 : ℝ) / (m + 2)) s u - τ) ^ 2 +
      ∑ u ∈ Xs m A, (ζ (Xs m A) (fun u w => A u w + A w u) u0 ((2 * j - 1 : ℝ) / (m + 2)) s u - τ) *
        ∑ w ∈ Xs m A, (ζ (Xs m A) (fun u w => A u w + A w u) u0 ((2 * j - 1 : ℝ) / (m + 2)) s w - τ) *
          Φ (fun u w => A u w + A w u) u w := by
  have hm := N.hm
  have hj := N.hj
  set G : ι → ι → ℕ := fun u w => A u w + A w u with hG
  set θ : ℝ := (2 * j - 1 : ℝ) / (m + 2) with hθdef
  have hθ : 0 < θ := by
    rw [hθdef]
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    apply div_pos <;> linarith
  set X := Xs m A with hX
  set Y := Ys m A with hY
  set z : ι → ℝ := fun u => ζ X G u0 θ s u - τ with hzdef
  set Mr : ℝ := (m : ℝ) + 1 + j with hMr
  set yr : ℝ := (#Y : ℝ) with hyr
  set tt : ℝ := τ * (2 * Mr) with htt
  set br : ℝ := (Mr - j) * (tt - 1) - (1 + tt) with hbrdef
  set Qf : ℝ := θ * ∑ u ∈ X, z u ^ 2 + ∑ u ∈ X, z u * ∑ w ∈ X, z w * Φ G u w with hQf
  have hr0Y : r0 ∈ Y := mem_Ys.mpr hr0
  have hy1 : (1 : ℝ) ≤ yr := by
    rw [hyr]; exact_mod_cast card_pos.mpr ⟨r0, hr0Y⟩
  -- the two vectors
  set F : ι → ℝ := fun l => ∑ u ∈ X, z u * (Bn A u l : ℝ) with hF
  set V : ι → ℝ := fun l => ∑ r ∈ Y, (1 : ℝ) * (Bn A r l : ℝ) with hV
  have hFF : ∑ l, F l ^ 2 = (m + 2) * Qf := by
    have g := N.gram z
    have hz' : ∑ u ∈ X, z u = 0 := hz
    rw [hz'] at g
    simp only [hF]
    rw [g, hQf, hθdef]
    field_simp
    ring
  have hVV : ∑ l, V l ^ 2 = 2 * Mr * yr * (yr + 1) := by
    simp only [hV]
    rw [sum_sq_lin]
    have inner : ∀ r ∈ Y, ∑ r' ∈ Y, (1 : ℝ) * ∑ l, (Bn A r l : ℝ) * (Bn A r' l : ℝ) =
        2 * Mr * yr + 2 * Mr := by
      intro r hr
      have e : ∀ r' ∈ Y, (1 : ℝ) * ∑ l, (Bn A r l : ℝ) * (Bn A r' l : ℝ) =
          2 * Mr + if r = r' then 2 * Mr else 0 := by
        intro r' hr'
        have := N.YY_ip hjo (mem_Ys.mp hr) (mem_Ys.mp hr')
        push_cast at this
        rw [one_mul, this]
      rw [sum_congr rfl e, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq, if_pos hr]
      ring
    rw [sum_congr rfl fun r hr => by rw [one_mul, inner r hr], sum_const, nsmul_eq_mul]
    ring
  -- `⟨F, V⟩`
  set a : ι → ℝ := fun u => 2 * ∑ r ∈ Y, ((∑ l, tI A r l * Bn A u l : ℕ) : ℝ) with ha
  have hFV : ∑ l, F l * V l = ∑ u ∈ X, z u * a u := by
    simp only [hF, hV, one_mul]
    rw [sum_mul_lin]
    refine sum_congr rfl fun u hu => ?_
    congr 1
    simp only [ha]
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have := N.XY_ip (mem_Xs.mp hu) (mem_Ys.mp hr)
    push_cast at this ⊢
    rw [this]
  -- values of `a`
  have aQ : ∀ u ∈ X.filter (fun u => ¬ Lk A u r0), a u = 2 * yr * Mr := by
    intro u hu
    have hu' := mem_filter.mp hu
    have hux := mem_Xs.mp hu'.1
    simp only [ha]
    have e : ∀ r ∈ Y, ((∑ l, tI A r l * Bn A u l : ℕ) : ℝ) = Mr := by
      intro r hr
      have hnl : ¬ Lk A u r := fun h' => hu'.2 ((N.Lk_iff hjo hux (mem_Ys.mp hr) hr0).mp h')
      rw [N.S_unlinked hux (mem_Ys.mp hr) hnl, hMr]; push_cast; ring
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul, hyr]; ring
  have aP : ∀ u ∈ X.filter (fun u => Lk A u r0), 2 * yr * (j - 1) ≤ a u ∧ a u ≤ 2 * yr * j := by
    intro u hu
    have hu' := mem_filter.mp hu
    have hux := mem_Xs.mp hu'.1
    have hl : ∀ r ∈ Y, Lk A u r := fun r hr => (N.Lk_iff hjo hux hr0 (mem_Ys.mp hr)).mp hu'.2
    simp only [ha]
    have b1 : ∑ r ∈ Y, ((∑ l, tI A r l * Bn A u l : ℕ) : ℝ) ≤ ∑ r ∈ Y, (j : ℝ) :=
      sum_le_sum fun r hr => by exact_mod_cast N.S_linked hux (mem_Ys.mp hr) (hl r hr)
    have b2 : ∑ r ∈ Y, ((j : ℝ) - 1) ≤ ∑ r ∈ Y, ((∑ l, tI A r l * Bn A u l : ℕ) : ℝ) :=
      sum_le_sum fun r hr => by
        have := N.S_linked' hux (mem_Ys.mp hr) (hl r hr)
        have : (j : ℝ) ≤ ((∑ l, tI A r l * Bn A u l : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
    rw [sum_const, nsmul_eq_mul] at b1 b2
    constructor <;> linarith
  -- sides
  have hPX : X.filter (fun u => Lk A u r0) ⊆ X := filter_subset _ _
  have hu0x := mem_Xs.mp hu0
  have hcls : cls X G u0 ⊆ X.filter (fun u => Lk A u r0) := by
    intro w hw
    obtain ⟨p, hp⟩ := hN
    have hwX := (mem_cls.mp hw).1
    have hp' : p ∈ par X G w := by rw [N.hyp.par_eq_of_cls hu0 hw]; exact hp
    obtain ⟨hpX, hpu, hGp⟩ := mem_par.mp hp
    obtain ⟨-, hpw, hGw⟩ := mem_par.mp hp'
    have x1 := N.link_xor hu0x (mem_Xs.mp hpX) (Ne.symm hpu) hGp hr0
    have x2 := N.link_xor (mem_Xs.mp hwX) (mem_Xs.mp hpX) (Ne.symm hpw) hGw hr0
    exact mem_filter.mpr ⟨hwX, by tauto⟩
  have hdisj : Disjoint (X.filter (fun u => Lk A u r0)) (par X G u0) := by
    rw [disjoint_left]
    intro w hw hp
    obtain ⟨hpX, hpu, hGp⟩ := mem_par.mp hp
    have x1 := N.link_xor hu0x (mem_Xs.mp hpX) (Ne.symm hpu) hGp hr0
    exact (x1.mp hL) (mem_filter.mp hw).2
  have hsP : ∑ u ∈ X.filter (fun u => Lk A u r0), ζ X G u0 θ s u = 1 :=
    sum_ζ_side hu0 _ hPX hcls hdisj
  have hcP : (#(X.filter (fun u => Lk A u r0)) : ℝ) = 2 * Mr := by
    rw [N.card_link hjo hr0, hMr]; push_cast; ring
  have hzP : ∑ u ∈ X.filter (fun u => Lk A u r0), z u = 1 - tt := by
    simp only [hzdef]
    rw [sum_sub_distrib, hsP, sum_const, nsmul_eq_mul, hcP, htt]; ring
  have hzQ : ∑ u ∈ X.filter (fun u => ¬ Lk A u r0), z u = -(1 - tt) := by
    have := sum_filter_add_sum_filter_not X (fun u => Lk A u r0) z
    have hz' : ∑ u ∈ X, z u = 0 := hz
    rw [hz', hzP] at this
    linarith
  -- the lower bound for `⟨F, V⟩`
  have hlow : 2 * yr * br ≤ ∑ u ∈ X, z u * a u := by
    rw [← sum_filter_add_sum_filter_not X (fun u => Lk A u r0)]
    have eQ : ∑ u ∈ X.filter (fun u => ¬ Lk A u r0), z u * a u = 2 * yr * Mr * (-(1 - tt)) := by
      rw [← hzQ, mul_sum]
      exact sum_congr rfl fun u hu => by rw [aQ u hu]; ring
    have eP : ∑ u ∈ X.filter (fun u => Lk A u r0), (-2 * yr * (Mr - j) * z u - 2 * yr *
        ζ X G u0 θ s u) ≤ ∑ u ∈ X.filter (fun u => Lk A u r0), z u * (a u - 2 * yr * Mr) := by
      refine sum_le_sum fun u hu => ?_
      obtain ⟨a1, a2⟩ := aP u hu
      have hζ := ζ_nonneg (X := X) (G := G) (u0 := u0) (s := s) hθ hs hN u
      have d0 : 0 ≤ 2 * yr * j - a u := by linarith
      have d1 : 2 * yr * j - a u ≤ 2 * yr := by linarith
      have p1 := mul_nonneg hτ d0
      have p2 := mul_le_mul_of_nonneg_left d1 hζ
      simp only [hzdef]
      nlinarith
    have eP' : ∑ u ∈ X.filter (fun u => Lk A u r0), z u * (a u - 2 * yr * Mr) =
        ∑ u ∈ X.filter (fun u => Lk A u r0), z u * a u - 2 * yr * Mr * (1 - tt) := by
      rw [← hzP, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun u _ => by ring
    have eP'' : ∑ u ∈ X.filter (fun u => Lk A u r0), (-2 * yr * (Mr - j) * z u - 2 * yr *
        ζ X G u0 θ s u) = -2 * yr * (Mr - j) * (1 - tt) - 2 * yr := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hzP, hsP]; ring
    rw [eQ]
    have htt0 : 0 ≤ tt := by rw [htt]; positivity
    have hy0 : 0 ≤ yr := by linarith
    rw [hbrdef]
    nlinarith
  -- Cauchy–Schwarz
  have cs := sum_mul_sq_le_sq_mul_sq univ F V
  rw [hFF, hVV, hFV] at cs
  have hb2 : (2 * yr * br) ^ 2 ≤ (∑ u ∈ X, z u * a u) ^ 2 := by
    have : 0 ≤ 2 * yr * br := by have := hbr; positivity
    exact pow_le_pow_left₀ this hlow 2
  have hM0 : 0 < Mr := by rw [hMr]; positivity
  have hm2 : (0 : ℝ) < m + 2 := by positivity
  rw [div_le_iff₀ (by positivity)]
  have h4 : 2 * yr * (2 * yr * br ^ 2) ≤ 2 * yr * (Qf * ((m + 2) * Mr * (yr + 1))) := by
    nlinarith
  exact le_of_mul_le_mul_left h4 (by linarith)

/-! ### The test for odd `j` (Proposition `p:famall`(a)) -/

lemma th_pos : 0 < ((2 * j - 1 : ℝ) / (m + 2)) := by
  have : (1 : ℝ) ≤ j := by exact_mod_cast N.hj
  apply div_pos <;> linarith

lemma zsum {u0 : ι} (hu0 : u0 ∈ (Xs m A)) {s : ℝ} (hN : (par (Xs m A) (fun u w => A u w + A w u) u0).Nonempty) :
    ∑ u ∈ (Xs m A), (ζ (Xs m A) (fun u w => A u w + A w u) u0 ((2 * j - 1 : ℝ) / (m + 2)) s u - (1 + s) / #(Xs m A)) = 0 := by
  have hx : (0 : ℝ) < #(Xs m A) := by exact_mod_cast card_pos.mpr ⟨u0, hu0⟩
  rw [sum_sub_distrib, ClassTest.sum_ζ_one hu0 N.th_pos hN, sum_const, nsmul_eq_mul]
  have : (#(Xs m A) : ℝ) * ((1 + s) / #(Xs m A)) = 1 + s := by
    rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hx.ne'
  rw [this]; ring

/-- One run of the test: the quadratic form at `ζ - τ`, `τ = (1 + s)/x`, lies in `[0, V]`. -/
lemma test_step {u0 : ι} (hu0 : u0 ∈ (Xs m A)) (hmax : ∀ w ∈ (Xs m A), cs (Xs m A) (fun u w => A u w + A w u) w ≤ cs (Xs m A) (fun u w => A u w + A w u) u0)
    {k s ρ1 ρ2 R : ℝ} (hk : 1 ≤ k) (hs : 0 < s) (hi : ((2 * j - 1 : ℝ) / (m + 2)) * (2 + 2 * k + s ^ 2) ≤ s ^ 2 * k)
    (hN : (#(par (Xs m A) (fun u w => A u w + A w u) u0) : ℝ) = cs (Xs m A) (fun u w => A u w + A w u) u0 + k)
    (h1 : ∀ u ∈ cls (Xs m A) (fun u w => A u w + A w u) u0, rs (Xs m A) (fun u w => A u w + A w u) u = ρ1) (h2 : ∀ u ∈ par (Xs m A) (fun u w => A u w + A w u) u0, rs (Xs m A) (fun u w => A u w + A w u) u = ρ2)
    (hR : ∑ u ∈ (Xs m A), rs (Xs m A) (fun u w => A u w + A w u) u = R) :
    ((2 * j - 1 : ℝ) / (m + 2)) * ∑ u ∈ (Xs m A), (ζ (Xs m A) (fun u w => A u w + A w u) u0 ((2 * j - 1 : ℝ) / (m + 2)) s u - (1 + s) / #(Xs m A)) ^ 2 + ∑ u ∈ (Xs m A), (ζ (Xs m A) (fun u w => A u w + A w u) u0 ((2 * j - 1 : ℝ) / (m + 2)) s u - (1 + s) / #(Xs m A)) * ∑ w ∈ (Xs m A), (ζ (Xs m A) (fun u w => A u w + A w u) u0 ((2 * j - 1 : ℝ) / (m + 2)) s w - (1 + s) / #(Xs m A)) * Φ (fun u w => A u w + A w u) u w ≤ Cert17.Vt ((2 * j - 1 : ℝ) / (m + 2)) k s ((1 + s) / #(Xs m A)) ρ1 ρ2 #(Xs m A) R ∧ 0 ≤ ((2 * j - 1 : ℝ) / (m + 2)) * ∑ u ∈ (Xs m A), (ζ (Xs m A) (fun u w => A u w + A w u) u0 ((2 * j - 1 : ℝ) / (m + 2)) s u - (1 + s) / #(Xs m A)) ^ 2 + ∑ u ∈ (Xs m A), (ζ (Xs m A) (fun u w => A u w + A w u) u0 ((2 * j - 1 : ℝ) / (m + 2)) s u - (1 + s) / #(Xs m A)) * ∑ w ∈ (Xs m A), (ζ (Xs m A) (fun u w => A u w + A w u) u0 ((2 * j - 1 : ℝ) / (m + 2)) s w - (1 + s) / #(Xs m A)) * Φ (fun u w => A u w + A w u) u w ∧ (par (Xs m A) (fun u w => A u w + A w u) u0).Nonempty := by
  have hc0 := ClassTest.cs_pos (G := (fun u w => A u w + A w u)) hu0
  have hNe : (par (Xs m A) (fun u w => A u w + A w u) u0).Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #(par (Xs m A) (fun u w => A u w + A w u) u0) := by linarith
    exact_mod_cast this
  refine ⟨?_, N.quad_nonneg _ (N.zsum hu0 hNe), hNe⟩
  have := N.hyp.test_le hu0 hmax hk hs N.th_pos hi hN h1 h2 ((1 + s) / #(Xs m A))
  rw [hR] at this
  exact this

/-- **Proposition `p:famall`(a)** for odd `j ≥ 7`, `m ≥ 3j`: there is no `X` index. -/
theorem no_X (hjo : Odd j) (hj7 : 7 ≤ j) (hx : (Xs m A).Nonempty) : False := by
  have hm := N.hm
  have hjm := N.hjm
  obtain ⟨u0, hu0, hmax⟩ := (Xs m A).exists_max_image (cs (Xs m A) (fun u w => A u w + A w u)) hx
  have hu0x := mem_Xs.mp hu0
  have hcXY := N.card_XY
  have hrsN : ∀ u ∈ (Xs m A), (#(par (Xs m A) (fun u w => A u w + A w u) u) : ℝ) = cs (Xs m A) (fun u w => A u w + A w u) u - rs (Xs m A) (fun u w => A u w + A w u) u := fun u _ => by
    rw [N.hyp.rs_eq]; ring
  have hj7r : (7 : ℝ) ≤ j := by exact_mod_cast hj7
  rcases (Ys m A).eq_empty_or_nonempty with hY0 | ⟨r0, hr0⟩
  · -- `y = 0`
    have hrs : ∀ u ∈ (Xs m A), rs (Xs m A) (fun u w => A u w + A w u) u = -(2 * j - 1 : ℝ) := fun u hu => by
      rw [N.rs_ell (mem_Xs.mp hu), hY0]; simp
    have hxr : (#(Xs m A) : ℝ) = 4 * m + 3 + 2 * j := by
      rw [hY0, card_empty, add_zero] at hcXY; exact_mod_cast hcXY
    obtain ⟨hs, hi, hV⟩ := Cert17.passA j m hj7 hjm
    obtain ⟨h1, h2, -⟩ := N.test_step hu0 hmax (k := 2 * j - 1) (ρ1 := -(2 * j - 1))
      (ρ2 := -(2 * j - 1)) (R := -(2 * j - 1) * (4 * m + 3 + 2 * j)) (by linarith) hs hi
      (by rw [hrsN u0 hu0, hrs u0 hu0]; ring) (fun u hu => hrs u (ClassTest.cls_sub hu))
      (fun u hu => hrs u (ClassTest.par_sub hu))
      (by rw [sum_congr rfl hrs, sum_const, nsmul_eq_mul, hxr]; ring)
    rw [hxr] at h1 h2
    linarith
  · have hr0' := mem_Ys.mp hr0
    have hy := N.famA hjo hr0'
    have hyr : (#(Xs m A) : ℝ) = 4 * m + 3 + 2 * j - #(Ys m A) := by
      have : (#(Xs m A) : ℝ) + #(Ys m A) = 4 * m + 3 + 2 * j := by exact_mod_cast hcXY
      linarith
    have hP := N.card_link hjo hr0'
    have hPQ := card_filter_add_card_filter_not (s := (Xs m A)) (fun u => Lk A u r0)
    have hPr : (#((Xs m A).filter fun u => Lk A u r0) : ℝ) = 2 * ((m : ℝ) + 1 + j) := by
      rw [hP]; push_cast; ring
    have hQr : (#((Xs m A).filter fun u => ¬ Lk A u r0) : ℝ) = #(Xs m A) - 2 * ((m : ℝ) + 1 + j) := by
      have : (#((Xs m A).filter fun u => Lk A u r0) : ℝ) +
          #((Xs m A).filter fun u => ¬ Lk A u r0) = #(Xs m A) := by exact_mod_cast hPQ
      linarith
    have hR : ∑ u ∈ (Xs m A), rs (Xs m A) (fun u w => A u w + A w u) u = 2 * ((m : ℝ) + 1 + j) * (-(2 * j - 1) + #(Ys m A)) +
        (4 * m + 3 + 2 * j - #(Ys m A) - 2 * ((m : ℝ) + 1 + j)) * (-(2 * j - 1) - #(Ys m A)) := by
      rw [← sum_filter_add_sum_filter_not (Xs m A) (fun u => Lk A u r0)]
      rw [sum_congr rfl (fun u hu => N.rs_P hjo (mem_Xs.mp (mem_filter.mp hu).1) hr0'
          (mem_filter.mp hu).2),
        sum_congr rfl (fun u hu => N.rs_Q hjo (mem_Xs.mp (mem_filter.mp hu).1) hr0'
          (mem_filter.mp hu).2),
        sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hPr, hQr, hyr]
    have hside : ∀ p ∈ par (Xs m A) (fun u w => A u w + A w u) u0, (Lk A p r0 ↔ ¬ Lk A u0 r0) := fun p hp => by
      obtain ⟨hpX, hpu, hGp⟩ := mem_par.mp hp
      have := N.link_xor hu0x (mem_Xs.mp hpX) (Ne.symm hpu) hGp hr0'
      tauto
    have hcls : ∀ u ∈ cls (Xs m A) (fun u w => A u w + A w u) u0, rs (Xs m A) (fun u w => A u w + A w u) u = rs (Xs m A) (fun u w => A u w + A w u) u0 := fun u hu =>
      N.hyp.rs_cls hu0 hu
    have hy0 : (0 : ℝ) ≤ #(Ys m A) := by positivity
    by_cases hL : Lk A u0 r0
    · -- `σ = +1`
      have hrs0 := N.rs_P hjo hu0x hr0' hL
      obtain ⟨hs, hi, hk1, -, hbr, hV⟩ := Cert17.passC j m _ hj7 hjo hjm hy
      obtain ⟨h1, -, hNe⟩ := N.test_step hu0 hmax (k := 2 * j - 1 - #(Ys m A))
        (ρ1 := -(2 * j - 1) + #(Ys m A)) (ρ2 := -(2 * j - 1) - #(Ys m A)) hk1 hs hi
        (by rw [hrsN u0 hu0, hrs0]; ring)
        (fun u hu => by rw [hcls u hu, hrs0])
        (fun u hu => N.rs_Q hjo (mem_Xs.mp (ClassTest.par_sub hu)) hr0'
          (fun h => (hside u hu).mp h hL))
        hR
      have hpen := N.penalty hjo hr0' hu0 hL (s := 2) (τ := (1 + 2) / #(Xs m A)) (by norm_num)
        (by positivity) hNe (N.zsum hu0 hNe) (by rw [hyr]; exact hbr)
      rw [hyr] at h1 hpen
      linarith
    · -- `σ = -1`
      have hrs0 := N.rs_Q hjo hu0x hr0' hL
      obtain ⟨hs, hi, hV⟩ := Cert17.passB j m _ hj7 hjm hy
      obtain ⟨h1, h2, -⟩ := N.test_step hu0 hmax (k := 2 * j - 1 + #(Ys m A))
        (ρ1 := -(2 * j - 1) - #(Ys m A)) (ρ2 := -(2 * j - 1) + #(Ys m A)) (by linarith) hs hi
        (by rw [hrsN u0 hu0, hrs0]; ring)
        (fun u hu => by rw [hcls u hu, hrs0])
        (fun u hu => N.rs_P hjo (mem_Xs.mp (ClassTest.par_sub hu)) hr0' ((hside u hu).mpr hL))
        hR
      rw [hyr] at h1 h2
      linarith

end NF

/-! ### Row types for `j ≥ 7`, `m ≥ 3j` (Lemma `l:famtypes2`) -/

/-- The two polynomial inequalities, after `j = J + 8`, `m = 3j + t` or `j = J + 7`,
`m = 3j + 1 + t`: all coefficients are positive. -/
lemma arith_poly {j m : ℝ} (h : (∃ J t : ℝ, 0 ≤ J ∧ 0 ≤ t ∧ j = J + 8 ∧ m = 3 * j + t) ∨
    (∃ J t : ℝ, 0 ≤ J ∧ 0 ≤ t ∧ j = J + 7 ∧ m = 3 * j + 1 + t)) :
    (2 * m + 2 + 2 * j) * (3 * m + 3 + 2 * j) ^ 2 < (m ^ 2 + 6 * m + 5 + 4 * j) ^ 2 ∧
    0 < 9 * (m ^ 2 + 6 * m + 5 + 4 * j) + 9 * (2 * m + 2 + 2 * j) - (2 * m + 2 + 2 * j) ^ 2 -
      27 * (3 * m + 3 + 2 * j) := by
  rcases h with ⟨J, t, hJ, ht, rfl, rfl⟩ | ⟨J, t, hJ, ht, rfl, rfl⟩
  · constructor
    · rw [← sub_pos]
      have e : ((3 * (J + 8) + t) ^ 2 + 6 * (3 * (J + 8) + t) + 5 + 4 * (J + 8)) ^ 2 -
          (2 * (3 * (J + 8) + t) + 2 + 2 * (J + 8)) * (3 * (3 * (J + 8) + t) + 3 + 2 * (J + 8)) ^ 2
          = 81*J^4 + 108*J^3*t + 2020*J^3 + 54*J^2*t^2 + 2194*J^2*t + 17180*J^2 + 12*J*t^3 +
            776*J*t^2 + 14284*J*t + 52944*J + t^4 + 90*t^3 + 2744*t^2 + 29158*t + 26503 := by ring
      rw [e]; positivity
    · have e : 9 * ((3 * (J + 8) + t) ^ 2 + 6 * (3 * (J + 8) + t) + 5 + 4 * (J + 8)) +
          9 * (2 * (3 * (J + 8) + t) + 2 + 2 * (J + 8)) - (2 * (3 * (J + 8) + t) + 2 + 2 * (J + 8)) ^ 2 -
          27 * (3 * (3 * (J + 8) + t) + 3 + 2 * (J + 8))
          = 17*J^2 + 22*J*t + 213*J + 5*t^2 + 159*t + 594 := by ring
      rw [e]; positivity
  · constructor
    · rw [← sub_pos]
      have e : ((3 * (J + 7) + 1 + t) ^ 2 + 6 * (3 * (J + 7) + 1 + t) + 5 + 4 * (J + 7)) ^ 2 -
          (2 * (3 * (J + 7) + 1 + t) + 2 + 2 * (J + 7)) *
            (3 * (3 * (J + 7) + 1 + t) + 3 + 2 * (J + 7)) ^ 2
          = 81*J^4 + 108*J^3*t + 1804*J^3 + 54*J^2*t^2 + 1978*J^2*t + 13530*J^2 + 12*J*t^3 +
            704*J*t^2 + 11592*J*t + 35220*J + t^4 + 82*t^3 + 2262*t^2 + 21242*t + 7861 := by ring
      rw [e]; positivity
    · have e : 9 * ((3 * (J + 7) + 1 + t) ^ 2 + 6 * (3 * (J + 7) + 1 + t) + 5 + 4 * (J + 7)) +
          9 * (2 * (3 * (J + 7) + 1 + t) + 2 + 2 * (J + 7)) -
          (2 * (3 * (J + 7) + 1 + t) + 2 + 2 * (J + 7)) ^ 2 -
          27 * (3 * (3 * (J + 7) + 1 + t) + 3 + 2 * (J + 7))
          = 17*J^2 + 22*J*t + 201*J + 5*t^2 + 147*t + 540 := by ring
      rw [e]; positivity

/-- A row with largest entry `M ≤ m` and second largest entry `c` has sum of squares less than
`n + λ`, for `j ≥ 7`, `m ≥ 3j`. -/
lemma arith17 {j m : ℕ} (hj : 7 ≤ j) (hjm : 3 * j ≤ m) (M c : ℕ) (hcM : c ≤ M) (hMm : M ≤ m)
    (hcl : c * M ≤ 2 * m + 2 + 2 * j) :
    M ^ 2 + c * (3 * m + 3 + 2 * j) < m ^ 2 + 6 * m + 5 + 4 * j + c * M := by
  by_cases hc2 : c ≤ 2
  · interval_cases c <;> nlinarith
  by_cases h721 : j = 7 ∧ m = 21
  · obtain ⟨rfl, rfl⟩ := h721
    have : M ≤ 19 := by nlinarith
    interval_cases M <;> interval_cases c <;> omega
  · have hc3 : 3 ≤ c := by omega
    have key := arith_poly (j := (j : ℝ)) (m := (m : ℝ)) (by
      have hjr : (7 : ℝ) ≤ j := by exact_mod_cast hj
      have hjmr : 3 * (j : ℝ) ≤ m := by exact_mod_cast hjm
      by_cases h8 : 8 ≤ j
      · have h8r : (8 : ℝ) ≤ j := by exact_mod_cast h8
        exact Or.inl ⟨j - 8, m - 3 * j, by linarith, by linarith, by ring, by ring⟩
      · have h1 : 3 * j + 1 ≤ m := by omega
        have h1r : 3 * (j : ℝ) + 1 ≤ m := by exact_mod_cast h1
        exact Or.inr ⟨j - 7, m - 3 * j - 1, by linarith, by linarith, by ring, by ring⟩)
    have hc0 : (0 : ℝ) ≤ c := by positivity
    have hclr : (c : ℝ) * M ≤ 2 * m + 2 + 2 * j := by exact_mod_cast hcl
    have hcMr : (c : ℝ) ≤ M := by exact_mod_cast hcM
    have hc3r : (3 : ℝ) ≤ c := by exact_mod_cast hc3
    have hM3 : (M : ℝ) ≤ (2 * m + 2 + 2 * j) / 3 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    have hl : (0 : ℝ) < 2 * m + 2 + 2 * j := by positivity
    have h := Three.arith_gen ((2 * m + 2 + 2 * j) / 3) M c (2 * m + 2 + 2 * j) (3 * m + 3 + 2 * j)
      ((m : ℝ) ^ 2 + 6 * m + 5 + 4 * j) hl (by linarith) hc0 hcMr hM3 hclr (by positivity) key.1
      (by
        have e : ((2 * m + 2 + 2 * j : ℝ) / 3) * (((m : ℝ) ^ 2 + 6 * m + 5 + 4 * j) +
            (2 * m + 2 + 2 * j)) - ((2 * m + 2 + 2 * j : ℝ) / 3) ^ 3 -
            (2 * m + 2 + 2 * j) * (3 * m + 3 + 2 * j) =
            (2 * m + 2 + 2 * j) / 27 * (9 * ((m : ℝ) ^ 2 + 6 * m + 5 + 4 * j) +
              9 * (2 * m + 2 + 2 * j) - (2 * m + 2 + 2 * j) ^ 2 - 27 * (3 * m + 3 + 2 * j)) := by
          ring
        rw [e]
        exact mul_pos (by positivity) key.2)
    have h' : (M : ℝ) ^ 2 + c * (3 * m + 3 + 2 * j) < m ^ 2 + 6 * m + 5 + 4 * j + c * M := by
      nlinarith
    exact_mod_cast h'

/-- **Lemma `l:famtypes2`** for one row. -/
theorem types (hj : 7 ≤ j) (hjm : 3 * j ≤ m) (v : ι → ℕ) (hc2 : 2 ≤ Fintype.card ι)
    (hs : ∑ c, v c = 3 * m + 3 + 2 * j) (hq : ∑ c, v c * v c = m ^ 2 + 6 * m + 5 + 4 * j)
    (hp : ∀ c c', c ≠ c' → v c * v c' ≤ 2 * m + 2 + 2 * j) : IsX j m v ∨ IsY j m v := by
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
    have ha := arith17 hj hjm (v c0) (v c1) (hmax c1 (mem_univ _)) hM hcl
    have e : v c1 * (v c0 + ∑ d ∈ univ.erase c0, v d) = v c1 * (3 * m + 3 + 2 * j) := by rw [hs]
    nlinarith

/-! ### All rows `Y` and the orbit matrix -/

/-- Lemma `l:famrel`(b) for odd `j`: all rows `Y` is impossible. -/
theorem no_allY (hjm : 3 * j ≤ m) (hj : 1 ≤ j) (h : Sol j m A)
    (rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i)) (hd : ∀ i, m + 1 ≤ A i i)
    (hall : ∀ i, A i i = m + 1) (hodd : Odd j) : False := by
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
  obtain ⟨t, ht⟩ := Family7.po_four rowT hd (by omega) hall w l
  obtain ⟨k, hk⟩ := hodd
  rcases Y_off rowT hd (by omega) (hall l) (Ne.symm hwl) with h2 | h2 <;>
  rw [h2] at e <;> omega

/-- **Theorem 1.7(c)**, `k ≡ 1 (mod 4)`, for the orbit matrix: for odd `j ≥ 7` and `m ≥ 3j`
there is no matrix as in Lemma `l:orbit` with `v = 4m + 3 + 2j`, `K = 3m + 3 + 2j`,
`λ = 2m + 2 + 2j`. -/
theorem no_matrix (hj7 : 7 ≤ j) (hjo : Odd j) (hjm : 3 * j ≤ m) (h : Sol j m A) : False := by
  have rowT : ∀ i, IsX j m (A i) ∨ IsY j m (A i) := fun i =>
    types hj7 hjm (A i) (by rw [h.card]; omega) (h.row i) (row_sq h i)
      fun _ _ hne => Family7.row_prod h i hne
  have colT : ∀ c, IsX j m (fun i => A i c) ∨ IsY j m (fun i => A i c) := fun i =>
    types hj7 hjm (fun l => A l i) (by rw [h.card]; omega) (h.tr.row i) (row_sq h.tr i)
      fun _ _ hne => Family7.row_prod h.tr i hne
  obtain ⟨π, hπ⟩ := Family7.exists_nf (by omega) rowT colT
  have hB := h.perm π
  have rowTB : ∀ i, IsX j m (fun l => A i (π l)) ∨ IsY j m (fun l => A i (π l)) := fun i => by
    rcases rowT i with hX | hY'
    · exact Or.inl (hX.comp π)
    · exact Or.inr (hY'.comp π)
  have colTB : ∀ c, IsX j m (fun i => A i (π c)) ∨ IsY j m (fun i => A i (π c)) :=
    fun c => colT (π c)
  by_cases hx : ∃ u, A u (π u) = m + 2
  · obtain ⟨u, hu⟩ := hx
    have N : NF j m (fun i l => A i (π l)) := ⟨hB, rowTB, colTB, hπ, by omega, hjm⟩
    exact N.no_X hjo hj7 ⟨u, mem_Xs.mpr hu⟩
  · push_neg at hx
    have hall : ∀ i, A i (π i) = m + 1 := fun i =>
      (diag_cases (A := fun i l => A i (π l)) rowTB hπ (by omega) i).resolve_right (hx i)
    exact no_allY (A := fun i l => A i (π l)) hjm (by omega) hB rowTB hπ hall hjo

end Family7Odd

/-! ## Theorem 1.7(c) for `k ≡ 1 (mod 4)` -/

/-- **Theorem 1.7(c)**, case `k ≡ 1 (mod 4)`. Let `k ≥ 13`, `k ≡ 1 (mod 4)`,
`n = (m + 2)² + k`, `m ≥ 3(k + 1)/2`, and let `p = n - m` be prime. Then a projective plane of
order `n` has no collineation `σ` of order `p` (`σ ^ p = 1`, `σ ≠ 1`) that fixes a subplane of
order `m` pointwise. -/
theorem Family7.no_collineation_c1 {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}
    (pl : ProjectivePlane P L n) (σ : Collineation pl) (k m p : ℕ) [Fact p.Prime]
    (hk : k % 4 = 1) (hk13 : 13 ≤ k) (hmk : 3 * (k + 1) ≤ 2 * m) (hn : n = (m + 2) ^ 2 + k)
    (hp : p = n - m) (hσ : σ.toP ^ p = 1) (hσ1 : σ.toP ≠ 1)
    (S : Finset P) (T : Finset L) (hS : BandPlane.IsSubplane pl S T m)
    (hfix : ∀ x ∈ S, σ.toP x = x) : False := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j - 1 := ⟨(k + 1) / 2, by omega⟩
  have hjo : Odd j := ⟨(j - 1) / 2, by omega⟩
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
  · exact Family7Odd.no_matrix (by omega) hjo (by omega) hsol
  · rw [Fintype.card_fin]; omega
  · rw [hrow]; omega
  · rw [hcol]; omega
  · rw [hgram]; split_ifs <;> omega
  · rw [hgram']; split_ifs <;> omega

end Plane26

#print axioms Plane26.Family7Odd.no_matrix
#print axioms Plane26.Family7.no_collineation_c1
