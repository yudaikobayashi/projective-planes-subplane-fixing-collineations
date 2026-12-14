import Mathlib

/-!
# The class matrix and the test vector (Sections `s:famglobal`, `s:famall` of the paper)

An abstract form of Lemmas `l:famgram`, `l:famy0` and `l:famtest`. `X` is a finite set of indices
with a symmetric function `G` (in the application `G(u, w) = B_uw + B_wu`) taking the values
`0, 1, 2` on distinct indices, such that twins (`G = 0`) form classes on which `G` is constant
(Lemma `l:famtri`), and the partner graph (`G = 2`) has no triangle (Lemma `l:famtwo`).

`Φ(u, w)` is `1` on a class (including `u = w`), `-1` between partners and `0` otherwise;
`r(u) = ∑_w Φ(u, w) = |class of u| - |partners of u|` (Lemma `l:famgram`(b)).

For an index `u0` of largest class size `c0`, with partner set `N` (`|N| = c0 + k`), the test
vector `ζ` is `1/c0` on the class of `u0` and `(s/W)/(c(w) + θ)` on `w ∈ N`, where
`W = ∑_{w ∈ N} 1/(c(w) + θ)`. Then (`quad_zeta`)
`θ ∑ ζ² + ζᵀ Φ ζ = 1 + θ/c0 - 2s + s²/W`, and (`famtest_bound`, Lemma `l:famtest`)
this is at most `1 + θ/k + s²(k + θ)/(2k) - 2s` if `θ(2 + 2k + s²) ≤ s² k`.
-/

open Finset
open scoped Classical

namespace Plane26
namespace ClassTest

variable {ι : Type*}

/-- `w = u` or `w` is a twin of `u`. -/
def Tw (G : ι → ι → ℕ) (u w : ι) : Prop := w = u ∨ G u w = 0

/-- Hypotheses on `G` over `X`. -/
structure Hyp (X : Finset ι) (G : ι → ι → ℕ) : Prop where
  symm : ∀ u w, G u w = G w u
  le2 : ∀ u ∈ X, ∀ w ∈ X, u ≠ w → G u w ≤ 2
  const : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ≠ b → a ≠ c → b ≠ c → G a b = 0 → G a c = G b c
  tri : ∀ u ∈ X, ∀ a ∈ X, ∀ b ∈ X, u ≠ a → u ≠ b → a ≠ b → G u a = 2 → G u b = 2 → G a b ≠ 2

/-- The class of `u`. -/
noncomputable def cls (X : Finset ι) (G : ι → ι → ℕ) (u : ι) : Finset ι := X.filter (Tw G u)
/-- The partners of `u`. -/
noncomputable def par (X : Finset ι) (G : ι → ι → ℕ) (u : ι) : Finset ι :=
  X.filter fun w => w ≠ u ∧ G u w = 2
/-- The matrix `Φ`. -/
noncomputable def Φ (G : ι → ι → ℕ) (u w : ι) : ℝ :=
  if Tw G u w then 1 else if G u w = 2 then -1 else 0
/-- Row sums of `Φ`. -/
noncomputable def rs (X : Finset ι) (G : ι → ι → ℕ) (u : ι) : ℝ := ∑ w ∈ X, Φ G u w
/-- Class sizes, as real numbers. -/
noncomputable def cs (X : Finset ι) (G : ι → ι → ℕ) (u : ι) : ℝ := (#(cls X G u) : ℝ)

variable {X : Finset ι} {G : ι → ι → ℕ}

lemma mem_cls {u w : ι} : w ∈ cls X G u ↔ w ∈ X ∧ Tw G u w := mem_filter

lemma mem_par {u w : ι} : w ∈ par X G u ↔ w ∈ X ∧ w ≠ u ∧ G u w = 2 := mem_filter

lemma cls_sub {u : ι} : cls X G u ⊆ X := filter_subset _ _

lemma par_sub {u : ι} : par X G u ⊆ X := filter_subset _ _

lemma self_mem_cls {u : ι} (hu : u ∈ X) : u ∈ cls X G u := mem_cls.mpr ⟨hu, Or.inl rfl⟩

lemma cs_pos {u : ι} (hu : u ∈ X) : 1 ≤ cs X G u := by
  unfold cs
  have : 1 ≤ #(cls X G u) := card_pos.mpr ⟨u, self_mem_cls hu⟩
  exact_mod_cast this

namespace Hyp

variable (H : Hyp X G)
include H

lemma tw_symm {u w : ι} (h : Tw G u w) : Tw G w u := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [H.symm]; exact h)

lemma tw_trans {u w f : ι} (hu : u ∈ X) (hw : w ∈ X) (hf : f ∈ X) (h1 : Tw G u w)
    (h2 : Tw G w f) : Tw G u f := by
  rcases h1 with h1 | h1
  · subst h1; exact h2
  rcases h2 with h2 | h2
  · subst h2; exact Or.inr h1
  by_cases hfu : f = u
  · exact Or.inl hfu
  by_cases huw : u = w
  · subst huw; exact Or.inr h2
  by_cases hwf : w = f
  · subst hwf; exact Or.inr h1
  right
  rw [H.const u hu w hw f hf huw (Ne.symm hfu) hwf h1, h2]

lemma cls_eq {u w : ι} (hu : u ∈ X) (hw : w ∈ cls X G u) : cls X G w = cls X G u := by
  obtain ⟨hwX, hT⟩ := mem_cls.mp hw
  ext f
  simp only [mem_cls]
  constructor
  · rintro ⟨hf, h⟩; exact ⟨hf, H.tw_trans hu hwX hf hT h⟩
  · rintro ⟨hf, h⟩; exact ⟨hf, H.tw_trans hwX hu hf (H.tw_symm hT) h⟩

lemma cs_eq {u w : ι} (hu : u ∈ X) (hw : w ∈ cls X G u) : cs X G w = cs X G u := by
  unfold cs; rw [H.cls_eq hu hw]

/-- `G` is constant on classes. -/
lemma G_const {u a b : ι} (hu : u ∈ X) (ha : a ∈ cls X G u) (hb : b ∈ X) (hnb : ¬ Tw G u b) :
    G a b = G u b := by
  obtain ⟨haX, hT⟩ := mem_cls.mp ha
  rcases hT with hT | h0
  · rw [hT]
  · have hub : u ≠ b := fun e => hnb (Or.inl e.symm)
    have hab : a ≠ b := fun e => hnb (Or.inr (e ▸ h0))
    by_cases hua : u = a
    · rw [hua]
    · exact (H.const u hu a haX b hb hua hub hab h0).symm

lemma Φ_symm (u w : ι) : Φ G u w = Φ G w u := by
  have e1 : Tw G u w ↔ Tw G w u := ⟨H.tw_symm, H.tw_symm⟩
  simp only [Φ, e1, H.symm u w]

/-- Lemma `l:famgram`(b): `r(u) = |class| - |partners|`. -/
lemma rs_eq {u : ι} : rs X G u = cs X G u - (#(par X G u) : ℝ) := by
  have hpt : ∀ w ∈ X, Φ G u w =
      (if Tw G u w then (1 : ℝ) else 0) - (if w ≠ u ∧ G u w = 2 then (1 : ℝ) else 0) := by
    intro w _
    unfold Φ
    by_cases hT : Tw G u w
    · have : ¬ (w ≠ u ∧ G u w = 2) := by
        rintro ⟨hne, h2⟩
        rcases hT with h | h
        · exact hne h
        · omega
      simp [hT, this]
    · have hne : w ≠ u := fun e => hT (Or.inl e)
      by_cases h2 : G u w = 2 <;> simp [hT, hne, h2]
  unfold rs cs cls par
  rw [sum_congr rfl hpt, sum_sub_distrib, sum_boole, sum_boole]

/-- Partners of `u0` keep their classes inside the partner set. -/
lemma cls_sub_par {u0 w : ι} (hu0 : u0 ∈ X) (hw : w ∈ par X G u0) :
    cls X G w ⊆ par X G u0 := by
  obtain ⟨hwX, hwu, hG⟩ := mem_par.mp hw
  intro f hf
  obtain ⟨hfX, hT⟩ := mem_cls.mp hf
  have hnw : ¬ Tw G w u0 := by
    intro h
    rcases H.tw_symm h with h' | h'
    · exact hwu h'
    · omega
  have hfu : f ≠ u0 := by
    rintro rfl
    exact hnw hT
  refine mem_par.mpr ⟨hfX, hfu, ?_⟩
  rw [H.symm, H.G_const hwX hf hu0 hnw, H.symm, hG]

end Hyp

/-! ## The test vector -/

section test

variable (X G) in
/-- `W = ∑_{w ∈ N} 1/(c(w) + θ)`. -/
noncomputable def Wt (u0 : ι) (θ : ℝ) : ℝ := ∑ w ∈ par X G u0, 1 / (cs X G w + θ)

variable (X G) in
/-- The test vector `ζ`. -/
noncomputable def ζ (u0 : ι) (θ s : ℝ) (w : ι) : ℝ :=
  (if w ∈ cls X G u0 then 1 / cs X G u0 else 0) +
    (if w ∈ par X G u0 then s / Wt X G u0 θ / (cs X G w + θ) else 0)

lemma cls_par_disj {u0 : ι} : Disjoint (cls X G u0) (par X G u0) := by
  rw [disjoint_left]
  intro w h1 h2
  obtain ⟨-, hT⟩ := mem_cls.mp h1
  obtain ⟨-, hne, h2⟩ := mem_par.mp h2
  rcases hT with h | h
  · exact hne h
  · omega

lemma sum_mul_ite_mem (S T : Finset ι) (hT : T ⊆ S) (a : ι → ℝ) (f : ι → ℝ) :
    ∑ u ∈ S, (if u ∈ T then a u else 0) * f u = ∑ u ∈ T, a u * f u := by
  simp only [ite_mul, zero_mul]
  rw [sum_ite_mem, inter_eq_right.mpr hT]

lemma sum_ζ (u0 : ι) (θ s : ℝ) (f : ι → ℝ) :
    ∑ u ∈ X, ζ X G u0 θ s u * f u = (∑ u ∈ cls X G u0, f u) / cs X G u0 +
      ∑ u ∈ par X G u0, s / Wt X G u0 θ / (cs X G u + θ) * f u := by
  unfold ζ
  simp only [add_mul, sum_add_distrib]
  rw [sum_mul_ite_mem X _ cls_sub (fun _ => 1 / cs X G u0),
    sum_mul_ite_mem X _ par_sub (fun u => s / Wt X G u0 θ / (cs X G u + θ)), ← mul_sum,
    one_div_mul_eq_div]

lemma Wt_pos {u0 : ι} {θ : ℝ} (hθ : 0 < θ) (hN : (par X G u0).Nonempty) : 0 < Wt X G u0 θ := by
  unfold Wt
  refine sum_pos (fun w _ => ?_) hN
  have : (0 : ℝ) ≤ cs X G w := by unfold cs; positivity
  positivity

lemma sum_par_W {u0 : ι} {θ s : ℝ} (hθ : 0 < θ) (hN : (par X G u0).Nonempty) :
    ∑ u ∈ par X G u0, s / Wt X G u0 θ / (cs X G u + θ) = s := by
  have hW := Wt_pos hθ hN
  have : ∑ u ∈ par X G u0, s / Wt X G u0 θ / (cs X G u + θ) =
      s / Wt X G u0 θ * Wt X G u0 θ := by
    unfold Wt
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [div_eq_mul_one_div _ (cs X G u + θ)]
  rw [this, div_mul_cancel₀ _ hW.ne']

lemma sum_ζ_one {u0 : ι} {θ s : ℝ} (hu0 : u0 ∈ X) (hθ : 0 < θ) (hN : (par X G u0).Nonempty) :
    ∑ u ∈ X, ζ X G u0 θ s u = 1 + s := by
  have := sum_ζ (X := X) (G := G) u0 θ s (fun _ => 1)
  simp only [mul_one] at this
  rw [this, sum_par_W hθ hN, sum_const, nsmul_eq_mul, mul_one]
  have : (#(cls X G u0) : ℝ) = cs X G u0 := rfl
  rw [this, div_self (by linarith [cs_pos (G := G) hu0])]

/-- `∑ ζ(u) r(u) = ρ1 + ρ2 s` if `r` is `ρ1` on the class of `u0` and `ρ2` on its partners. -/
lemma sum_ζ_const {u0 : ι} {θ s : ℝ} (hu0 : u0 ∈ X) (hθ : 0 < θ) (hN : (par X G u0).Nonempty)
    (f : ι → ℝ) (ρ1 ρ2 : ℝ) (h1 : ∀ u ∈ cls X G u0, f u = ρ1) (h2 : ∀ u ∈ par X G u0, f u = ρ2) :
    ∑ u ∈ X, ζ X G u0 θ s u * f u = ρ1 + ρ2 * s := by
  have e1 : ∑ u ∈ cls X G u0, f u = ∑ u ∈ cls X G u0, ρ1 := sum_congr rfl h1
  have e2 : ∑ u ∈ par X G u0, s / Wt X G u0 θ / (cs X G u + θ) * f u =
      ∑ u ∈ par X G u0, s / Wt X G u0 θ / (cs X G u + θ) * ρ2 :=
    sum_congr rfl fun u hu => by rw [h2 u hu]
  rw [sum_ζ, e1, e2, ← sum_mul, sum_par_W hθ hN, sum_const, nsmul_eq_mul]
  have : (#(cls X G u0) : ℝ) = cs X G u0 := rfl
  rw [this, mul_div_cancel_left₀ _ (by linarith [cs_pos (G := G) hu0] : cs X G u0 ≠ 0)]
  ring

lemma frac_mono {a b θ : ℝ} (hθ : 0 < θ) (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (a + θ) ≤ b / (b + θ) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

namespace Hyp

variable (H : Hyp X G)
include H

/-- `(Φ ζ)(u) = 1 - s` on the class of `u0`. -/
lemma Φζ_cls {u0 u : ι} {θ s : ℝ} (hu0 : u0 ∈ X) (hθ : 0 < θ) (hN : (par X G u0).Nonempty)
    (hu : u ∈ cls X G u0) : ∑ w ∈ X, ζ X G u0 θ s w * Φ G u w = 1 - s := by
  rw [sum_ζ]
  have huX := (mem_cls.mp hu).1
  have e1 : ∀ w ∈ cls X G u0, Φ G u w = 1 := by
    intro w hw
    have : w ∈ cls X G u := by rw [H.cls_eq hu0 hu]; exact hw
    simp [Φ, (mem_cls.mp this).2]
  have e2 : ∀ w ∈ par X G u0, s / Wt X G u0 θ / (cs X G w + θ) * Φ G u w =
      -(s / Wt X G u0 θ / (cs X G w + θ)) := by
    intro w hw
    obtain ⟨hwX, hwu, hG⟩ := mem_par.mp hw
    have hn0 : ¬ Tw G u0 w := by
      rintro (h | h)
      · exact hwu h
      · omega
    have hG' : G u w = 2 := by rw [H.G_const hu0 hu hwX hn0, hG]
    have hn : ¬ Tw G u w := by
      rintro (h | h)
      · subst h
        exact hn0 (mem_cls.mp hu).2
      · omega
    simp [Φ, hn, hG']
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_neg_distrib, sum_par_W hθ hN, sum_const,
    nsmul_eq_mul, mul_one]
  have : (#(cls X G u0) : ℝ) = cs X G u0 := rfl
  rw [this, div_self (by linarith [cs_pos (G := G) hu0])]
  ring

/-- `(Φ ζ)(u) = -1 + c(u) (s/W)/(c(u) + θ)` on the partners of `u0`. -/
lemma Φζ_par {u0 u : ι} {θ s : ℝ} (hu0 : u0 ∈ X) (hθ : 0 < θ) (hN : (par X G u0).Nonempty)
    (hu : u ∈ par X G u0) : ∑ w ∈ X, ζ X G u0 θ s w * Φ G u w =
      -1 + cs X G u * (s / Wt X G u0 θ / (cs X G u + θ)) := by
  rw [sum_ζ]
  obtain ⟨huX, huu, hG⟩ := mem_par.mp hu
  have hn0 : ¬ Tw G u0 u := by
    rintro (h | h)
    · exact huu h
    · omega
  have e1 : ∀ w ∈ cls X G u0, Φ G u w = -1 := by
    intro w hw
    have hwX := (mem_cls.mp hw).1
    have hG' : G u w = 2 := by rw [H.symm, H.G_const hu0 hw huX hn0, hG]
    have hn : ¬ Tw G u w := by
      intro h
      have : u ∈ cls X G u0 := by
        rw [← H.cls_eq hu0 hw]; exact mem_cls.mpr ⟨huX, H.tw_symm h⟩
      exact hn0 (mem_cls.mp this).2
    simp [Φ, hn, hG']
  have e2 : ∀ w ∈ par X G u0, s / Wt X G u0 θ / (cs X G w + θ) * Φ G u w =
      if w ∈ cls X G u then s / Wt X G u0 θ / (cs X G u + θ) else 0 := by
    intro w hw
    obtain ⟨hwX, hwu, hGw⟩ := mem_par.mp hw
    by_cases hT : Tw G u w
    · have hwc : w ∈ cls X G u := mem_cls.mpr ⟨hwX, hT⟩
      rw [if_pos hwc, H.cs_eq huX hwc]
      simp [Φ, hT]
    · have hwc : w ∉ cls X G u := fun h => hT (mem_cls.mp h).2
      have hne : u ≠ w := fun e => hT (Or.inl e.symm)
      have h2 : G u w ≠ 2 := H.tri u0 hu0 u huX w hwX (Ne.symm huu) (Ne.symm hwu) hne hG hGw
      simp [Φ, hT, h2, hwc]
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_ite_mem, inter_eq_right.mpr (H.cls_sub_par hu0 hu),
    sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, mul_neg, mul_one]
  have : (#(cls X G u0) : ℝ) = cs X G u0 := rfl
  rw [this, neg_div, div_self (by linarith [cs_pos (G := G) hu0])]
  rfl

/-- **The value of the test vector.** -/
theorem quad_zeta {u0 : ι} {θ s : ℝ} (hu0 : u0 ∈ X) (hθ : 0 < θ) (hN : (par X G u0).Nonempty) :
    θ * ∑ u ∈ X, ζ X G u0 θ s u ^ 2 +
      ∑ u ∈ X, ζ X G u0 θ s u * ∑ w ∈ X, ζ X G u0 θ s w * Φ G u w =
      1 + θ / cs X G u0 - 2 * s + s ^ 2 / Wt X G u0 θ := by
  have hW := Wt_pos hθ hN
  have hc0 := cs_pos (G := G) hu0
  -- `ζ` on the two parts
  have z1 : ∀ u ∈ cls X G u0, ζ X G u0 θ s u = 1 / cs X G u0 := by
    intro u hu
    have : u ∉ par X G u0 := disjoint_left.mp cls_par_disj hu
    simp [ζ, hu, this]
  have z2 : ∀ u ∈ par X G u0, ζ X G u0 θ s u = s / Wt X G u0 θ / (cs X G u + θ) := by
    intro u hu
    have : u ∉ cls X G u0 := disjoint_right.mp cls_par_disj hu
    simp [ζ, hu, this]
  have hsq : ∑ u ∈ X, ζ X G u0 θ s u ^ 2 = 1 / cs X G u0 +
      ∑ u ∈ par X G u0, (s / Wt X G u0 θ / (cs X G u + θ)) ^ 2 := by
    simp only [sq]
    have e1 : ∑ u ∈ cls X G u0, ζ X G u0 θ s u = ∑ u ∈ cls X G u0, 1 / cs X G u0 :=
      sum_congr rfl z1
    have e2 : ∑ u ∈ par X G u0, s / Wt X G u0 θ / (cs X G u + θ) * ζ X G u0 θ s u =
        ∑ u ∈ par X G u0, s / Wt X G u0 θ / (cs X G u + θ) * (s / Wt X G u0 θ / (cs X G u + θ)) :=
      sum_congr rfl fun u hu => by rw [z2 u hu]
    rw [sum_ζ, e1, e2, sum_const, nsmul_eq_mul]
    have : (#(cls X G u0) : ℝ) = cs X G u0 := rfl
    rw [this]
    field_simp
  have hq : ∑ u ∈ X, ζ X G u0 θ s u * ∑ w ∈ X, ζ X G u0 θ s w * Φ G u w =
      (1 - s) + ∑ u ∈ par X G u0, s / Wt X G u0 θ / (cs X G u + θ) *
        (-1 + cs X G u * (s / Wt X G u0 θ / (cs X G u + θ))) := by
    have e1 : ∑ u ∈ cls X G u0, ∑ w ∈ X, ζ X G u0 θ s w * Φ G u w = ∑ u ∈ cls X G u0, (1 - s) :=
      sum_congr rfl fun u hu => H.Φζ_cls hu0 hθ hN hu
    have e2 : ∑ u ∈ par X G u0, s / Wt X G u0 θ / (cs X G u + θ) *
        ∑ w ∈ X, ζ X G u0 θ s w * Φ G u w =
        ∑ u ∈ par X G u0, s / Wt X G u0 θ / (cs X G u + θ) *
          (-1 + cs X G u * (s / Wt X G u0 θ / (cs X G u + θ))) :=
      sum_congr rfl fun u hu => by rw [H.Φζ_par hu0 hθ hN hu]
    rw [sum_ζ, e1, e2, sum_const, nsmul_eq_mul]
    have : (#(cls X G u0) : ℝ) = cs X G u0 := rfl
    rw [this, mul_div_cancel_left₀ _ (by linarith : cs X G u0 ≠ 0)]
  rw [hsq, hq]
  have hpt : ∀ u ∈ par X G u0, θ * (s / Wt X G u0 θ / (cs X G u + θ)) ^ 2 +
      s / Wt X G u0 θ / (cs X G u + θ) * (-1 + cs X G u * (s / Wt X G u0 θ / (cs X G u + θ))) =
      (s / Wt X G u0 θ) ^ 2 * (1 / (cs X G u + θ)) - s / Wt X G u0 θ * (1 / (cs X G u + θ)) := by
    intro u _
    have : 0 ≤ cs X G u := by unfold cs; positivity
    have : cs X G u + θ ≠ 0 := by linarith
    field_simp
    ring
  have e : θ * (1 / cs X G u0 + ∑ u ∈ par X G u0, (s / Wt X G u0 θ / (cs X G u + θ)) ^ 2) +
      ((1 - s) + ∑ u ∈ par X G u0, s / Wt X G u0 θ / (cs X G u + θ) *
        (-1 + cs X G u * (s / Wt X G u0 θ / (cs X G u + θ)))) =
      θ / cs X G u0 + (1 - s) + ∑ u ∈ par X G u0, (θ * (s / Wt X G u0 θ / (cs X G u + θ)) ^ 2 +
        s / Wt X G u0 θ / (cs X G u + θ) *
        (-1 + cs X G u * (s / Wt X G u0 θ / (cs X G u + θ)))) := by
    rw [sum_add_distrib, mul_add, mul_sum]
    ring
  rw [e, sum_congr rfl hpt, sum_sub_distrib, ← mul_sum, ← mul_sum]
  have hWd : ∑ u ∈ par X G u0, 1 / (cs X G u + θ) = Wt X G u0 θ := rfl
  rw [hWd]
  field_simp
  ring

/-- `W ≥ |N|/(c0 + θ)`. -/
lemma Wt_ge {u0 : ι} {θ : ℝ} (hθ : 0 < θ) (hmax : ∀ w ∈ X, cs X G w ≤ cs X G u0) :
    (#(par X G u0) : ℝ) / (cs X G u0 + θ) ≤ Wt X G u0 θ := by
  unfold Wt
  rw [div_eq_mul_one_div, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun w hw => ?_
  have h0 : 0 ≤ cs X G w := by unfold cs; positivity
  exact one_div_le_one_div_of_le (by linarith) (by linarith [hmax w (mem_par.mp hw).1])

/-- If `k ≤ c0` and `|N| = c0 + k`, then `W ≥ 2k/(k + θ)` (the Karamata step of Lemma `l:famy0`). -/
lemma Wt_two {u0 : ι} {θ k : ℝ} (hu0 : u0 ∈ X) (hθ : 0 < θ) (hk : 0 ≤ k)
    (hmax : ∀ w ∈ X, cs X G w ≤ cs X G u0) (hN : (#(par X G u0) : ℝ) = cs X G u0 + k)
    (hkc : k ≤ cs X G u0) : 2 * k / (k + θ) ≤ Wt X G u0 θ := by
  have hc0 := cs_pos (G := G) hu0
  have hNe : (par X G u0).Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #(par X G u0) := by linarith
    exact_mod_cast this
  obtain ⟨w1, hw1, hmax1⟩ := (par X G u0).exists_max_image (cs X G) hNe
  have hw1X := (mem_par.mp hw1).1
  have hD : cls X G w1 ⊆ par X G u0 := H.cls_sub_par hu0 hw1
  by_cases hd : k ≤ cs X G w1
  · unfold Wt
    rw [← sum_sdiff hD]
    have hDsum : ∑ w ∈ cls X G w1, 1 / (cs X G w + θ) = cs X G w1 / (cs X G w1 + θ) := by
      rw [sum_congr rfl fun w hw => by rw [H.cs_eq hw1X hw], sum_const, nsmul_eq_mul]
      unfold cs
      ring
    have hcard : (#(par X G u0 \ cls X G w1) : ℝ) = cs X G u0 + k - cs X G w1 := by
      have h1 := card_sdiff_add_card_eq_card hD
      have h2 : (#(par X G u0 \ cls X G w1) : ℝ) + #(cls X G w1) = #(par X G u0) := by
        exact_mod_cast h1
      rw [hN] at h2
      unfold cs at h2 ⊢
      linarith
    have hsub : ∀ w ∈ par X G u0 \ cls X G w1, cls X G w ⊆ par X G u0 \ cls X G w1 := by
      intro w hw f hf
      obtain ⟨hwN, hwD⟩ := mem_sdiff.mp hw
      refine mem_sdiff.mpr ⟨H.cls_sub_par hu0 hwN hf, fun hfD => hwD ?_⟩
      have h1 := H.cls_eq hw1X hfD
      have h2 := H.cls_eq (mem_par.mp hwN).1 hf
      rw [← h1, h2]
      exact self_mem_cls (mem_par.mp hwN).1
    set e := cs X G u0 + k - cs X G w1 with he
    have he_k : k ≤ e := by linarith [hmax w1 hw1X]
    have hrest : e / (e + θ) ≤ ∑ w ∈ par X G u0 \ cls X G w1, 1 / (cs X G w + θ) := by
      rw [div_eq_mul_one_div, ← hcard, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun w hw => ?_
      have h0 : 0 ≤ cs X G w := by unfold cs; positivity
      have hle : cs X G w ≤ e := by
        rw [← hcard]
        unfold cs
        exact_mod_cast card_le_card (hsub w hw)
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have m1 := frac_mono hθ hk hd
    have m2 := frac_mono hθ hk he_k
    rw [hDsum]
    have : 2 * k / (k + θ) = k / (k + θ) + k / (k + θ) := by ring
    rw [this]
    linarith
  · push_neg at hd
    have hle : ∀ w ∈ par X G u0, 1 / (k + θ) ≤ 1 / (cs X G w + θ) := by
      intro w hw
      have h0 : 0 ≤ cs X G w := by unfold cs; positivity
      exact one_div_le_one_div_of_le (by linarith) (by linarith [hmax1 w hw])
    have := sum_le_sum hle
    rw [sum_const, nsmul_eq_mul, hN] at this
    unfold Wt
    refine le_trans ?_ this
    rw [div_le_iff₀ (by linarith)]
    field_simp
    nlinarith

end Hyp

/-- **Lemma `l:famtest`**, the reduction to one inequality. -/
lemma famtest_bound {c0 k W s θ : ℝ} (hc : 1 ≤ c0) (hk : 1 ≤ k) (hs : 0 < s) (hθ : 0 < θ)
    (hi : θ * (2 + 2 * k + s ^ 2) ≤ s ^ 2 * k) (hW0 : 0 < W) (hW1 : (c0 + k) / (c0 + θ) ≤ W)
    (hW2 : k ≤ c0 → 2 * k / (k + θ) ≤ W) :
    1 + θ / c0 + s ^ 2 / W ≤ 1 + θ / k + s ^ 2 * (k + θ) / (2 * k) := by
  by_cases hkc : k ≤ c0
  · have h1 : θ / c0 ≤ θ / k := div_le_div_of_nonneg_left hθ.le (by linarith) hkc
    have h2 : s ^ 2 / W ≤ s ^ 2 / (2 * k / (k + θ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (hW2 hkc)
    have e : s ^ 2 / (2 * k / (k + θ)) = s ^ 2 * (k + θ) / (2 * k) := by
      field_simp
    linarith
  · push_neg at hkc
    have h2 : s ^ 2 / W ≤ s ^ 2 / ((c0 + k) / (c0 + θ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hW1
    have e : s ^ 2 / ((c0 + k) / (c0 + θ)) = s ^ 2 * (c0 + θ) / (c0 + k) := by
      field_simp
    have hd : 1 + θ / k + s ^ 2 * (k + θ) / (2 * k) - (1 + θ / c0 + s ^ 2 * (c0 + θ) / (c0 + k)) =
        (k - c0) / k * (s ^ 2 * (k - θ) / (2 * (c0 + k)) - θ / c0) := by
      field_simp
      ring
    have h1 : 2 * θ * (1 + k) ≤ s ^ 2 * (k - θ) := by nlinarith [hi]
    have h2 : c0 * (2 * θ * (1 + k)) ≤ c0 * (s ^ 2 * (k - θ)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : 2 * θ * (c0 + k) ≤ c0 * (2 * θ * (1 + k)) := by
      nlinarith [mul_nonneg (mul_nonneg hθ.le (by linarith : (0 : ℝ) ≤ k))
        (by linarith : (0 : ℝ) ≤ c0 - 1)]
    have hkey : 2 * θ * (c0 + k) ≤ c0 * (s ^ 2 * (k - θ)) := le_trans h3 h2
    have hb : θ / c0 ≤ s ^ 2 * (k - θ) / (2 * (c0 + k)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have : 0 ≤ (k - c0) / k * (s ^ 2 * (k - θ) / (2 * (c0 + k)) - θ / c0) :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
    linarith

/-- The quadratic form in `ζ - τ`, expanded. -/
lemma expand (H : Hyp X G) (f : ι → ℝ) (θ τ : ℝ) :
    θ * ∑ u ∈ X, (f u - τ) ^ 2 + ∑ u ∈ X, (f u - τ) * ∑ w ∈ X, (f w - τ) * Φ G u w =
      (θ * ∑ u ∈ X, f u ^ 2 + ∑ u ∈ X, f u * ∑ w ∈ X, f w * Φ G u w) -
        2 * τ * (θ * ∑ u ∈ X, f u + ∑ u ∈ X, f u * rs X G u) +
        τ ^ 2 * (θ * #X + ∑ u ∈ X, rs X G u) := by
  have hsw : ∑ u ∈ X, ∑ w ∈ X, f w * Φ G u w = ∑ u ∈ X, f u * rs X G u := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [rs, mul_sum]
    exact sum_congr rfl fun w _ => by rw [H.Φ_symm]
  have e1 : ∀ u ∈ X, (f u - τ) * ∑ w ∈ X, (f w - τ) * Φ G u w =
      f u * ∑ w ∈ X, f w * Φ G u w - τ * f u * rs X G u - τ * ∑ w ∈ X, f w * Φ G u w +
        τ ^ 2 * rs X G u := by
    intro u _
    have : ∑ w ∈ X, (f w - τ) * Φ G u w = ∑ w ∈ X, f w * Φ G u w - τ * rs X G u := by
      rw [rs, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun w _ => by ring
    rw [this]
    ring
  rw [sum_congr rfl e1]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hsw]
  have e2 : ∑ u ∈ X, (f u - τ) ^ 2 = ∑ u ∈ X, f u ^ 2 - 2 * τ * ∑ u ∈ X, f u + τ ^ 2 * #X := by
    have : ∀ u ∈ X, (f u - τ) ^ 2 = f u ^ 2 - 2 * τ * f u + τ ^ 2 := fun u _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  rw [e2]
  have e3 : ∑ u ∈ X, τ * f u * rs X G u = τ * ∑ u ∈ X, f u * rs X G u := by
    rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
  rw [e3]
  ring


namespace Hyp

variable (H : Hyp X G)
include H

lemma par_sub_of_cls {u a : ι} (hu : u ∈ X) (ha : a ∈ cls X G u) : par X G u ⊆ par X G a := by
  intro b hb
  obtain ⟨hbX, hbu, hG⟩ := mem_par.mp hb
  have hnb : ¬ Tw G u b := by
    rintro (h | h)
    · exact hbu h
    · omega
  refine mem_par.mpr ⟨hbX, ?_, by rw [H.G_const hu ha hbX hnb, hG]⟩
  rintro rfl
  exact hnb (mem_cls.mp ha).2

lemma par_eq_of_cls {u a : ι} (hu : u ∈ X) (ha : a ∈ cls X G u) : par X G a = par X G u := by
  have haX := (mem_cls.mp ha).1
  have hu' : u ∈ cls X G a := by rw [H.cls_eq hu ha]; exact self_mem_cls hu
  exact Subset.antisymm (H.par_sub_of_cls haX hu') (H.par_sub_of_cls hu ha)

/-- `r` is constant on classes. -/
lemma rs_cls {u a : ι} (hu : u ∈ X) (ha : a ∈ cls X G u) : rs X G a = rs X G u := by
  rw [H.rs_eq, H.rs_eq, H.cs_eq hu ha, H.par_eq_of_cls hu ha]

/-- **The test** (Lemmas `l:famy0`, `l:famy1`, `l:famtest`): for an index `u0` of largest class,
with `|N| = c0 + k`, and `r` equal to `ρ1` on the class of `u0` and to `ρ2` on its partners, the
quadratic form at `ζ - τ` is at most `V`. -/
theorem test_le {u0 : ι} (hu0 : u0 ∈ X) (hmax : ∀ w ∈ X, cs X G w ≤ cs X G u0) {k s θ : ℝ}
    (hk : 1 ≤ k) (hs : 0 < s) (hθ : 0 < θ) (hi : θ * (2 + 2 * k + s ^ 2) ≤ s ^ 2 * k)
    (hN : (#(par X G u0) : ℝ) = cs X G u0 + k) {ρ1 ρ2 : ℝ}
    (h1 : ∀ u ∈ cls X G u0, rs X G u = ρ1) (h2 : ∀ u ∈ par X G u0, rs X G u = ρ2) (τ : ℝ) :
    θ * ∑ u ∈ X, (ζ X G u0 θ s u - τ) ^ 2 +
      ∑ u ∈ X, (ζ X G u0 θ s u - τ) * ∑ w ∈ X, (ζ X G u0 θ s w - τ) * Φ G u w ≤
      1 + θ / k + s ^ 2 * (k + θ) / (2 * k) - 2 * s - 2 * τ * (θ * (1 + s) + ρ1 + ρ2 * s) +
        τ ^ 2 * (θ * #X + ∑ u ∈ X, rs X G u) := by
  have hc0 := cs_pos (G := G) hu0
  have hNe : (par X G u0).Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #(par X G u0) := by linarith
    exact_mod_cast this
  rw [expand H, H.quad_zeta hu0 hθ hNe, sum_ζ_one hu0 hθ hNe,
    sum_ζ_const hu0 hθ hNe _ ρ1 ρ2 h1 h2]
  have hW := Wt_pos (X := X) (G := G) (u0 := u0) hθ hNe
  have hb := famtest_bound hc0 hk hs hθ hi hW (by rw [← hN]; exact H.Wt_ge hθ hmax)
    (fun hkc => H.Wt_two hu0 hθ (by linarith) hmax hN hkc)
  linarith

end Hyp

lemma ζ_nonneg {u0 : ι} {θ s : ℝ} (hθ : 0 < θ) (hs : 0 ≤ s) (hN : (par X G u0).Nonempty)
    (w : ι) : 0 ≤ ζ X G u0 θ s w := by
  have hW := Wt_pos (X := X) (G := G) (u0 := u0) hθ hN
  unfold ζ
  have h0 : 0 ≤ cs X G w := by unfold cs; positivity
  have h1 : 0 ≤ cs X G u0 := by unfold cs; positivity
  have : 0 ≤ s / Wt X G u0 θ / (cs X G w + θ) := div_nonneg (div_nonneg hs hW.le) (by linarith)
  split_ifs <;> positivity

/-- `∑_{u ∈ S} ζ(u) = 1` if `S` contains the class of `u0` and no partner of `u0`. -/
lemma sum_ζ_side {u0 : ι} {θ s : ℝ} (hu0 : u0 ∈ X) (S : Finset ι) (hS : S ⊆ X)
    (h1 : cls X G u0 ⊆ S) (h2 : Disjoint S (par X G u0)) : ∑ u ∈ S, ζ X G u0 θ s u = 1 := by
  have e : ∀ u ∈ S, ζ X G u0 θ s u = if u ∈ cls X G u0 then 1 / cs X G u0 else 0 := by
    intro u hu
    have : u ∉ par X G u0 := disjoint_left.mp h2 hu
    simp [ζ, this]
  rw [sum_congr rfl e, sum_ite_mem, inter_eq_right.mpr h1, sum_const, nsmul_eq_mul]
  have : (#(cls X G u0) : ℝ) = cs X G u0 := rfl
  rw [this, mul_one_div, div_self (by linarith [cs_pos (G := G) hu0])]

end test

end ClassTest
end Plane26
