import Mathlib

/-!
# Basic definitions (copied from `plane18-lean`)

Finite projective planes, collineations, powers `zact g k = g ^ k.val` indexed by `ZMod p`, and orbit
representatives. These are copied verbatim (namespace renamed) from the repository
`projective-plane-order-18-lean` (files `Plane.lean`, `Collineation.lean`, parts of
`OrbitMatrix.lean`, `Reps.lean`, `OrbitStructure.lean`, `FixedStructure.lean`).
-/

open Finset Matrix Equiv
open scoped Classical

namespace Plane26

structure ProjectivePlane (P L : Type*) [Fintype P] [Fintype L] (n : ℕ) where
  inc : P → L → Prop
  line_through : ∀ x y : P, x ≠ y → ∃! ℓ : L, inc x ℓ ∧ inc y ℓ
  point_on : ∀ ℓ m : L, ℓ ≠ m → ∃! x : P, inc x ℓ ∧ inc x m
  card_on_line : ∀ ℓ : L, (univ.filter fun x => inc x ℓ).card = n + 1
  card_through : ∀ x : P, (univ.filter fun ℓ => inc x ℓ).card = n + 1
  card_points : Fintype.card P = n ^ 2 + n + 1
  card_lines : Fintype.card L = n ^ 2 + n + 1

namespace ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} (pl : ProjectivePlane P L n)

/-- The incidence matrix. -/
noncomputable def N : Matrix P L ℤ := fun x ℓ => if pl.inc x ℓ then 1 else 0

/-- The number of lines through two points. -/
lemma card_lines_through (x y : P) :
    (univ.filter fun ℓ => pl.inc x ℓ ∧ pl.inc y ℓ).card = if x = y then n + 1 else 1 := by
  by_cases h : x = y
  · subst h; simpa using pl.card_through x
  · rw [ite_cond_eq_false _ _ (eq_false h), Finset.card_eq_one]
    obtain ⟨ℓ, hℓ, huniq⟩ := pl.line_through x y h
    exact ⟨ℓ, by ext m; simp only [mem_filter, mem_univ, true_and, mem_singleton]; exact
      ⟨fun hm => huniq m hm, fun hm => hm ▸ hℓ⟩⟩

/-- The number of points on two lines. -/
lemma card_points_on (ℓ m : L) :
    (univ.filter fun x => pl.inc x ℓ ∧ pl.inc x m).card = if ℓ = m then n + 1 else 1 := by
  by_cases h : ℓ = m
  · subst h; simpa using pl.card_on_line ℓ
  · rw [ite_cond_eq_false _ _ (eq_false h), Finset.card_eq_one]
    obtain ⟨x, hx, huniq⟩ := pl.point_on ℓ m h
    exact ⟨x, by ext y; simp only [mem_filter, mem_univ, true_and, mem_singleton]; exact
      ⟨fun hy => huniq y hy, fun hy => hy ▸ hx⟩⟩

/-- `N Nᵀ = n I + J`. -/
theorem N_mul_transpose : pl.N * pl.Nᵀ = (n : ℤ) • (1 : Matrix P P ℤ) + Matrix.of fun _ _ => 1 := by
  ext x y
  have h := pl.card_lines_through x y
  simp only [Matrix.mul_apply, N, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply]
  have : ∑ ℓ : L, (if pl.inc x ℓ then (1 : ℤ) else 0) * (if pl.inc y ℓ then 1 else 0)
      = ((univ.filter fun ℓ => pl.inc x ℓ ∧ pl.inc y ℓ).card : ℤ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases a : pl.inc x ℓ <;> by_cases b : pl.inc y ℓ <;> simp [a, b]
  rw [this, h]
  by_cases hxy : x = y <;> simp [hxy]

end ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

structure Collineation (pl : ProjectivePlane P L n) where
  toP : Equiv.Perm P
  toL : Equiv.Perm L
  inc_iff : ∀ (x : P) (ℓ : L), pl.inc (toP x) (toL ℓ) ↔ pl.inc x ℓ

namespace Collineation

variable {pl : ProjectivePlane P L n} (σ : Collineation pl)

/-- The set of fixed points. -/
noncomputable def fixedPts : Finset P := univ.filter fun x => σ.toP x = x

/-- The set of fixed lines. -/
noncomputable def fixedLines : Finset L := univ.filter fun ℓ => σ.toL ℓ = ℓ

/-- The number of fixed points is `≡ |P| (mod p)`. -/
theorem card_fixedPts_modEq (p : ℕ) [Fact p.Prime] (hσ : σ.toP ^ p = 1) :
    Fintype.card P ≡ σ.fixedPts.card [MOD p] := by
  have h := Equiv.Perm.card_fixedPoints_modEq (f := σ.toP) (p := p) (n := 1) (by
    have : (σ.toP : P → P)^[p] = id := by
      have := congrArg (fun g : Equiv.Perm P => (g : P → P)) hσ
      simpa [Equiv.Perm.coe_pow] using this
    simpa using this)
  have e : Fintype.card (Function.fixedPoints σ.toP) = σ.fixedPts.card := by
    rw [fixedPts, ← Fintype.card_coe]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (by intro x; simp [Function.IsFixedPt])
  rwa [e] at h

/-- Fixed points on a fixed line: their number is `≡ n + 1 (mod p)`. -/
theorem card_fixed_on_line_modEq (p : ℕ) [Fact p.Prime] (hσ : σ.toP ^ p = 1)
    (ℓ : L) (hℓ : σ.toL ℓ = ℓ) :
    n + 1 ≡ (σ.fixedPts.filter fun x => pl.inc x ℓ).card [MOD p] := by
  -- the permutation of the points of `ℓ`
  let S : Finset P := univ.filter fun x => pl.inc x ℓ
  have hS : ∀ x, x ∈ S ↔ pl.inc x ℓ := by intro x; simp [S]
  have hmap : ∀ x, pl.inc x ℓ → pl.inc (σ.toP x) ℓ := by
    intro x hx
    have := (σ.inc_iff x ℓ).mpr hx
    rwa [hℓ] at this
  let τ : Equiv.Perm {x // x ∈ S} :=
    (σ.toP).subtypePerm (by
      intro x
      rw [hS, hS]
      have := σ.inc_iff x ℓ
      rw [hℓ] at this
      exact this)
  have hτ : τ ^ p = 1 := by
    ext ⟨x, hx⟩
    have := congrArg (fun g : Equiv.Perm P => g x) hσ
    simpa [τ, Equiv.Perm.subtypePerm_pow] using this
  have h := Equiv.Perm.card_fixedPoints_modEq (f := τ) (p := p) (n := 1) (by
    have : (τ : {x // x ∈ S} → {x // x ∈ S})^[p] = id := by
      have := congrArg (fun g : Equiv.Perm {x // x ∈ S} => (g : _ → _)) hτ
      simpa [Equiv.Perm.coe_pow] using this
    simpa using this)
  have hc : Fintype.card {x // x ∈ S} = n + 1 := by
    simpa using pl.card_on_line ℓ
  have e : Fintype.card (Function.fixedPoints τ)
      = (σ.fixedPts.filter fun x => pl.inc x ℓ).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.ofBijective (fun y => ⟨y.1.1, ?_⟩) ⟨?_, ?_⟩)
    · have hy := y.2
      simp only [Function.IsFixedPt, τ, Equiv.Perm.subtypePerm_apply] at hy
      simp only [Finset.mem_filter, fixedPts, mem_univ, true_and]
      exact ⟨congrArg Subtype.val hy, (hS _).mp y.1.2⟩
    · intro a b hab
      have h1 := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext h1)
    · rintro ⟨x, hx⟩
      simp only [Finset.mem_filter, fixedPts, mem_univ, true_and] at hx
      refine ⟨⟨⟨x, (hS x).mpr hx.2⟩, ?_⟩, rfl⟩
      simp only [Function.IsFixedPt, τ, Equiv.Perm.subtypePerm_apply]
      exact Subtype.ext hx.1
  rw [hc, e] at h
  exact h

/-- Double counting `T = #{(x, ℓ) : x, σx ∈ ℓ}`: `T = n f + v = n f_L + w`. -/
theorem card_fixedPts_eq_card_fixedLines (hn : 0 < n) :
    σ.fixedPts.card = σ.fixedLines.card := by
  let T : ℕ := ∑ x : P, (univ.filter fun ℓ => pl.inc x ℓ ∧ pl.inc (σ.toP x) ℓ).card
  have h1 : T = σ.fixedPts.card * (n + 1) + (Fintype.card P - σ.fixedPts.card) := by
    have : ∀ x : P, (univ.filter fun ℓ => pl.inc x ℓ ∧ pl.inc (σ.toP x) ℓ).card
        = if σ.toP x = x then n + 1 else 1 := by
      intro x
      rw [pl.card_lines_through x (σ.toP x)]
      by_cases h : σ.toP x = x
      · simp [h]
      · have : x ≠ σ.toP x := fun h' => h h'.symm
        simp [h, this]
    simp only [T, this]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    simp only [smul_eq_mul, mul_one]
    have hf : (univ.filter fun x => σ.toP x = x).card = σ.fixedPts.card := rfl
    have hg : (univ.filter fun x => ¬ σ.toP x = x).card = Fintype.card P - σ.fixedPts.card := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ]
      rfl
    rw [hf, hg, mul_comm]
  have h2 : T = σ.fixedLines.card * (n + 1) + (Fintype.card L - σ.fixedLines.card) := by
    have hswap : T = ∑ ℓ : L, (univ.filter fun x => pl.inc x ℓ ∧ pl.inc (σ.toP x) ℓ).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (univ : Finset P)) (t := (univ : Finset L))
        (fun x ℓ => pl.inc x ℓ ∧ pl.inc (σ.toP x) ℓ)
    have hper : ∀ ℓ : L, (univ.filter fun x => pl.inc x ℓ ∧ pl.inc (σ.toP x) ℓ).card
        = if σ.toL ℓ = ℓ then n + 1 else 1 := by
      intro ℓ
      have e : (univ.filter fun x => pl.inc x ℓ ∧ pl.inc (σ.toP x) ℓ)
          = univ.filter fun x => pl.inc x ℓ ∧ pl.inc x ((σ.toL).symm ℓ) := by
        apply Finset.filter_congr
        intro x _
        have := σ.inc_iff x ((σ.toL).symm ℓ)
        simp only [Equiv.apply_symm_apply] at this
        rw [this]
      rw [e, pl.card_points_on ℓ ((σ.toL).symm ℓ)]
      have hiff : ℓ = (σ.toL).symm ℓ ↔ σ.toL ℓ = ℓ := by
        constructor
        · intro h
          have := congrArg σ.toL h
          rw [Equiv.apply_symm_apply] at this
          exact this
        · intro h
          exact (Equiv.eq_symm_apply σ.toL).mpr h
      by_cases h : σ.toL ℓ = ℓ
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]
    rw [hswap]
    simp only [hper]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    simp only [smul_eq_mul, mul_one]
    have hf : (univ.filter fun ℓ => σ.toL ℓ = ℓ).card = σ.fixedLines.card := rfl
    have hg : (univ.filter fun ℓ => ¬ σ.toL ℓ = ℓ).card = Fintype.card L - σ.fixedLines.card := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ]
      rfl
    rw [hf, hg, mul_comm]
  have hv := pl.card_points
  have hw := pl.card_lines
  have hfle : σ.fixedPts.card ≤ Fintype.card P := Finset.card_le_univ _
  have hlle : σ.fixedLines.card ≤ Fintype.card L := Finset.card_le_univ _
  have hmul : σ.fixedPts.card * n = σ.fixedLines.card * n := by
    have e := h1.symm.trans h2
    rw [hv] at e hfle
    rw [hw] at e hlle
    zify [hfle, hlle] at e ⊢
    nlinarith [e]
  exact Nat.eq_of_mul_eq_mul_right hn hmul

end Collineation

lemma pow_mod_eq_of_pow_eq_one {M : Type*} [Monoid M] {g : M} {p : ℕ} (hg : g ^ p = 1) (m : ℕ) :
    g ^ (m % p) = g ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m p, pow_add, pow_mul, hg, one_pow, mul_one]

section zact

variable {α : Type*} (g : Equiv.Perm α) {p : ℕ} [NeZero p]

/-- `g ^ k` for `k : ZMod p`, when `g ^ p = 1`. -/
def zact (g : Equiv.Perm α) (k : ZMod p) : Equiv.Perm α := g ^ k.val

lemma zact_add (hg : g ^ p = 1) (j k : ZMod p) :
    zact g (j + k) = zact g j * zact g k := by
  simp only [zact, ZMod.val_add, ← pow_add]
  exact pow_mod_eq_of_pow_eq_one hg _

lemma zact_zero : zact g (0 : ZMod p) = 1 := by simp [zact]

end zact

section incidence

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}
  (σ : Collineation pl)

/-- Powers of a collineation preserve incidence. -/
lemma inc_pow (m : ℕ) (z : P) (ℓ : L) :
    pl.inc ((σ.toP ^ m) z) ((σ.toL ^ m) ℓ) ↔ pl.inc z ℓ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rw [σ.inc_iff, ih]

lemma inc_zact {p : ℕ} [NeZero p] (k : ZMod p) (z : P) (ℓ : L) :
    pl.inc (zact σ.toP k z) (zact σ.toL k ℓ) ↔ pl.inc z ℓ :=
  inc_pow σ k.val z ℓ

end incidence

section reps

variable {α : Type*} [Fintype α] (g : Equiv.Perm α) (p : ℕ) [NeZero p] (r : ℕ)

/-- Representatives `x_a` (`a < r`) of the non-fixed orbits of `g` (with `g ^ p = 1`): every
non-fixed point is uniquely `g^k x_a`. -/
structure Reps where
  x : Fin r → α
  moved : ∀ a, g (x a) ≠ x a
  cover : ∀ z : α, g z ≠ z → ∃! ak : Fin r × ZMod p, z = zact g ak.2 (x ak.1)

variable {g p r} (R : Reps g p r) {K : Type*} [Field K]

variable (hg : g ^ p = 1)
include hg

lemma zact_fixed {z : α} (hz : g z = z) (k : ZMod p) : zact g k z = z := by
  simp only [zact]
  exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hz _

lemma zact_moved {x : α} (hx : g x ≠ x) (m : ZMod p) : g (zact g m x) ≠ zact g m x := by
  intro h
  apply hx
  have h2 : g (zact g m x) = zact g m (g x) := by
    simp only [zact]
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
  rw [h2] at h
  exact (zact g m).injective h

lemma cover_eq {a a' : Fin r} {m k : ZMod p}
    (h : zact g m (R.x a') = zact g k (R.x a)) : a' = a ∧ m = k := by
  have hmoved := zact_moved hg (R.moved a') m
  obtain ⟨⟨c, j⟩, hc, huniq⟩ := R.cover _ hmoved
  have h1 := huniq (a', m) rfl
  have h2 := huniq (a, k) h
  have := h1.trans h2.symm
  simpa [Prod.ext_iff] using this

/-- Summing a function vanishing on fixed points over the orbits. -/
lemma sum_orbits (F : α → K) (hF : ∀ z, g z = z → F z = 0) :
    ∑ z : α, F z = ∑ c : Fin r, ∑ m : ZMod p, F (zact g m (R.x c)) := by
  classical
  have hinj : Set.InjOn (fun cm : Fin r × ZMod p => zact g cm.2 (R.x cm.1)) (Finset.univ : Finset (Fin r × ZMod p)) := by
    intro cm _ cm' _ h
    have := cover_eq R hg (a := cm'.1) (a' := cm.1) (m := cm.2) (k := cm'.2) h
    exact Prod.ext this.1 this.2
  have himg : (Finset.univ : Finset (Fin r × ZMod p)).image
      (fun cm => zact g cm.2 (R.x cm.1)) = Finset.univ.filter fun z => g z ≠ z := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨⟨c, m⟩, rfl⟩
      exact zact_moved hg (R.moved c) m
    · intro hz
      obtain ⟨⟨c, m⟩, hc, _⟩ := R.cover z hz
      exact ⟨(c, m), hc.symm⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun z => g z ≠ z))]
  · rw [← himg, Finset.sum_image hinj, Fintype.sum_prod_type]
  · intro z _ hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hz
    exact hF z hz

end reps

section repsExist

variable {α : Type*} [Fintype α] (g : Equiv.Perm α) (p : ℕ) [hp : Fact p.Prime]

/-- A non-fixed point is not fixed by any nonzero power `zact g m`. -/
lemma zact_free (hg : g ^ p = 1) {z : α} (hz : g z ≠ z) {m : ZMod p} (hm : zact g m z = z) :
    m = 0 := by
  by_contra hm0
  have hu : ∃ u : ZMod p, u * m = 1 := ⟨m⁻¹, inv_mul_cancel₀ hm0⟩
  obtain ⟨u, hu⟩ := hu
  have h : ((u.val * m.val : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast; simp [hu]
  have hdiv := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
  have hone : 1 % p = 1 := Nat.one_mod_eq_one.mpr hp.out.ne_one
  have h1 : g ^ (u.val * m.val) = g := by
    rw [← pow_mod_eq_of_pow_eq_one hg (u.val * m.val), hdiv, hone, pow_one]
  have h2 : (g ^ m.val) z = z := hm
  have h3 : (g ^ (m.val * u.val)) z = z := by
    rw [pow_mul]
    exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h2 u.val
  rw [mul_comm, h1] at h3
  exact hz h3

/-- The orbit relation on the non-fixed points. -/
def orbSetoid (hg : g ^ p = 1) : Setoid {z : α // g z ≠ z} where
  r z w := ∃ k : ZMod p, w.1 = zact g k z.1
  iseqv := by
    refine ⟨fun z => ⟨0, by simp [zact_zero]⟩, ?_, ?_⟩
    · rintro z w ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      rw [hk, ← Equiv.Perm.mul_apply, ← zact_add g hg, neg_add_cancel, zact_zero]; rfl
    · rintro z w v ⟨k, hk⟩ ⟨l, hl⟩
      refine ⟨l + k, ?_⟩
      rw [hl, hk, zact_add g hg, Equiv.Perm.mul_apply]

/-- Orbit representatives exist. -/
theorem exists_reps (hg : g ^ p = 1) : ∃ r : ℕ, Nonempty (Reps g p r) := by
  letI := orbSetoid g p hg
  let Q := Quotient (orbSetoid g p hg)
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  refine ⟨Fintype.card Q, ⟨⟨fun a => (Quotient.out (e.symm a)).1,
    fun a => (Quotient.out (e.symm a)).2, ?_⟩⟩⟩
  intro z hz
  have hq := Quotient.exact (Quotient.out_eq (⟦(⟨z, hz⟩ : {z : α // g z ≠ z})⟧ : Q))
  obtain ⟨k, hk⟩ := hq
  refine ⟨(e ⟦⟨z, hz⟩⟧, k), ?_, ?_⟩
  · simpa using hk
  · rintro ⟨b, l⟩ hbl
    have hbl' : z = zact g l (Quotient.out (e.symm b)).1 := hbl
    have hQ : (⟦Quotient.out (e.symm b)⟧ : Q) = ⟦⟨z, hz⟩⟧ := Quotient.sound ⟨l, hbl'⟩
    rw [Quotient.out_eq] at hQ
    have hb : b = e ⟦⟨z, hz⟩⟧ := by
      rw [← hQ]; simp
    subst hb
    have hk' : z = zact g k (Quotient.out (e.symm (e ⟦⟨z, hz⟩⟧))).1 := by simpa using hk
    have hl' := hbl'
    set w := (Quotient.out (e.symm (e ⟦⟨z, hz⟩⟧))).1 with hw
    have hwm : g w ≠ w := (Quotient.out (e.symm (e ⟦⟨z, hz⟩⟧))).2
    have hfix : zact g (-k + l) w = w := by
      rw [zact_add g hg, Equiv.Perm.mul_apply, ← hl', hk', ← Equiv.Perm.mul_apply,
        ← zact_add g hg, neg_add_cancel, zact_zero]
      rfl
    have := zact_free g p hg hwm hfix
    have hlk : l = k := by
      have : l = k := by
        have h0 : -k + l = 0 := this
        linear_combination h0
      exact this
    simp [hlk]

/-- The numbers of orbits, orbit points and fixed points add up. -/
theorem reps_card (hg : g ^ p = 1) {r : ℕ} (R : Reps g p r) :
    r * p + (univ.filter fun z => g z = z).card = Fintype.card α := by
  have h := sum_orbits R hg (K := ℚ) (fun z => if g z = z then (0 : ℚ) else 1) (by
    intro z hz; simp [hz])
  have hmov : ∀ (c : Fin r) (m : ZMod p), (if g (zact g m (R.x c)) = zact g m (R.x c) then (0 : ℚ) else 1) = 1 := by
    intro c m
    rw [if_neg (zact_moved hg (R.moved c) m)]
  simp only [hmov] at h
  have hsum : ∑ z : α, (if g z = z then (0 : ℚ) else 1)
      = ((univ.filter fun z => ¬ g z = z).card : ℚ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : g z = z <;> simp [hz]
  rw [hsum] at h
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  have h2 : (univ.filter fun z => ¬ g z = z).card = r * p := by exact_mod_cast h
  rw [← h2, add_comm, ← Finset.card_univ]
  exact Finset.card_filter_add_card_filter_not _


end repsExist

section generic

variable {α : Type*} [Fintype α] (g : Equiv.Perm α) (p : ℕ) [hp : Fact p.Prime]

lemma zact_mem {S : Finset α} (hS : ∀ z ∈ S, g z ∈ S) {z : α} (hz : z ∈ S) (k : ZMod p) :
    zact g k z ∈ S := by
  unfold zact
  have : ∀ m : ℕ, (g ^ m) z ∈ S := by
    intro m
    induction m with
    | zero => simpa using hz
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hS _ ih
  exact this _

/-- An invariant set of `p` non-fixed points is a single orbit. -/
lemma single_orbit (hg : g ^ p = 1) {S : Finset α} (hS : ∀ z ∈ S, g z ∈ S)
    (hmoved : ∀ z ∈ S, g z ≠ z) (hcard : S.card = p) {s : α} (hs : s ∈ S) :
    ∀ z ∈ S, ∃! m : ZMod p, z = zact g m s := by
  have hinj : Function.Injective (fun m : ZMod p => zact g m s) := by
    intro m m' h
    simp only at h
    have h2 : zact g (-m' + m) s = s := by
      rw [zact_add g hg, Equiv.Perm.mul_apply, h, ← Equiv.Perm.mul_apply, ← zact_add g hg,
        neg_add_cancel, zact_zero]; rfl
    have := zact_free g p hg (hmoved s hs) h2
    linear_combination this
  have himg : (Finset.univ.image fun m : ZMod p => zact g m s) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_image, mem_univ, true_and] at hz
      obtain ⟨m, rfl⟩ := hz
      exact zact_mem g p hS hs m
    · rw [hcard, Finset.card_image_of_injective _ hinj]
      simp
  intro z hz
  rw [← himg] at hz
  simp only [Finset.mem_image, mem_univ, true_and] at hz
  obtain ⟨m, hm⟩ := hz
  exact ⟨m, hm.symm, fun m' hm' => hinj (hm'.symm.trans hm.symm)⟩

end generic

section repsOn

variable {α : Type*} [Fintype α] (g : Equiv.Perm α) (p : ℕ) [hp : Fact p.Prime]

lemma pow_mem_of_inv {S : Finset α} (hS : ∀ z ∈ S, g z ∈ S) {z : α} (hz : z ∈ S) (m : ℕ) :
    (g ^ m) z ∈ S := by
  induction m with
  | zero => simpa using hz
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hS _ ih

/-- Orbit representatives on an invariant set of non-fixed points. -/
theorem exists_reps_on (hg : g ^ p = 1) (S : Finset α) (hS : ∀ z ∈ S, g z ∈ S)
    (hmoved : ∀ z ∈ S, g z ≠ z) :
    ∃ (r : ℕ) (x : Fin r → α), r * p = S.card ∧ (∀ a, x a ∈ S) ∧
      ∀ z ∈ S, ∃! ak : Fin r × ZMod p, z = zact g ak.2 (x ak.1) := by
  classical
  have hiff : ∀ z, z ∈ S ↔ g z ∈ S := by
    intro z
    refine ⟨hS z, fun h => ?_⟩
    have := pow_mem_of_inv g hS h (p - 1)
    have h2 : (g ^ (p - 1)) (g z) = z := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le, hg]; rfl
    rwa [h2] at this
  let g' : Equiv.Perm {z // z ∈ S} := g.subtypePerm (fun z => (hiff z).symm)
  have hg' : g' ^ p = 1 := by
    ext z
    have := congrArg (fun h : Equiv.Perm α => (h z : α)) hg
    simpa [g', Equiv.Perm.subtypePerm_pow] using this
  have hzact : ∀ (k : ZMod p) (y : {z // z ∈ S}), ((zact g' k y : {z // z ∈ S}) : α) = zact g k y := by
    intro k y
    simp [zact, g', Equiv.Perm.subtypePerm_pow]
  obtain ⟨r, ⟨R⟩⟩ := exists_reps g' p hg'
  have hcard := reps_card g' p hg' R
  have h0 : (Finset.univ.filter fun z : {z // z ∈ S} => g' z = z).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ h
    exact hmoved z.1 z.2 (by simpa [g'] using congrArg Subtype.val h)
  have hcard' : r * p = S.card := by
    have h1 : r * p + 0 = Fintype.card {z // z ∈ S} := by
      rw [← h0]
      convert hcard using 2
      congr
    rw [Fintype.card_coe] at h1
    omega
  refine ⟨r, fun a => (R.x a).1, hcard', fun a => (R.x a).2, ?_⟩
  intro z hz
  have hmv : g' ⟨z, hz⟩ ≠ ⟨z, hz⟩ := fun h => hmoved z hz (by simpa [g'] using congrArg Subtype.val h)
  obtain ⟨ak, hak, huniq⟩ := R.cover ⟨z, hz⟩ hmv
  refine ⟨ak, ?_, ?_⟩
  · have := congrArg Subtype.val hak
    rw [hzact] at this
    exact this
  · intro bl hbl
    apply huniq
    apply Subtype.ext
    rw [hzact]
    exact hbl

end repsOn

section fixed

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}
  (σ : Collineation pl)

namespace Collineation

/-- The line through two fixed points is fixed. -/
lemma fixed_line_of_fixed_points {x y : P} (hx : σ.toP x = x) (hy : σ.toP y = y) (hxy : x ≠ y)
    {m : L} (hxm : pl.inc x m) (hym : pl.inc y m) : σ.toL m = m := by
  obtain ⟨ℓ, _, huniq⟩ := pl.line_through x y hxy
  have h1 : pl.inc x (σ.toL m) := by
    have := (σ.inc_iff x m).mpr hxm; rwa [hx] at this
  have h2 : pl.inc y (σ.toL m) := by
    have := (σ.inc_iff y m).mpr hym; rwa [hy] at this
  rw [huniq _ ⟨h1, h2⟩, ← huniq m ⟨hxm, hym⟩]

/-- The intersection point of two fixed lines is fixed. -/
lemma fixed_point_of_fixed_lines {ℓ m : L} (hℓ : σ.toL ℓ = ℓ) (hm : σ.toL m = m) (hlm : ℓ ≠ m)
    {x : P} (hxℓ : pl.inc x ℓ) (hxm : pl.inc x m) : σ.toP x = x := by
  obtain ⟨y, _, huniq⟩ := pl.point_on ℓ m hlm
  have h1 : pl.inc (σ.toP x) ℓ := by
    have := (σ.inc_iff x ℓ).mpr hxℓ; rwa [hℓ] at this
  have h2 : pl.inc (σ.toP x) m := by
    have := (σ.inc_iff x m).mpr hxm; rwa [hm] at this
  rw [huniq _ ⟨h1, h2⟩, ← huniq x ⟨hxℓ, hxm⟩]

end Collineation

end fixed

end Plane26
