import Plane26.Three

/-!
# Theorem 1.6, all rows of type `Y` (Section `s:allY`, Lemmas `l:spec`--`l:components`)

`Three.lean` reduces Theorem 1.6 for odd `m` with all rows of type `Y` to the non-existence of an
oriented graph `T` as in `AllYGraph μ` (`μ = (m + 3) / 2 ≥ 9`). This file proves it
(`Three.allYGraphExcluded`) and so Theorem 1.6 without hypothesis (`Three.no_collineation`).

Write `S = T + Tᵀ`, `G_T` for the graph of `S`, and for a vertex `i` let `R_i` (`Rn T i`) be the
vertices `≠ i` not joined to `i`, `O_i`, `I_i` (`Ov`, `Iv`) its out- and in-neighbours, and `G_i`
the graph `G_T` induced on `R_i` (`adjG T i`).

1. **Spectral input** (Lemma `l:spec`). Only one inequality is used, for all real `z`:
   `zᵀ S z ≤ (∑ z)² + (37/34) ‖z‖²` (`AllYGraph.sform`, from `AllYGraph.quad` and
   `θ ≤ 37/34` for `μ ≥ 9`); interlacing is replaced by explicit test vectors:
   two disjoint paths with three vertices and no edge between them (`noP3_T`), the double star
   `S(3,3)` (`noS33_T`), and the clique lemma `l:clique` (`AllYGraph.clique`) with the vector
   `(-t(α + u), (1 + α)(α + u), -t(1 + α))` on `{r}`, `A`, `B` (`α = 37/34`), for which
   `zᵀ S z - (∑ z)² - α ‖z‖² = t (α + 1)(α + u) χ(-θ)` (`chi_pos`).
2. **Local structure** (Lemma `l:local`): `deg_{G_i} ≤ 2μ` (`deg_le`); odd closed walks in `G_i`
   have length `≥ μ` (`oddlong`, via `±1` vectors on `O_i`); `2 |E(G_i)| = 2c - 8μ`
   (`edge_count`) and inequality (C), which exclude `|E(G_i)| ≥ 2μ(2μ - 8)` (`dense`).
3. **Lemma `l:degone`** in abstract form (`Deg.degone` for any graph satisfying `Deg.Hyp`):
   `G_i` is bipartite (a shortest odd closed walk would contain two paths as in 1), and the case
   analysis of the paper. `AllYGraph.hyp` checks `Deg.Hyp` for every `G_i`.
4. **Lemma `l:components`** (`AllYGraph.components`): the sets `C(i) = {i} ∪ R_i ∪ Z(i)` are
   closed in the complement of `G_T`, have `4μ - 5` or `4μ - 4` elements, and three disjoint ones
   would exceed `8μ - 5` vertices.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-! ## Lemma `l:degone`, abstract form -/

namespace Plane26.Three.Deg

variable {α : Type*} [Fintype α]

/-- A closed walk of length `ℓ`: `w 0, w 1, …, w ℓ = w 0`, consecutive vertices adjacent. -/
def CW (adj : α → α → Prop) (ℓ : ℕ) (w : ℕ → α) : Prop :=
  w ℓ = w 0 ∧ ∀ k < ℓ, adj (w k) (w (k + 1))

/-- The facts about `G_i` (vertex set `R = R_i`, adjacency `adj`) used in Lemma `l:degone`. -/
structure Hyp (μ : ℕ) (R : Finset α) (adj : α → α → Prop) : Prop where
  hμ : 9 ≤ μ
  sub : ∀ a b, adj a b → a ∈ R ∧ b ∈ R
  symm : ∀ a b, adj a b → adj b a
  irrefl : ∀ a, ¬ adj a a
  card : #R + 6 = 4 * μ
  deg_le : ∀ r, #(R.filter (adj r)) ≤ 2 * μ
  clique : ∀ Z ⊆ R, (∀ a ∈ Z, ∀ b ∈ Z, ¬ adj a b) → 11 ≤ #Z → ∀ r ∈ R, r ∉ Z →
    #(Z.filter (adj r)) ≤ 1 ∨ #Z ≤ #(Z.filter (adj r)) + 1
  noP3 : ∀ x1 x2 x3 y1 y2 y3, adj x1 x2 → adj x2 x3 → adj y1 y2 → adj y2 y3 → x1 ≠ x3 →
    y1 ≠ y3 → (∀ x ∈ ({x1, x2, x3} : Finset α), ∀ y ∈ ({y1, y2, y3} : Finset α),
      x ≠ y ∧ ¬ adj x y) → False
  noS33 : ∀ r r' l1 l2 l3 k1 k2 k3, adj r r' → adj r l1 → adj r l2 → adj r l3 → adj r' k1 →
    adj r' k2 → adj r' k3 → l1 ≠ l2 → l1 ≠ l3 → l2 ≠ l3 → k1 ≠ k2 → k1 ≠ k3 → k2 ≠ k3 →
    (∀ x ∈ ({r, l1, l2, l3} : Finset α), ∀ y ∈ ({r', k1, k2, k3} : Finset α),
      x ≠ y ∧ ((x = r ∧ y = r') ∨ ¬ adj x y)) → False
  oddlong : ∀ ℓ w, CW adj ℓ w → Odd ℓ → μ ≤ ℓ
  dense : 4 * μ * (2 * μ - 8) ≤ ∑ r ∈ R, #(R.filter (adj r)) → False

/-! ### Closed walks: no odd closed walk -/

section walks

variable {adj : α → α → Prop}

lemma cw_cut {ℓ : ℕ} {w : ℕ → α} (hw : CW adj ℓ w) {a b : ℕ} (hab : a ≤ b) (hbl : b ≤ ℓ)
    (he : w a = w b) :
    CW adj (b - a) (fun k => w (a + k)) ∧
      CW adj (ℓ - (b - a)) (fun k => if k ≤ a then w k else w (k + (b - a))) := by
  refine ⟨⟨?_, fun k hk => ?_⟩, ⟨?_, fun k hk => ?_⟩⟩
  · simp only [add_zero]
    rw [show a + (b - a) = b by omega, he]
  · have := hw.2 (a + k) (by omega)
    simpa [add_assoc] using this
  · simp only [Nat.zero_le, if_true]
    split_ifs with h1
    · rw [show ℓ - (b - a) = a by omega, he, show b = ℓ by omega, hw.1]
    · rw [show ℓ - (b - a) + (b - a) = ℓ by omega, hw.1]
  · simp only
    split_ifs with h1 h2 h2
    · exact hw.2 k (by omega)
    · rw [show k + 1 + (b - a) = b + 1 by omega, show k = a by omega, he]
      exact hw.2 b (by omega)
    · omega
    · rw [show k + 1 + (b - a) = k + (b - a) + 1 by omega]
      exact hw.2 _ (by omega)

lemma cw_chord (hsymm : ∀ a b, adj a b → adj b a) {ℓ : ℕ} {w : ℕ → α} (hw : CW adj ℓ w)
    {a b : ℕ} (hab : a < b) (hbl : b ≤ ℓ) (hadj : adj (w a) (w b)) :
    CW adj (b - a + 1) (fun k => if k ≤ b - a then w (a + k) else w a) ∧
      CW adj (ℓ - (b - a) + 1) (fun k => if k ≤ a then w k else w (k - 1 + (b - a))) := by
  refine ⟨⟨?_, fun k hk => ?_⟩, ⟨?_, fun k hk => ?_⟩⟩
  · simp
  · simp only
    split_ifs with h1 h2 h2
    · have := hw.2 (a + k) (by omega)
      simpa [add_assoc] using this
    · rw [show a + k = b by omega]
      exact hsymm _ _ hadj
    · omega
    · omega
  · simp only [Nat.zero_le, if_true]
    rw [if_neg (by omega), show ℓ - (b - a) + 1 - 1 + (b - a) = ℓ by omega, hw.1]
  · simp only
    split_ifs with h1 h2 h2
    · exact hw.2 k (by omega)
    · rw [show k + 1 - 1 + (b - a) = b by omega, show k = a by omega]
      exact hadj
    · omega
    · rw [show k + 1 - 1 + (b - a) = k - 1 + (b - a) + 1 by omega]
      exact hw.2 _ (by omega)

end walks

variable {μ : ℕ} {R : Finset α} {adj : α → α → Prop}

/-- Step (b) of Lemma `l:local`: `G_i` has no closed walk of odd length (a shortest one would
contain two independent paths with three vertices). -/
theorem no_odd (h : Hyp μ R adj) : ∀ ℓ w, CW adj ℓ w → ¬ Odd ℓ := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
  intro w hw hodd
  have hl := h.oddlong ℓ w hw hodd
  have h9 := h.hμ
  obtain ⟨m, hm⟩ := hodd
  have hne : ∀ a b, a < b → b ≤ ℓ → b - a < ℓ → w a ≠ w b := by
    intro a b hab hb hba he
    obtain ⟨c1, c2⟩ := cw_cut hw hab.le hb he
    rcases Nat.even_or_odd (b - a) with ⟨j, hj⟩ | ho'
    · exact ih (ℓ - (b - a)) (by omega) _ c2 ⟨m - j, by omega⟩
    · exact ih (b - a) hba _ c1 ho'
  have hna : ∀ a b, a < b → b ≤ ℓ → 2 ≤ b - a → b - a + 1 < ℓ → ¬ adj (w a) (w b) := by
    intro a b hab hb h2 hba he
    obtain ⟨c1, c2⟩ := cw_chord h.symm hw hab hb he
    rcases Nat.even_or_odd (b - a) with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ih (b - a + 1) hba _ c1 ⟨j, by omega⟩
    · exact ih (ℓ - (b - a) + 1) (by omega) _ c2 ⟨m - j, by omega⟩
  have s : ∀ k, k < ℓ → adj (w k) (w (k + 1)) := hw.2
  refine h.noP3 (w 0) (w 1) (w 2) (w 4) (w 5) (w 6) (s 0 (by omega)) (s 1 (by omega))
    (s 4 (by omega)) (s 5 (by omega)) (hne 0 2 (by omega) (by omega) (by omega))
    (hne 4 6 (by omega) (by omega) (by omega)) ?_
  intro x hx y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    exact ⟨hne _ _ (by omega) (by omega) (by omega), hna _ _ (by omega) (by omega) (by omega)
      (by omega)⟩

/-! ### Walks from a vertex, and the two colours -/

/-- A walk of length `k` from `u` to `v`. -/
def Wk (adj : α → α → Prop) (u v : α) (k : ℕ) : Prop :=
  ∃ w : ℕ → α, w 0 = u ∧ w k = v ∧ ∀ j < k, adj (w j) (w (j + 1))

lemma wk_zero (u : α) : Wk adj u u 0 := ⟨fun _ => u, rfl, rfl, fun j hj => absurd hj (by omega)⟩

lemma wk_snoc {u v x : α} {k : ℕ} (hw : Wk adj u v k) (hvx : adj v x) : Wk adj u x (k + 1) := by
  obtain ⟨w, h0, hk, hs⟩ := hw
  refine ⟨fun j => if j ≤ k then w j else x, by simp [h0], by simp, fun j hj => ?_⟩
  by_cases hj' : j + 1 ≤ k
  · simp only [hj', if_true, show j ≤ k by omega]
    exact hs j (by omega)
  · simp only [hj', if_false, show j ≤ k by omega, if_true]
    rw [show j = k by omega, hk]
    exact hvx

lemma wk_close (hsymm : ∀ a b, adj a b → adj b a) {u v x : α} {k1 k2 : ℕ} (h1 : Wk adj u v k1)
    (hvx : adj v x) (h2 : Wk adj u x k2) : ∃ w, CW adj (k1 + 1 + k2) w := by
  obtain ⟨w1, a0, ak, as⟩ := h1
  obtain ⟨w2, b0, bk, bs⟩ := h2
  refine ⟨fun j => if j ≤ k1 then w1 j else w2 (k1 + 1 + k2 - j), ?_, fun j hj => ?_⟩
  · simp only [Nat.zero_le, if_true]
    rw [if_neg (by omega), Nat.sub_self, b0, a0]
  · simp only
    by_cases hj' : j + 1 ≤ k1
    · rw [if_pos (by omega), if_pos hj']
      exact as j (by omega)
    · rw [if_neg hj']
      by_cases hj2 : j ≤ k1
      · rw [if_pos hj2, show j = k1 by omega, ak, show k1 + 1 + k2 - (k1 + 1) = k2 by omega, bk]
        exact hvx
      · rw [if_neg hj2]
        have := bs (k1 + 1 + k2 - (j + 1)) (by omega)
        rw [show k1 + 1 + k2 - (j + 1) + 1 = k1 + 1 + k2 - j by omega] at this
        exact hsymm _ _ this

/-- `v` is reachable from `r0`. -/
def Reach (adj : α → α → Prop) (r0 v : α) : Prop := ∃ k, Wk adj r0 v k

/-- `v` is reachable from `r0` by a walk of even length. -/
def Ev (adj : α → α → Prop) (r0 v : α) : Prop := ∃ k, Even k ∧ Wk adj r0 v k

lemma reach_adj {r0 u v : α} (hu : Reach adj r0 u) (huv : adj u v) : Reach adj r0 v :=
  let ⟨k, hk⟩ := hu; ⟨k + 1, wk_snoc hk huv⟩

lemma col (h : Hyp μ R adj) {r0 u v : α} (hu : Reach adj r0 u) (huv : adj u v) :
    (Ev adj r0 u ↔ ¬ Ev adj r0 v) := by
  constructor
  · rintro ⟨k1, ⟨j1, hj1⟩, hk1⟩ ⟨k2, ⟨j2, hj2⟩, hk2⟩
    obtain ⟨w, hw⟩ := wk_close h.symm hk2 (h.symm _ _ huv) hk1
    exact no_odd h _ w hw ⟨j1 + j2, by omega⟩
  · intro hv
    obtain ⟨k, hk⟩ := hu
    rcases Nat.even_or_odd k with he | ⟨j, hj⟩
    · exact ⟨k, he, hk⟩
    · exact absurd ⟨k + 1, ⟨j + 1, by omega⟩, wk_snoc hk huv⟩ hv

/-! ### Helpers -/

lemma uniq_of_deg (h : Hyp μ R adj) {x y z : α} (hd : #(R.filter (adj x)) ≤ 1) (hy : adj x y)
    (hz : adj x z) : y = z :=
  Finset.card_le_one.mp hd y (mem_filter.mpr ⟨(h.sub _ _ hy).2, hy⟩) z
    (mem_filter.mpr ⟨(h.sub _ _ hz).2, hz⟩)

/-- If all neighbours of `r0` have degree `≤ 1`, every vertex reachable from `r0` is `r0` or a
neighbour of `r0`. -/
lemma star (h : Hyp μ R adj) {r0 : α} (hs : ∀ x, adj r0 x → #(R.filter (adj x)) ≤ 1) {v : α}
    (hv : Reach adj r0 v) : v = r0 ∨ adj r0 v := by
  obtain ⟨k, w, h0, hk, hst⟩ := hv
  have key : ∀ j ≤ k, w j = r0 ∨ adj r0 (w j) := by
    intro j
    induction j with
    | zero => intro _; exact Or.inl h0
    | succ j ih =>
      intro hj
      rcases ih (by omega) with e | a
      · right
        rw [← e]
        exact hst j (by omega)
      · left
        exact uniq_of_deg h (hs _ a) (hst j (by omega)) (h.symm _ _ a)
  rw [← hk]
  exact key k le_rfl

/-- A vertex not reachable from a vertex of degree `≥ 2` has degree `≤ 1`. -/
lemma out_deg (h : Hyp μ R adj) {r0 u1 u2 : α} (h1 : adj r0 u1) (h2 : adj r0 u2) (h12 : u1 ≠ u2)
    {v : α} (hv : ¬ Reach adj r0 v) : #(R.filter (adj v)) ≤ 1 := by
  by_contra hc
  push_neg at hc
  obtain ⟨y1, hy1, y3, hy3, hne⟩ := Finset.one_lt_card.mp hc
  rw [mem_filter] at hy1 hy3
  have r0r : Reach adj r0 r0 := ⟨0, wk_zero _⟩
  have ny1 : ¬ Reach adj r0 y1 := fun hh => hv (reach_adj hh (h.symm _ _ hy1.2))
  have ny3 : ¬ Reach adj r0 y3 := fun hh => hv (reach_adj hh (h.symm _ _ hy3.2))
  refine h.noP3 u1 r0 u2 y1 v y3 (h.symm _ _ h1) h2 (h.symm _ _ hy1.2) hy3.2 h12 hne ?_
  intro x hx y hy
  simp only [mem_insert, mem_singleton] at hx hy
  have rx : Reach adj r0 x := by
    rcases hx with rfl | rfl | rfl
    · exact reach_adj r0r h1
    · exact r0r
    · exact reach_adj r0r h2
  have ny : ¬ Reach adj r0 y := by
    rcases hy with rfl | rfl | rfl <;> assumption
  exact ⟨fun e => ny (e ▸ rx), fun a => ny (reach_adj rx a)⟩

/-- One end of each edge (by the order `f`), and all isolated vertices. -/
noncomputable def Aset (adj : α → α → Prop) (O : Finset α) (f : α → ℤ) : Finset α :=
  O.filter (fun v => ∀ x, adj v x → f v < f x)

lemma aset_ind (h : Hyp μ R adj) {O : Finset α} {f : α → ℤ} {a b : α} (ha : a ∈ Aset adj O f)
    (hb : b ∈ Aset adj O f) : ¬ adj a b := fun hab => by
  have h1 := (mem_filter.mp ha).2 b hab
  have h2 := (mem_filter.mp hb).2 a (h.symm _ _ hab)
  exact absurd (h1.trans h2) (lt_irrefl _)

lemma aset_cover (h : Hyp μ R adj) {O : Finset α} {f : α → ℤ} (hf : Function.Injective f)
    (hu : ∀ u ∈ O, ∀ x y, adj u x → adj u y → x = y) {u : α} (huO : u ∈ O) :
    u ∈ Aset adj O f ∨ u ∈ Aset adj O (fun v => -f v) := by
  by_cases hx : ∃ x, adj u x
  · obtain ⟨x, hx⟩ := hx
    have hne : f u ≠ f x := fun e => by
      have := hf e
      subst this
      exact h.irrefl _ hx
    rcases lt_or_gt_of_ne hne with hl | hl
    · left
      refine mem_filter.mpr ⟨huO, fun y hy => ?_⟩
      rw [hu u huO y x hy hx]
      exact hl
    · right
      refine mem_filter.mpr ⟨huO, fun y hy => ?_⟩
      rw [hu u huO y x hy hx]
      exact neg_lt_neg hl
  · push_neg at hx
    left
    exact mem_filter.mpr ⟨huO, fun y hy => absurd hy (hx y)⟩

lemma aset_half (h : Hyp μ R adj) {O : Finset α} {f : α → ℤ}
    (hcl : ∀ u ∈ O, ∀ x, adj u x → x ∈ O) (hu : ∀ u ∈ O, ∀ x y, adj u x → adj u y → x = y)
    (hf : Function.Injective f) : #O ≤ 2 * #(Aset adj O f) := by
  have key : #(O.filter (fun v => ¬ ∀ x, adj v x → f v < f x)) ≤ #(Aset adj O f) := by
    apply card_le_card_of_forall_subsingleton (fun v x => adj v x)
    · intro v hv
      obtain ⟨hvO, hn⟩ := mem_filter.mp hv
      push_neg at hn
      obtain ⟨x, hx, hle⟩ := hn
      have hxO := hcl v hvO x hx
      refine ⟨x, mem_filter.mpr ⟨hxO, fun y hy => ?_⟩, hx⟩
      rw [hu x hxO y v hy (h.symm _ _ hx)]
      have hne : f x ≠ f v := fun e => by
        have := hf e
        subst this
        exact h.irrefl _ hx
      exact lt_of_le_of_ne hle hne
    · intro x hx v1 hv1 v2 hv2
      simp only [Set.mem_setOf_eq] at hv1 hv2
      exact hu x (mem_filter.mp hx).1 v1 v2 (h.symm _ _ hv1.2) (h.symm _ _ hv2.2)
  have := card_filter_add_card_filter_not (s := O) (fun v => ∀ x, adj v x → f v < f x)
  unfold Aset at key ⊢
  omega

lemma arith (μ x y : ℕ) (h9 : 9 ≤ μ) (hs : 4 * μ ≤ x + y + 8) (hx : x ≤ 2 * μ)
    (hy : y ≤ 2 * μ) : 4 * μ * (2 * μ - 8) ≤ 2 * (x * y) := by
  zify [show 8 ≤ 2 * μ by omega] at *
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)]

lemma two_common {X H : Finset α} {x1 x2 : α} (h1 : #(X.filter (fun y => ¬ adj x1 y)) ≤ 1)
    (h2 : #(X.filter (fun y => ¬ adj x2 y)) ≤ 1) (hH : ∀ y ∈ X, adj x1 y → adj x2 y → y ∈ H) :
    #X ≤ #H + 2 := by
  have hs : X ⊆ H ∪ (X.filter (fun y => ¬ adj x1 y) ∪ X.filter (fun y => ¬ adj x2 y)) := by
    intro y hy
    by_cases a1 : adj x1 y
    · by_cases a2 : adj x2 y
      · exact mem_union_left _ (hH y hy a1 a2)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hy, a2⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hy, a1⟩))
  have c1 := card_le_card hs
  have c2 := card_union_le H (X.filter (fun y => ¬ adj x1 y) ∪ X.filter (fun y => ¬ adj x2 y))
  have c3 := card_union_le (X.filter (fun y => ¬ adj x1 y)) (X.filter (fun y => ¬ adj x2 y))
  omega

lemma deg2 (h : Hyp μ R adj) {y x1 x2 : α} (hne : x1 ≠ x2) (h1 : adj x1 y) (h2 : adj x2 y) :
    2 ≤ #(R.filter (adj y)) := by
  have hs : ({x1, x2} : Finset α) ⊆ R.filter (adj y) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_filter.mpr ⟨(h.sub _ _ h1).1, h.symm _ _ h1⟩
    · exact mem_filter.mpr ⟨(h.sub _ _ h2).1, h.symm _ _ h2⟩
  have := card_le_card hs
  rwa [card_pair hne] at this

/-- The proof of Lemma `l:degone`: a vertex `r0` of degree `≥ 2` gives a contradiction. -/
theorem main (h : Hyp μ R adj) (r0 : α) (hr0 : 2 ≤ #(R.filter (adj r0))) : False := by
  have hμ := h.hμ
  have hRc := h.card
  have deg_le := h.deg_le
  obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < #(R.filter (adj r0)))
  rw [mem_filter] at hu1 hu2
  have hr0R : r0 ∈ R := (h.sub _ _ hu1.2).1
  have ev0 : Ev adj r0 r0 := ⟨0, ⟨0, rfl⟩, wk_zero _⟩
  have evR : ∀ {v}, Ev adj r0 v → Reach adj r0 v := fun ⟨k, _, hk⟩ => ⟨k, hk⟩
  set E := R.filter (fun v => Ev adj r0 v) with hE
  set D := R.filter (fun v => Reach adj r0 v ∧ ¬ Ev adj r0 v) with hD
  set O := R.filter (fun v => ¬ Reach adj r0 v) with hO
  have r0E : r0 ∈ E := mem_filter.mpr ⟨hr0R, ev0⟩
  have nbE : ∀ u ∈ E, ∀ x, adj u x → x ∈ D := by
    intro u hu x hx
    rw [mem_filter] at hu ⊢
    exact ⟨(h.sub _ _ hx).2, reach_adj (evR hu.2) hx, (col h (evR hu.2) hx).mp hu.2⟩
  have nbD : ∀ u ∈ D, ∀ x, adj u x → x ∈ E := by
    intro u hu x hx
    rw [mem_filter] at hu ⊢
    refine ⟨(h.sub _ _ hx).2, ?_⟩
    by_contra hc
    exact hu.2.2 ((col h hu.2.1 hx).mpr hc)
  have nbO : ∀ u ∈ O, ∀ x, adj u x → x ∈ O := by
    intro u hu x hx
    rw [mem_filter] at hu ⊢
    exact ⟨(h.sub _ _ hx).2, fun hr => hu.2 (reach_adj hr (h.symm _ _ hx))⟩
  have ED : ∀ x ∈ E, x ∉ D := fun x hx hd => (mem_filter.mp hd).2.2 (mem_filter.mp hx).2
  have EO : ∀ x ∈ E, x ∉ O := fun x hx ho => (mem_filter.mp ho).2 (evR (mem_filter.mp hx).2)
  have DO : ∀ x ∈ D, x ∉ O := fun x hx ho => (mem_filter.mp ho).2 (mem_filter.mp hx).2.1
  have indE : ∀ x ∈ E, ∀ y ∈ E, ¬ adj x y := fun x hx y hy hxy => ED y hy (nbE x hx y hxy)
  have indD : ∀ x ∈ D, ∀ y ∈ D, ¬ adj x y := fun x hx y hy hxy => ED x (nbD y hy x
    (h.symm _ _ hxy)) hx
  have Ouniq : ∀ u ∈ O, ∀ x y, adj u x → adj u y → x = y := fun u hu x y hx hy =>
    uniq_of_deg h (out_deg h hu1.2 hu2.2 hu12 (mem_filter.mp hu).2) hx hy
  have ER : E ⊆ R := filter_subset _ _
  have DR : D ⊆ R := filter_subset _ _
  have OR : O ⊆ R := filter_subset _ _
  -- cardinalities
  have hcard : #E + #D + #O = #R := by
    have h1 := card_filter_add_card_filter_not (s := R) (fun v => Reach adj r0 v)
    have h2 := card_filter_add_card_filter_not (s := R.filter (fun v => Reach adj r0 v))
      (fun v => Ev adj r0 v)
    rw [filter_filter, filter_filter] at h2
    have e1 : R.filter (fun v => Reach adj r0 v ∧ Ev adj r0 v) = E :=
      filter_congr (fun v _ => ⟨fun h' => h'.2, fun h' => ⟨evR h', h'⟩⟩)
    rw [e1, ← hD] at h2
    rw [← hO] at h1
    omega
  -- the two halves `A`, `B` of the vertices outside the component of `r0`
  let f : α → ℤ := fun v => ((Fintype.equivFin α v : ℕ) : ℤ)
  have finj : Function.Injective f := fun a b hab =>
    (Fintype.equivFin α).injective (Fin.ext (by simpa [f] using hab))
  have fninj : Function.Injective (fun v => -f v) := fun a b hab => finj (by simpa using hab)
  set A := Aset adj O f with hA
  set B := Aset adj O (fun v => -f v) with hB
  have hA2 : #O ≤ 2 * #A := aset_half h nbO Ouniq finj
  have hB2 : #O ≤ 2 * #B := aset_half h nbO Ouniq fninj
  have AO : A ⊆ O := filter_subset _ _
  have BO : B ⊆ O := filter_subset _ _
  have hAO : #A ≤ #O := card_le_card AO
  have hBO : #B ≤ #O := card_le_card BO
  have hAB : #O ≤ #A + #B :=
    (card_le_card (fun u hu => mem_union.mpr (aset_cover h finj Ouniq hu))).trans
      (card_union_le _ _)
  -- the independent sets `Z_E = E ∪ A`, `Z_D = D ∪ B`
  have ZEind : ∀ x ∈ E ∪ A, ∀ y ∈ E ∪ A, ¬ adj x y := by
    intro x hx y hy hxy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact indE x hx y hy hxy
    · exact DO y (nbE x hx y hxy) (AO hy)
    · exact EO y hy (nbO x (AO hx) y hxy)
    · exact aset_ind h hx hy hxy
  have ZDind : ∀ x ∈ D ∪ B, ∀ y ∈ D ∪ B, ¬ adj x y := by
    intro x hx y hy hxy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact indD x hx y hy hxy
    · exact EO y (nbD x hx y hxy) (BO hy)
    · exact DO y hy (nbO x (BO hx) y hxy)
    · exact aset_ind h hx hy hxy
  have cZE : #(E ∪ A) = #E + #A :=
    card_union_of_disjoint (disjoint_left.mpr fun x hx hA' => EO x hx (AO hA'))
  have cZD : #(D ∪ B) = #D + #B :=
    card_union_of_disjoint (disjoint_left.mpr fun x hx hB' => DO x hx (BO hB'))
  have ZEsub : E ∪ A ⊆ R := union_subset ER (AO.trans OR)
  have ZDsub : D ∪ B ⊆ R := union_subset DR (BO.trans OR)
  have dE : ∀ u ∈ E, (D ∪ B).filter (adj u) = R.filter (adj u) := by
    intro u hu
    ext x
    simp only [mem_filter, mem_union]
    exact ⟨fun ⟨_, hx⟩ => ⟨(h.sub _ _ hx).2, hx⟩, fun ⟨_, hx⟩ => ⟨Or.inl (nbE u hu x hx), hx⟩⟩
  have dD : ∀ u ∈ D, (E ∪ A).filter (adj u) = R.filter (adj u) := by
    intro u hu
    ext x
    simp only [mem_filter, mem_union]
    exact ⟨fun ⟨_, hx⟩ => ⟨(h.sub _ _ hx).2, hx⟩, fun ⟨_, hx⟩ => ⟨Or.inl (nbD u hu x hx), hx⟩⟩
  have fE : ∀ u ∈ E, D.filter (adj u) = R.filter (adj u) := by
    intro u hu
    ext x
    simp only [mem_filter]
    exact ⟨fun ⟨_, hx⟩ => ⟨(h.sub _ _ hx).2, hx⟩, fun ⟨_, hx⟩ => ⟨nbE u hu x hx, hx⟩⟩
  have fD : ∀ u ∈ D, E.filter (adj u) = R.filter (adj u) := by
    intro u hu
    ext x
    simp only [mem_filter]
    exact ⟨fun ⟨_, hx⟩ => ⟨(h.sub _ _ hx).2, hx⟩, fun ⟨_, hx⟩ => ⟨nbD u hu x hx, hx⟩⟩
  have degE : ∀ u ∈ E, #(R.filter (adj u)) ≤ #D := fun u hu => by
    rw [← fE u hu]; exact card_filter_le _ _
  have degD : ∀ u ∈ D, #(R.filter (adj u)) ≤ #E := fun u hu => by
    rw [← fD u hu]; exact card_filter_le _ _
  have dichE : 11 ≤ #D + #B → ∀ u ∈ E,
      #(R.filter (adj u)) ≤ 1 ∨ #D + #B ≤ #(R.filter (adj u)) + 1 := by
    intro h11 u hu
    have := h.clique (D ∪ B) ZDsub ZDind (by rw [cZD]; exact h11) u (ER hu) (fun hm => by
      rcases mem_union.mp hm with h' | h'
      · exact ED u hu h'
      · exact EO u hu (BO h'))
    rwa [dE u hu, cZD] at this
  have dichD : 11 ≤ #E + #A → ∀ u ∈ D,
      #(R.filter (adj u)) ≤ 1 ∨ #E + #A ≤ #(R.filter (adj u)) + 1 := by
    intro h11 u hu
    have := h.clique (E ∪ A) ZEsub ZEind (by rw [cZE]; exact h11) u (DR hu) (fun hm => by
      rcases mem_union.mp hm with h' | h'
      · exact ED u h' hu
      · exact DO u hu (AO h'))
    rwa [dD u hu, cZE] at this
  have starE : (∀ x ∈ D, #(R.filter (adj x)) ≤ 1) → #E ≤ 1 := by
    intro hl
    have : ∀ v ∈ E, v = r0 := by
      intro v hv
      rcases star h (fun x hx => hl x (nbE r0 r0E x hx)) (evR (mem_filter.mp hv).2) with e | a
      · exact e
      · exact absurd (nbE r0 r0E v a) (ED v hv)
    exact card_le_one.mpr fun x hx y hy => (this x hx).trans (this y hy).symm
  have r0deg : #(R.filter (adj r0)) ≤ #D := degE r0 r0E
  have dr0 := deg_le r0
  by_cases cD : 11 ≤ #D + #B
  · by_cases cE : 11 ≤ #E + #A
    · -- Case I
      have hq : #B ≤ 1 := by
        rcases dichE cD r0 r0E with h1 | h1 <;> omega
      obtain ⟨u0, hu0D, hu0⟩ : ∃ u0 ∈ D, 2 ≤ #(R.filter (adj u0)) := by
        by_contra hc
        push_neg at hc
        have := starE (fun x hx => by have := hc x hx; omega)
        omega
      have hp : #A ≤ 1 := by
        rcases dichD cE u0 hu0D with h1 | h1
        · omega
        · have := degD u0 hu0D; omega
      have du0 := deg_le u0
      set HE := E.filter (fun x => 2 ≤ #(R.filter (adj x))) with hHE
      set HD := D.filter (fun x => 2 ≤ #(R.filter (adj x))) with hHD
      have hiE : ∀ x ∈ HE, #D + #B ≤ #(R.filter (adj x)) + 1 := fun x hx => by
        have hx' := mem_filter.mp hx
        rcases dichE cD x hx'.1 with h1 | h1
        · omega
        · exact h1
      have hiD : ∀ x ∈ HD, #E + #A ≤ #(R.filter (adj x)) + 1 := fun x hx => by
        have hx' := mem_filter.mp hx
        rcases dichD cE x hx'.1 with h1 | h1
        · omega
        · exact h1
      have nonE : ∀ x ∈ HE, #(D.filter (fun y => ¬ adj x y)) + #B ≤ 1 := by
        intro x hx
        have e := card_filter_add_card_filter_not (s := D) (adj x)
        rw [fE x (mem_filter.mp hx).1] at e
        have := hiE x hx
        omega
      have nonD : ∀ x ∈ HD, #(E.filter (fun y => ¬ adj x y)) + #A ≤ 1 := by
        intro x hx
        have e := card_filter_add_card_filter_not (s := E) (adj x)
        rw [fD x (mem_filter.mp hx).1] at e
        have := hiD x hx
        omega
      have twoE : 2 ≤ #HE → #D ≤ #HD + 2 := by
        intro h2
        obtain ⟨x1, hx1, x2, hx2, hne⟩ := one_lt_card.mp h2
        exact two_common (by have := nonE x1 hx1; omega) (by have := nonE x2 hx2; omega)
          (fun y hy a1 a2 => mem_filter.mpr ⟨hy, deg2 h hne a1 a2⟩)
      have twoD : 2 ≤ #HD → #E ≤ #HE + 2 := by
        intro h2
        obtain ⟨x1, hx1, x2, hx2, hne⟩ := one_lt_card.mp h2
        exact two_common (by have := nonD x1 hx1; omega) (by have := nonD x2 hx2; omega)
          (fun y hy a1 a2 => mem_filter.mpr ⟨hy, deg2 h hne a1 a2⟩)
      have r0H : r0 ∈ HE := mem_filter.mpr ⟨r0E, hr0⟩
      have u0H : u0 ∈ HD := mem_filter.mpr ⟨hu0D, hu0⟩
      have hHE1 : 1 ≤ #HE := card_pos.mpr ⟨r0, r0H⟩
      have hHD1 : 1 ≤ #HD := card_pos.mpr ⟨u0, u0H⟩
      have lowE : ∀ x ∈ E, x ∉ HE → #(R.filter (adj x)) ≤ 1 := fun x hx hn => by
        have : ¬ 2 ≤ #(R.filter (adj x)) := fun h2 => hn (mem_filter.mpr ⟨hx, h2⟩)
        omega
      have lowD : ∀ x ∈ D, x ∉ HD → #(R.filter (adj x)) ≤ 1 := fun x hx hn => by
        have : ¬ 2 ≤ #(R.filter (adj x)) := fun h2 => hn (mem_filter.mpr ⟨hx, h2⟩)
        omega
      have hr0hi := hiE r0 r0H
      have hu0hi := hiD u0 u0H
      by_cases hh : #HE = 1 ∧ #HD = 1
      · -- one high vertex on each side: the double star `S(3,3)`
        have HEs : ∀ x ∈ HE, x = r0 := fun x hx => card_le_one.mp (by omega) x hx r0 r0H
        have HDs : ∀ x ∈ HD, x = u0 := fun x hx => card_le_one.mp (by omega) x hx u0 u0H
        have r0u0 : r0 ≠ u0 := fun e => ED r0 r0E (e ▸ hu0D)
        have hadj : adj r0 u0 := by
          by_contra hn
          have := star h (fun x hx => lowD x (nbE r0 r0E x hx)
            (fun hm => hn (HDs x hm ▸ hx))) (mem_filter.mp hu0D).2.1
          rcases this with e | e
          · exact r0u0 e.symm
          · exact hn e
        have L1 : 2 < #((R.filter (adj r0)).erase u0) := by
          rw [card_erase_of_mem (mem_filter.mpr ⟨(h.sub _ _ hadj).2, hadj⟩)]
          omega
        have L2 : 2 < #((R.filter (adj u0)).erase r0) := by
          rw [card_erase_of_mem (mem_filter.mpr ⟨hr0R, h.symm _ _ hadj⟩)]
          omega
        obtain ⟨l1, hl1, l2, hl2, l3, hl3, n12, n13, n23⟩ := two_lt_card.mp L1
        obtain ⟨k1, hk1, k2, hk2, k3, hk3, m12, m13, m23⟩ := two_lt_card.mp L2
        have Pl : ∀ l ∈ (R.filter (adj r0)).erase u0, l ∈ D ∧ l ≠ u0 ∧ adj r0 l := fun l hl => by
          obtain ⟨hne, hm⟩ := mem_erase.mp hl
          exact ⟨nbE r0 r0E l (mem_filter.mp hm).2, hne, (mem_filter.mp hm).2⟩
        have Pk : ∀ k ∈ (R.filter (adj u0)).erase r0, k ∈ E ∧ k ≠ r0 ∧ adj u0 k := fun k hk => by
          obtain ⟨hne, hm⟩ := mem_erase.mp hk
          exact ⟨nbD u0 hu0D k (mem_filter.mp hm).2, hne, (mem_filter.mp hm).2⟩
        have cross : ∀ x y, (x = r0 ∨ (x ∈ D ∧ x ≠ u0 ∧ adj r0 x)) →
            (y = u0 ∨ (y ∈ E ∧ y ≠ r0 ∧ adj u0 y)) →
            x ≠ y ∧ ((x = r0 ∧ y = u0) ∨ ¬ adj x y) := by
          intro x y hx hy
          rcases hx with ex | ⟨xD, xu, xa⟩ <;> rcases hy with ey | ⟨yE, yr, ya⟩
          · exact ⟨by rw [ex, ey]; exact r0u0, Or.inl ⟨ex, ey⟩⟩
          · rw [ex]
            exact ⟨fun e => yr e.symm, Or.inr (indE _ r0E _ yE)⟩
          · rw [ey]
            exact ⟨xu, Or.inr (indD _ xD _ hu0D)⟩
          · refine ⟨fun e => ED y yE (e ▸ xD), Or.inr fun hxy => yr ?_⟩
            exact uniq_of_deg h (lowD x xD (fun hm => xu (HDs x hm))) hxy (h.symm _ _ xa)
        refine h.noS33 r0 u0 l1 l2 l3 k1 k2 k3 hadj (Pl _ hl1).2.2 (Pl _ hl2).2.2 (Pl _ hl3).2.2
          (Pk _ hk1).2.2 (Pk _ hk2).2.2 (Pk _ hk3).2.2 n12 n13 n23 m12 m13 m23 ?_
        intro x hx y hy
        apply cross
        · simp only [mem_insert, mem_singleton] at hx
          rcases hx with e | e | e | e
          · exact Or.inl e
          · exact Or.inr (e ▸ Pl _ hl1)
          · exact Or.inr (e ▸ Pl _ hl2)
          · exact Or.inr (e ▸ Pl _ hl3)
        · simp only [mem_insert, mem_singleton] at hy
          rcases hy with e | e | e | e
          · exact Or.inl e
          · exact Or.inr (e ▸ Pk _ hk1)
          · exact Or.inr (e ▸ Pk _ hk2)
          · exact Or.inr (e ▸ Pk _ hk3)
      · -- many high vertices on both sides: `G_i` is dense
        have h3 : 3 ≤ #HE ∧ 3 ≤ #HD := by
          rcases (by omega : 2 ≤ #HE ∨ 2 ≤ #HD) with h2 | h2
          · have := twoE h2
            have := twoD (by omega)
            omega
          · have := twoD h2
            have := twoE (by omega)
            omega
        set LE := E.filter (fun x => ¬ 2 ≤ #(R.filter (adj x))) with hLE
        set LD := D.filter (fun x => ¬ 2 ≤ #(R.filter (adj x))) with hLD
        have cE' : #HE + #LE = #E := card_filter_add_card_filter_not _
        have cD' : #HD + #LD = #D := card_filter_add_card_filter_not _
        have cntE : #LE * (#HD - 1) ≤ #HD * (1 - #A) := by
          apply card_mul_le_card_mul (fun x y => ¬ adj x y)
          · intro x hx
            have e := card_filter_add_card_filter_not (s := HD) (adj x)
            have hs : HD.filter (adj x) ⊆ R.filter (adj x) := fun z hz =>
              mem_filter.mpr ⟨(h.sub _ _ (mem_filter.mp hz).2).2, (mem_filter.mp hz).2⟩
            have h1 := card_le_card hs
            have h2 : #(R.filter (adj x)) ≤ 1 := by
              have := (mem_filter.mp hx).2
              omega
            simp only [bipartiteAbove]
            omega
          · intro y hy
            have e := card_filter_add_card_filter_not (s := E) (adj y)
            rw [fD y (mem_filter.mp hy).1] at e
            have hs : LE.bipartiteBelow (fun x y => ¬ adj x y) y ⊆ E.filter (fun x => ¬ adj y x) := by
              intro x hx
              simp only [bipartiteBelow, mem_filter] at hx ⊢
              exact ⟨(mem_filter.mp hx.1).1, fun a => hx.2 (h.symm _ _ a)⟩
            have h1 := card_le_card hs
            have := hiD y hy
            omega
        have cntD : #LD * (#HE - 1) ≤ #HE * (1 - #B) := by
          apply card_mul_le_card_mul (fun x y => ¬ adj x y)
          · intro x hx
            have e := card_filter_add_card_filter_not (s := HE) (adj x)
            have hs : HE.filter (adj x) ⊆ R.filter (adj x) := fun z hz =>
              mem_filter.mpr ⟨(h.sub _ _ (mem_filter.mp hz).2).2, (mem_filter.mp hz).2⟩
            have h1 := card_le_card hs
            have h2 : #(R.filter (adj x)) ≤ 1 := by
              have := (mem_filter.mp hx).2
              omega
            simp only [bipartiteAbove]
            omega
          · intro y hy
            have e := card_filter_add_card_filter_not (s := D) (adj y)
            rw [fE y (mem_filter.mp hy).1] at e
            have hs : LD.bipartiteBelow (fun x y => ¬ adj x y) y ⊆ D.filter (fun x => ¬ adj y x) := by
              intro x hx
              simp only [bipartiteBelow, mem_filter] at hx ⊢
              exact ⟨(mem_filter.mp hx.1).1, fun a => hx.2 (h.symm _ _ a)⟩
            have h1 := card_le_card hs
            have := hiE y hy
            omega
        have hsum : #HE * (#D + #B - 1) + #HD * (#E + #A - 1) ≤
            ∑ r ∈ R, #(R.filter (adj r)) := by
          have hsub : HE ∪ HD ⊆ R := union_subset ((filter_subset _ _).trans ER)
            ((filter_subset _ _).trans DR)
          have hdisj : Disjoint HE HD := disjoint_left.mpr fun x hx hx' =>
            ED x (mem_filter.mp hx).1 (mem_filter.mp hx').1
          have s1 := card_nsmul_le_sum HE (fun r => #(R.filter (adj r))) (#D + #B - 1)
            (fun x hx => by have := hiE x hx; omega)
          have s2 := card_nsmul_le_sum HD (fun r => #(R.filter (adj r))) (#E + #A - 1)
            (fun x hx => by have := hiD x hx; omega)
          rw [smul_eq_mul] at s1 s2
          calc #HE * (#D + #B - 1) + #HD * (#E + #A - 1)
              ≤ ∑ r ∈ HE, #(R.filter (adj r)) + ∑ r ∈ HD, #(R.filter (adj r)) := add_le_add s1 s2
            _ = ∑ r ∈ HE ∪ HD, #(R.filter (adj r)) := (sum_union hdisj).symm
            _ ≤ ∑ r ∈ R, #(R.filter (adj r)) := sum_le_sum_of_subset hsub
        apply h.dense
        have hpq : #A = #B := by omega
        rcases (by omega : #A = 0 ∨ #A = 1) with p0 | p1
        · have hB0 : #B = 0 := by omega
          rw [p0, Nat.sub_zero, Nat.mul_one] at cntE
          rw [hB0, Nat.sub_zero, Nat.mul_one] at cntD
          have lE1 : #LE ≤ 1 := by
            by_contra hc
            push_neg at hc
            have := Nat.mul_le_mul_right (#HD - 1) (show 2 ≤ #LE by omega)
            omega
          have lD1 : #LD ≤ 1 := by
            by_contra hc
            push_neg at hc
            have := Nat.mul_le_mul_right (#HE - 1) (show 2 ≤ #LD by omega)
            omega
          have m1 : (#E - 1) * (#D - 1) ≤ #HE * (#D + #B - 1) := Nat.mul_le_mul (by omega) (by omega)
          have m2 : (#D - 1) * (#E - 1) ≤ #HD * (#E + #A - 1) := Nat.mul_le_mul (by omega) (by omega)
          have a1 := arith μ (#E - 1) (#D - 1) hμ (by omega) (by omega) (by omega)
          rw [Nat.mul_comm (#D - 1)] at m2
          omega
        · have hB1 : #B = 1 := by omega
          rw [p1, Nat.sub_self, Nat.mul_zero] at cntE
          rw [hB1, Nat.sub_self, Nat.mul_zero] at cntD
          have lE0 : #LE = 0 := by
            rcases Nat.mul_eq_zero.mp (Nat.le_zero.mp cntE) with h0 | h0
            · exact h0
            · omega
          have lD0 : #LD = 0 := by
            rcases Nat.mul_eq_zero.mp (Nat.le_zero.mp cntD) with h0 | h0
            · exact h0
            · omega
          have m1 : #E * #D ≤ #HE * (#D + #B - 1) := Nat.mul_le_mul (by omega) (by omega)
          have m2 : #D * #E ≤ #HD * (#E + #A - 1) := Nat.mul_le_mul (by omega) (by omega)
          have a1 := arith μ #E #D hμ (by omega) (by omega) (by omega)
          rw [Nat.mul_comm #D] at m2
          omega
    · -- Case II: `Z_E` small
      rcases dichE cD r0 r0E with h1 | h1 <;> omega
  · -- Case II: `Z_D` small
    have cE : 11 ≤ #E + #A := by omega
    have lowD : ∀ x ∈ D, #(R.filter (adj x)) ≤ 1 := by
      intro x hx
      rcases dichD cE x hx with h1 | h1
      · exact h1
      · have := deg_le x
        omega
    have := starE lowD
    omega

/-- **Lemma `l:degone`**, abstract form. -/
theorem degone {μ : ℕ} {R : Finset α} {adj : α → α → Prop} (h : Hyp μ R adj) (r : α) :
    #(R.filter (adj r)) ≤ 1 := by
  by_contra hc
  push_neg at hc
  exact main h r (by omega)

end Plane26.Three.Deg

/-! ## Lemma `l:components` -/

namespace Plane26.Three.AllYGraph

variable {κ : Type*} [Fintype κ] {μ : ℕ} {T : κ → κ → ℕ}

/-- `R_i`: the vertices `≠ i` not joined to `i`. -/
noncomputable def Rn (T : κ → κ → ℕ) (i : κ) : Finset κ :=
  univ.filter fun x => x ≠ i ∧ T i x + T x i = 0

lemma comp_mem_Rn {i x : κ} : x ∈ Rn T i ↔ x ≠ i ∧ T i x + T x i = 0 := by simp [Rn]

lemma comp_symm {x y : κ} : x ∈ Rn T y ↔ y ∈ Rn T x := by
  simp only [comp_mem_Rn]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨Ne.symm h1, by omega⟩

lemma comp_not_self (i : κ) : i ∉ Rn T i := by simp [Rn]

lemma comp_card (hG : AllYGraph μ T) (i : κ) : #(Rn T i) + 6 = 4 * μ := by
  have hA : #(univ.filter fun x => T i x + T x i = 1) = 4 * μ := by
    rw [card_eq_sum_ones, sum_filter]
    have e : ∀ x, (if T i x + T x i = 1 then 1 else 0) = T i x + T x i := fun x => by
      have := hG.asym i x; split_ifs <;> omega
    rw [sum_congr rfl fun x _ => e x, sum_add_distrib, hG.out, hG.inn]; ring
  have hB : #(univ.filter fun x => ¬ (T i x + T x i = 1)) = #(Rn T i) + 1 := by
    have e : univ.filter (fun x => ¬ (T i x + T x i = 1)) = insert i (Rn T i) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, comp_mem_Rn]
      have := hG.asym i x
      constructor
      · intro h
        by_cases hx : x = i
        · exact Or.inl hx
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (rfl | ⟨_, h⟩)
        · rw [hG.diag]; omega
        · omega
    rw [e, card_insert_of_notMem (comp_not_self i)]
  have := card_filter_add_card_filter_not (s := (univ : Finset κ)) (fun x => T i x + T x i = 1)
  rw [hA, hB, card_univ] at this
  have := hG.card
  omega

lemma comp_split (hG : AllYGraph μ T) {i r : κ} (hr : r ∈ Rn T i) :
    #(Rn T r ∩ Rn T i) + #((Rn T i).filter fun r' => T r r' + T r' r = 1) + 1 = #(Rn T i) := by
  have e := card_filter_add_card_filter_not (s := Rn T i) (fun r' => T r r' + T r' r = 1)
  have h : (Rn T i).filter (fun r' => ¬ (T r r' + T r' r = 1)) = insert r (Rn T r ∩ Rn T i) := by
    ext x
    simp only [mem_filter, mem_insert, mem_inter]
    have := hG.asym r x
    constructor
    · rintro ⟨hx, h⟩
      by_cases hxr : x = r
      · exact Or.inl hxr
      · exact Or.inr ⟨comp_mem_Rn.mpr ⟨hxr, by omega⟩, hx⟩
    · rintro (rfl | ⟨h, hx⟩)
      · exact ⟨hr, by rw [hG.diag]; omega⟩
      · exact ⟨hx, by have := (comp_mem_Rn.mp h).2; omega⟩
  have hn : r ∉ Rn T r ∩ Rn T i := fun h => comp_not_self r (mem_inter.mp h).1
  rw [h, card_insert_of_notMem hn] at e
  omega

lemma comp_split2 {i r : κ} (hr : r ∈ Rn T i) :
    #(Rn T r) = 1 + #(Rn T r ∩ Rn T i) + #((Rn T r).filter fun x => x ∉ insert i (Rn T i)) := by
  have e := card_filter_add_card_filter_not (s := Rn T r) (fun x => x ∈ insert i (Rn T i))
  have h : (Rn T r).filter (fun x => x ∈ insert i (Rn T i)) = insert i (Rn T r ∩ Rn T i) := by
    ext x
    simp only [mem_filter, mem_insert, mem_inter]
    constructor
    · rintro ⟨hx, rfl | h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, h⟩
    · rintro (rfl | ⟨hx, h⟩)
      · exact ⟨comp_symm.mp hr, Or.inl rfl⟩
      · exact ⟨hx, Or.inr h⟩
  have hn : i ∉ Rn T r ∩ Rn T i := fun h => comp_not_self i (mem_inter.mp h).2
  rw [h, card_insert_of_notMem hn] at e
  omega

section main

variable (hG : AllYGraph μ T)
  (hdeg : ∀ i, ∀ r ∈ Rn T i, #((Rn T i).filter fun r' => T r r' + T r' r = 1) ≤ 1)
include hG hdeg

lemma comp_out {i r : κ} (hr : r ∈ Rn T i) :
    #((Rn T r).filter fun x => x ∉ insert i (Rn T i)) ≤ 1 := by
  have := comp_split hG hr
  have := comp_split2 hr
  have := comp_card hG i
  have := comp_card hG r
  have := hdeg i r hr
  omega

lemma comp_common {i r : κ} (hr : r ∈ Rn T i) : 4 * μ ≤ #(Rn T r ∩ Rn T i) + 8 := by
  have := comp_split hG hr
  have := comp_card hG i
  have := hdeg i r hr
  omega

lemma comp_zbig {i r z : κ} (hz : z ∉ insert i (Rn T i)) (hr : r ∈ Rn T i) (hzr : z ∈ Rn T r) :
    4 * μ ≤ #(Rn T z ∩ Rn T i) + 7 := by
  have hc := comp_common hG hdeg hzr
  have hsub : insert r (Rn T z ∩ Rn T r) ⊆ Rn T z ∩ Rn T i := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_inter.mpr ⟨comp_symm.mp hzr, hr⟩
    · obtain ⟨hxz, hxr⟩ := mem_inter.mp hx
      refine mem_inter.mpr ⟨hxz, ?_⟩
      by_contra hxi
      have hxi' : x ≠ i := by
        intro h; subst h; exact hz (mem_insert_of_mem (comp_symm.mp hxz))
      have h1 : x ∈ (Rn T r).filter (fun x => x ∉ insert i (Rn T i)) :=
        mem_filter.mpr ⟨hxr, by simp [hxi, hxi']⟩
      have h2 : z ∈ (Rn T r).filter (fun x => x ∉ insert i (Rn T i)) := mem_filter.mpr ⟨hzr, hz⟩
      have := card_le_one.mp (comp_out hG hdeg hr) _ h1 _ h2
      subst this
      exact comp_not_self x hxz
  have hn : r ∉ Rn T z ∩ Rn T r := fun h => comp_not_self r (mem_inter.mp h).2
  have := card_le_card hsub
  rw [card_insert_of_notMem hn] at this
  omega

/-- `Z(i)`: vertices outside `{i} ∪ R_i` with an `N`-neighbour in `R_i`. -/
noncomputable def comp_Z (T : κ → κ → ℕ) (i : κ) : Finset κ :=
  univ.filter fun z => z ∉ insert i (Rn T i) ∧ ∃ r ∈ Rn T i, z ∈ Rn T r

omit hG hdeg in
lemma comp_mem_Z {i z : κ} : z ∈ comp_Z T i ↔ z ∉ insert i (Rn T i) ∧ ∃ r ∈ Rn T i, z ∈ Rn T r := by
  simp [comp_Z]

lemma comp_Z_card (hμ : 9 ≤ μ) (i : κ) : #(comp_Z T i) ≤ 1 := by
  refine card_le_one.mpr fun z hz z' hz' => ?_
  by_contra hne
  obtain ⟨hz1, r, hr, hzr⟩ := comp_mem_Z.mp hz
  obtain ⟨hz1', r', hr', hzr'⟩ := comp_mem_Z.mp hz'
  have hA := comp_zbig hG hdeg hz1 hr hzr
  have hB := comp_zbig hG hdeg hz1' hr' hzr'
  have hd : Disjoint (Rn T z ∩ Rn T i) (Rn T z' ∩ Rn T i) := by
    refine disjoint_left.mpr fun x hx hx' => hne ?_
    obtain ⟨hxz, hxi⟩ := mem_inter.mp hx
    obtain ⟨hxz', -⟩ := mem_inter.mp hx'
    have h1 : z ∈ (Rn T x).filter (fun x => x ∉ insert i (Rn T i)) :=
      mem_filter.mpr ⟨comp_symm.mp hxz, hz1⟩
    have h2 : z' ∈ (Rn T x).filter (fun x => x ∉ insert i (Rn T i)) :=
      mem_filter.mpr ⟨comp_symm.mp hxz', hz1'⟩
    exact card_le_one.mp (comp_out hG hdeg hxi) _ h1 _ h2
  have hu : (Rn T z ∩ Rn T i) ∪ (Rn T z' ∩ Rn T i) ⊆ Rn T i :=
    union_subset inter_subset_right inter_subset_right
  have := card_le_card hu
  rw [card_union_of_disjoint hd] at this
  have := comp_card hG i
  omega

/-- `C(i) = {i} ∪ R_i ∪ Z(i)`. -/
noncomputable def comp_C (T : κ → κ → ℕ) (i : κ) : Finset κ := insert i (Rn T i) ∪ comp_Z T i

lemma comp_closed (hμ : 9 ≤ μ) {i x y : κ} (hx : x ∈ comp_C T i) (hy : y ∈ Rn T x) :
    y ∈ comp_C T i := by
  unfold comp_C at hx ⊢
  rcases mem_union.mp hx with hx | hx
  · rcases mem_insert.mp hx with rfl | hx
    · exact mem_union_left _ (mem_insert_of_mem hy)
    · by_cases hy' : y ∈ insert i (Rn T i)
      · exact mem_union_left _ hy'
      · exact mem_union_right _ (comp_mem_Z.mpr ⟨hy', x, hx, hy⟩)
  · obtain ⟨hz, r0, hr0, hzr0⟩ := comp_mem_Z.mp hx
    by_contra hyC
    have hy1 : y ∉ insert i (Rn T i) := fun h => hyC (mem_union_left _ h)
    have hy2 : y ∉ comp_Z T i := fun h => hyC (mem_union_right _ h)
    have hc := comp_common hG hdeg hy
    obtain ⟨u, hu⟩ : (Rn T y ∩ Rn T x).Nonempty := by
      rw [← card_pos]; omega
    obtain ⟨huy, hux⟩ := mem_inter.mp hu
    have hu1 : u ∉ insert i (Rn T i) := by
      intro h
      rcases mem_insert.mp h with rfl | h
      · exact hy1 (mem_insert_of_mem (comp_symm.mp huy))
      · exact hy2 (comp_mem_Z.mpr ⟨hy1, u, h, comp_symm.mp huy⟩)
    have hbig := comp_zbig hG hdeg hz hr0 hzr0
    have e := card_filter_add_card_filter_not (s := Rn T x) (fun w => w ∈ Rn T i)
    rw [filter_mem_eq_inter] at e
    have hcx := comp_card hG x
    have hW : #((Rn T x).filter fun w => w ∉ Rn T i) ≤ 1 := by omega
    have h1 : u ∈ (Rn T x).filter (fun w => w ∉ Rn T i) :=
      mem_filter.mpr ⟨hux, fun h => hu1 (mem_insert_of_mem h)⟩
    have h2 : y ∈ (Rn T x).filter (fun w => w ∉ Rn T i) :=
      mem_filter.mpr ⟨hy, fun h => hy1 (mem_insert_of_mem h)⟩
    have := card_le_one.mp hW _ h1 _ h2
    subst this
    exact comp_not_self u huy

omit hG hdeg in
lemma comp_contains {D : Finset κ} (hD : ∀ x ∈ D, ∀ y ∈ Rn T x, y ∈ D) {i x : κ} (hx : x ∈ D)
    (hxC : x ∈ comp_C T i) : comp_C T i ⊆ D := by
  have hi : i ∈ D := by
    rcases mem_union.mp hxC with h | h
    · rcases mem_insert.mp h with rfl | h
      · exact hx
      · exact hD x hx i (comp_symm.mp h)
    · obtain ⟨-, r, hr, hxr⟩ := comp_mem_Z.mp h
      exact hD r (hD x hx r (comp_symm.mp hxr)) i (comp_symm.mp hr)
  intro y hy
  rcases mem_union.mp hy with h | h
  · rcases mem_insert.mp h with rfl | h
    · exact hi
    · exact hD i hi y h
  · obtain ⟨-, r, hr, hyr⟩ := comp_mem_Z.mp h
    exact hD r (hD i hi r hr) y hyr

lemma comp_disj (hμ : 9 ≤ μ) {i j : κ} (hj : j ∉ comp_C T i) :
    Disjoint (comp_C T i) (comp_C T j) := by
  refine disjoint_left.mpr fun x hxi hxj => hj ?_
  have := comp_contains (fun x hx y hy => comp_closed hG hdeg hμ hx hy) hxi hxj
  exact this (mem_union_left _ (mem_insert_self _ _))

lemma comp_C_card (hμ : 9 ≤ μ) (i : κ) :
    4 * μ ≤ #(comp_C T i) + 5 ∧ #(comp_C T i) + 4 ≤ 4 * μ := by
  have h1 := card_insert_of_notMem (comp_not_self (T := T) i)
  have h2 := comp_card hG i
  have h3 := comp_Z_card hG hdeg hμ i
  have h4 := card_union_le (insert i (Rn T i)) (comp_Z T i)
  have h5 := card_le_card (subset_union_left (s₁ := insert i (Rn T i)) (s₂ := comp_Z T i))
  unfold comp_C
  omega

end main

/-- **Lemma `l:components`.** -/
theorem components (hG : AllYGraph μ T) (hμ : 9 ≤ μ)
    (hdeg : ∀ i, ∀ r ∈ Rn T i, #((Rn T i).filter fun r' => T r r' + T r' r = 1) ≤ 1) : False := by
  have hv := hG.card
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i0⟩ := this
  have c0 := comp_C_card hG hdeg hμ i0
  obtain ⟨i1, -, hi1⟩ := exists_mem_notMem_of_card_lt_card
    (s := comp_C T i0) (t := univ) (by rw [card_univ]; omega)
  have c1 := comp_C_card hG hdeg hμ i1
  have hu := card_union_le (comp_C T i0) (comp_C T i1)
  obtain ⟨i2, -, hi2⟩ := exists_mem_notMem_of_card_lt_card
    (s := comp_C T i0 ∪ comp_C T i1) (t := univ) (by rw [card_univ]; omega)
  have c2 := comp_C_card hG hdeg hμ i2
  have d01 := comp_disj hG hdeg hμ hi1
  have d02 := comp_disj hG hdeg hμ (fun h => hi2 (mem_union_left _ h))
  have d12 := comp_disj hG hdeg hμ (fun h => hi2 (mem_union_right _ h))
  have hd : Disjoint (comp_C T i0 ∪ comp_C T i1) (comp_C T i2) := disjoint_union_left.mpr ⟨d02, d12⟩
  have := card_le_univ (comp_C T i0 ∪ comp_C T i1 ∪ comp_C T i2)
  rw [card_union_of_disjoint hd, card_union_of_disjoint d01] at this
  omega

end Plane26.Three.AllYGraph

/-! ## Spectral input and local structure -/

namespace Plane26.Three.AllYGraph

variable {κ : Type*} [Fintype κ] {μ : ℕ} {T : κ → κ → ℕ}

lemma T01 (hG : AllYGraph μ T) (a b : κ) : T a b = 0 ∨ T a b = 1 := by
  have := hG.le_one a b; omega

lemma S01 (hG : AllYGraph μ T) (a b : κ) : T a b + T b a = 0 ∨ T a b + T b a = 1 := by
  have := hG.asym a b; omega

/-- `θ = 2√(μ² - μ + 1) - 2μ + 2 ≤ 37/34` for `μ ≥ 9`. -/
lemma theta_le (hμ : 9 ≤ μ) : 2 * Real.sqrt ((μ : ℝ) ^ 2 - μ + 1) - 2 * μ + 2 ≤ 37 / 34 := by
  have hμ' : (9 : ℝ) ≤ μ := by exact_mod_cast hμ
  have : Real.sqrt ((μ : ℝ) ^ 2 - μ + 1) ≤ μ - 1 / 2 + 3 / 68 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

lemma theta_nonneg : 0 ≤ 2 * Real.sqrt ((μ : ℝ) ^ 2 - μ + 1) := by positivity

lemma rowS (hG : AllYGraph μ T) (a : κ) : ∑ b, ((T a b : ℝ) + T b a) = 4 * μ := by
  have h : ∑ b, (T a b + T b a) = 4 * μ := by rw [sum_add_distrib, hG.out, hG.inn]; ring
  exact_mod_cast h

/-- The bound of Lemma `l:spec`(a), (c) as one quadratic-form inequality valid for all `z`:
`zᵀ S z ≤ (∑ z)² + (37/34) ‖z‖²` (`μ ≥ 9`). -/
theorem sform (hG : AllYGraph μ T) (hμ : 9 ≤ μ) (z : κ → ℝ) :
    ∑ a, ∑ b, z a * z b * ((T a b : ℝ) + T b a) ≤ (∑ a, z a) ^ 2 + 37 / 34 * ∑ a, z a ^ 2 := by
  set v : ℝ := ((Fintype.card κ : ℕ) : ℝ) with hv
  have hv' : v = 8 * μ - 5 := by
    have := hG.card
    have h : ((Fintype.card κ : ℕ) : ℝ) + 5 = 8 * μ := by exact_mod_cast this
    rw [hv]; linarith
  have hμ' : (9 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hvpos : 0 < v := by rw [hv']; linarith
  set s := ∑ a, z a with hs
  set c := s / v with hc
  have hcv : v * c = s := by rw [hc]; field_simp
  set z0 : κ → ℝ := fun a => z a - c with hz0
  have hsum0 : ∑ a, z0 a = 0 := by
    simp only [hz0, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [← hv, hcv]; ring
  have hq := quad hG z0 hsum0
  have hθ := theta_le hμ
  have hn0 : ∑ a, z0 a ^ 2 = ∑ a, z a ^ 2 - v * c ^ 2 := by
    have : ∀ a, z0 a ^ 2 = z a ^ 2 - 2 * c * z a + c ^ 2 := fun a => by simp only [hz0]; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum]
    rw [← hv, ← hs, ← hcv]; ring
  have hnn : 0 ≤ ∑ a, z0 a ^ 2 := sum_nonneg fun a _ => sq_nonneg _
  -- expansion
  set Sm : κ → κ → ℝ := fun a b => (T a b : ℝ) + T b a with hSm
  have hrow : ∀ a, ∑ b, Sm a b = 4 * μ := fun a => rowS hG a
  have hcol : ∀ b, ∑ a, Sm a b = 4 * μ := fun b => by
    rw [← hrow b]; exact sum_congr rfl fun a _ => by simp only [hSm]; ring
  have hexp : ∑ a, ∑ b, z a * z b * Sm a b =
      ∑ a, ∑ b, z0 a * z0 b * Sm a b + 4 * μ * v * c ^ 2 := by
    have e : ∀ a, ∑ b, z a * z b * Sm a b =
        ∑ b, z0 a * z0 b * Sm a b + c * z0 a * (4 * μ) + c * ∑ b, z0 b * Sm a b +
          c ^ 2 * (4 * μ) := fun a => by
      rw [← hrow a, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      simp only [hz0]; ring
    rw [sum_congr rfl fun a _ => e a, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    have h1 : ∑ a, c * z0 a * (4 * (μ : ℝ)) = 0 := by
      rw [← sum_mul, ← mul_sum, hsum0]; ring
    have h2 : ∑ a, c * ∑ b, z0 b * Sm a b = 0 := by
      rw [← mul_sum, sum_comm]
      simp only [← mul_sum, hcol, ← sum_mul, hsum0]; ring
    have h3 : ∑ a : κ, c ^ 2 * (4 * (μ : ℝ)) = 4 * μ * v * c ^ 2 := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← hv]; ring
    rw [h1, h2, h3]; ring
  rw [hexp]
  have hθ' : (2 * Real.sqrt ((μ : ℝ) ^ 2 - μ + 1) - 2 * μ + 2) * ∑ a, z0 a ^ 2 ≤
      37 / 34 * ∑ a, z0 a ^ 2 := mul_le_mul_of_nonneg_right hθ hnn
  rw [hn0] at hq hθ'
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have : s ^ 2 = v * v * c ^ 2 := by rw [← hcv]; ring
  rw [this]
  nlinarith [mul_nonneg hvpos.le hc2]

/-! ## Local structure at a vertex `i` -/

/-- Out-neighbours of `i`. -/
noncomputable def Ov (T : κ → κ → ℕ) (i : κ) : Finset κ := univ.filter fun l => T i l = 1
/-- In-neighbours of `i`. -/
noncomputable def Iv (T : κ → κ → ℕ) (i : κ) : Finset κ := univ.filter fun l => T l i = 1
/-- Adjacency of `G_i`. -/
def adjG (T : κ → κ → ℕ) (i a b : κ) : Prop := a ∈ Rn T i ∧ b ∈ Rn T i ∧ T a b + T b a = 1

lemma sum_Ov (hG : AllYGraph μ T) (i : κ) (f : κ → ℕ) : ∑ l ∈ Ov T i, f l = ∑ l, T i l * f l := by
  rw [Ov, sum_filter]
  exact sum_congr rfl fun l _ => by rcases T01 hG i l with h | h <;> simp [h]

lemma sum_Iv (hG : AllYGraph μ T) (i : κ) (f : κ → ℕ) : ∑ l ∈ Iv T i, f l = ∑ l, T l i * f l := by
  rw [Iv, sum_filter]
  exact sum_congr rfl fun l _ => by rcases T01 hG l i with h | h <;> simp [h]

lemma card_Ov (hG : AllYGraph μ T) (i : κ) : #(Ov T i) = 2 * μ := by
  rw [card_eq_sum_ones, sum_Ov hG, ← hG.out i]; simp

lemma card_Iv (hG : AllYGraph μ T) (i : κ) : #(Iv T i) = 2 * μ := by
  rw [card_eq_sum_ones, sum_Iv hG, ← hG.inn i]; simp

/-- `|O_r ∩ O_i| = μ` for `r ∈ R_i`. -/
lemma sumO_R (hG : AllYGraph μ T) {i r : κ} (hr : r ∈ Rn T i) : ∑ l ∈ Ov T i, T r l = μ := by
  obtain ⟨hri, h0⟩ := comp_mem_Rn.mp hr
  have e := hG.gram r i hri
  rw [if_neg (show ¬ (T r i + T i r = 1) by omega)] at e
  rw [sum_Ov hG, ← e]
  exact sum_congr rfl fun l _ => mul_comm _ _

/-- `|I_r ∩ I_i| = μ` for `r ∈ R_i`. -/
lemma sumI_R (hG : AllYGraph μ T) {i r : κ} (hr : r ∈ Rn T i) : ∑ l ∈ Iv T i, T l r = μ := by
  obtain ⟨hri, h0⟩ := comp_mem_Rn.mp hr
  have e := hG.cogram r i hri
  rw [if_neg (show ¬ (T r i + T i r = 1) by omega)] at e
  rw [sum_Iv hG, ← e]
  exact sum_congr rfl fun l _ => mul_comm _ _

/-- Lemma `l:local`(c): `o ∈ O_i` has one out-neighbour in `O_i`. -/
lemma sumO_O (hG : AllYGraph μ T) {i o : κ} (ho : o ∈ Ov T i) : ∑ l ∈ Ov T i, T o l = 1 := by
  have h1 : T i o = 1 := (mem_filter.mp ho).2
  have hoi : o ≠ i := by rintro rfl; rw [hG.diag] at h1; omega
  have := hG.asym i o
  have e := hG.gram o i hoi
  rw [if_pos (show T o i + T i o = 1 by omega)] at e
  rw [sum_Ov hG, ← e]
  exact sum_congr rfl fun l _ => mul_comm _ _

/-- Lemma `l:local`(c): `j ∈ I_i` has one in-neighbour in `I_i`. -/
lemma sumI_I (hG : AllYGraph μ T) {i j : κ} (hj : j ∈ Iv T i) : ∑ l ∈ Iv T i, T l j = 1 := by
  have h1 : T j i = 1 := (mem_filter.mp hj).2
  have hji : j ≠ i := by rintro rfl; rw [hG.diag] at h1; omega
  have := hG.asym i j
  have e := hG.cogram j i hji
  rw [if_pos (show T j i + T i j = 1 by omega)] at e
  rw [sum_Iv hG, ← e]
  exact sum_congr rfl fun l _ => mul_comm _ _

lemma disj_RO (i : κ) : Disjoint (Rn T i) (Ov T i) := by
  rw [disjoint_left]; intro l h1 h2
  have := (comp_mem_Rn.mp h1).2; have := (mem_filter.mp h2).2; omega

lemma disj_RI (i : κ) : Disjoint (Rn T i) (Iv T i) := by
  rw [disjoint_left]; intro l h1 h2
  have := (comp_mem_Rn.mp h1).2; have := (mem_filter.mp h2).2; omega

lemma disj_OI (hG : AllYGraph μ T) (i : κ) : Disjoint (Ov T i) (Iv T i) := by
  rw [disjoint_left]; intro l h1 h2
  have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; have := hG.asym i l; omega

lemma mem_cover (hG : AllYGraph μ T) {i l : κ} (hl : l ≠ i) :
    l ∈ Rn T i ∨ l ∈ Ov T i ∨ l ∈ Iv T i := by
  simp only [comp_mem_Rn, Ov, Iv, mem_filter, mem_univ, true_and]
  have := hG.asym i l; have := T01 hG i l; have := T01 hG l i
  by_cases h0 : T i l + T l i = 0
  · exact Or.inl ⟨hl, h0⟩
  · right; omega

lemma not_mem_O_self (hG : AllYGraph μ T) (i : κ) : i ∉ Ov T i := by
  simp [Ov, hG.diag]

lemma not_mem_I_self (hG : AllYGraph μ T) (i : κ) : i ∉ Iv T i := by
  simp [Iv, hG.diag]

/-- `∑_{l ∈ R ∪ O ∪ I} f = ∑_R f + ∑_O f + ∑_I f`. -/
lemma sum_ROI (hG : AllYGraph μ T) (i : κ) (f : κ → ℕ) :
    ∑ l ∈ Rn T i ∪ Ov T i ∪ Iv T i, f l =
      ∑ l ∈ Rn T i, f l + ∑ l ∈ Ov T i, f l + ∑ l ∈ Iv T i, f l := by
  rw [sum_union (disjoint_union_left.mpr ⟨disj_RI i, disj_OI hG i⟩), sum_union (disj_RO i)]

/-- `∑_l f l = f i + ∑_R f + ∑_O f + ∑_I f`. -/
lemma sum_split4 (hG : AllYGraph μ T) (i : κ) (f : κ → ℕ) :
    ∑ l, f l = f i + (∑ l ∈ Rn T i, f l + ∑ l ∈ Ov T i, f l + ∑ l ∈ Iv T i, f l) := by
  have hu : (univ : Finset κ) = insert i (Rn T i ∪ Ov T i ∪ Iv T i) := by
    ext l
    simp only [mem_univ, mem_insert, true_iff]
    by_cases h : l = i
    · exact Or.inl h
    · right
      rcases mem_cover hG h with h' | h' | h' <;> simp [h']
  have hn : i ∉ Rn T i ∪ Ov T i ∪ Iv T i := by
    simp only [mem_union, not_or]
    exact ⟨⟨comp_not_self i, not_mem_O_self hG i⟩, not_mem_I_self hG i⟩
  rw [hu, sum_insert hn, sum_ROI hG]

omit [Fintype κ] in
lemma card_filter_le_sum (s : Finset κ) (f : κ → ℕ) (hf : ∀ l, f l ≤ 1) :
    #(s.filter fun l => f l = 1) = ∑ l ∈ s, f l := by
  rw [card_eq_sum_ones, sum_filter]
  exact sum_congr rfl fun l _ => by have := hf l; split_ifs <;> omega

lemma adjG_filter (i r : κ) (hr : r ∈ Rn T i) :
    (Rn T i).filter (adjG T i r) = (Rn T i).filter fun l => T r l + T l r = 1 := by
  ext l; simp only [mem_filter, adjG]; tauto

/-- `deg_{G_i}(r) = ∑_{l ∈ R} S_{rl}`. -/
lemma deg_eq (hG : AllYGraph μ T) {i r : κ} (hr : r ∈ Rn T i) :
    #((Rn T i).filter (adjG T i r)) = ∑ l ∈ Rn T i, (T r l + T l r) := by
  rw [adjG_filter i r hr, card_filter_le_sum _ (fun l => T r l + T l r)]
  intro l; have := hG.asym r l; omega

/-- Lemma `l:local`(d): `deg_{G_i}(r) ≤ 2μ`. -/
lemma deg_le (hG : AllYGraph μ T) (i r : κ) : #((Rn T i).filter (adjG T i r)) ≤ 2 * μ := by
  by_cases hr : r ∈ Rn T i
  · rw [deg_eq hG hr]
    have htot := sum_split4 hG i (fun l => T r l + T l r)
    simp only [sum_add_distrib, hG.out, hG.inn] at htot
    have h1 := sumO_R hG hr
    have h2 := sumI_R hG hr
    rw [sum_add_distrib]
    have := (comp_mem_Rn.mp hr).2
    omega
  · have : (Rn T i).filter (adjG T i r) = ∅ :=
      filter_eq_empty_iff.mpr fun l _ h => hr h.1
    rw [this]; simp

/-! ## Two forbidden configurations (Lemma `l:spec`(b)) -/

/-- `e(U, V) = ∑_{a ∈ U, b ∈ V} S_ab` over `ℕ`. -/
def eN (T : κ → κ → ℕ) (U V : Finset κ) : ℕ := ∑ a ∈ U, ∑ b ∈ V, (T a b + T b a)

lemma two_sets_N (hG : AllYGraph μ T) (hμ : 9 ≤ μ) (X Y : Finset κ) (hXY : Disjoint X Y)
    (hc : #X = #Y) : 34 * (eN T X X + eN T Y Y) ≤ 68 * eN T X Y + 74 * #X := by
  have h := two_sets hG X Y hXY hc
  have hθ := theta_le hμ
  have e : ∀ U V : Finset κ, ∑ a ∈ U, ∑ b ∈ V, ((T a b : ℝ) + T b a) = (eN T U V : ℝ) := by
    intro U V; simp [eN]
  rw [e, e, e] at h
  have hX : (0 : ℝ) ≤ #X := by positivity
  have : (34 : ℝ) * (eN T X X + eN T Y Y) ≤ 68 * eN T X Y + 74 * #X := by nlinarith
  exact_mod_cast this

lemma S_ne (hG : AllYGraph μ T) {a b : κ} (h : T a b + T b a = 1) : a ≠ b := by
  rintro rfl; rw [hG.diag] at h; omega

/-- No two disjoint paths with three vertices and no edge between them. -/
theorem noP3_T (hG : AllYGraph μ T) (hμ : 9 ≤ μ) (x1 x2 x3 y1 y2 y3 : κ)
    (h12 : T x1 x2 + T x2 x1 = 1) (h23 : T x2 x3 + T x3 x2 = 1)
    (g12 : T y1 y2 + T y2 y1 = 1) (g23 : T y2 y3 + T y3 y2 = 1) (h13 : x1 ≠ x3) (g13 : y1 ≠ y3)
    (hc : ∀ x ∈ ({x1, x2, x3} : Finset κ), ∀ y ∈ ({y1, y2, y3} : Finset κ),
      x ≠ y ∧ T x y + T y x = 0) : False := by
  have a12 := S_ne hG h12; have a23 := S_ne hG h23
  have b12 := S_ne hG g12; have b23 := S_ne hG g23
  have hd : Disjoint ({x1, x2, x3} : Finset κ) {y1, y2, y3} :=
    disjoint_left.mpr fun x hx hy => (hc x hx x hy).1 rfl
  have hX : #({x1, x2, x3} : Finset κ) = 3 := by
    rw [card_insert_of_notMem (by simp [a12, h13]), card_insert_of_notMem (by simp [a23]),
      card_singleton]
  have hY : #({y1, y2, y3} : Finset κ) = 3 := by
    rw [card_insert_of_notMem (by simp [b12, g13]), card_insert_of_notMem (by simp [b23]),
      card_singleton]
  have h := two_sets_N hG hμ _ _ hd (hX.trans hY.symm)
  have hXY : eN T {x1, x2, x3} {y1, y2, y3} = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun y hy => (hc x hx y hy).2
  have hXX : 4 ≤ eN T {x1, x2, x3} {x1, x2, x3} := by
    have n1 : x1 ∉ ({x2, x3} : Finset κ) := by simp [a12, h13]
    have n2 : x2 ∉ ({x3} : Finset κ) := by simp [a23]
    simp only [eN]
    rw [sum_insert n1, sum_insert n2, sum_singleton]
    simp only [sum_insert n1, sum_insert n2, sum_singleton]
    omega
  have hYY : 4 ≤ eN T {y1, y2, y3} {y1, y2, y3} := by
    have n1 : y1 ∉ ({y2, y3} : Finset κ) := by simp [b12, g13]
    have n2 : y2 ∉ ({y3} : Finset κ) := by simp [b23]
    simp only [eN]
    rw [sum_insert n1, sum_insert n2, sum_singleton]
    simp only [sum_insert n1, sum_insert n2, sum_singleton]
    omega
  rw [hXY, hX] at h
  omega

/-- No induced double star `S(3,3)` (as used in Lemma `l:degone`). -/
theorem noS33_T (hG : AllYGraph μ T) (hμ : 9 ≤ μ) (r r' l1 l2 l3 k1 k2 k3 : κ)
    (hrr : T r r' + T r' r = 1) (hl1 : T r l1 + T l1 r = 1) (hl2 : T r l2 + T l2 r = 1)
    (hl3 : T r l3 + T l3 r = 1) (hk1 : T r' k1 + T k1 r' = 1) (hk2 : T r' k2 + T k2 r' = 1)
    (hk3 : T r' k3 + T k3 r' = 1) (d12 : l1 ≠ l2) (d13 : l1 ≠ l3) (d23 : l2 ≠ l3)
    (e12 : k1 ≠ k2) (e13 : k1 ≠ k3) (e23 : k2 ≠ k3)
    (hc : ∀ x ∈ ({r, l1, l2, l3} : Finset κ), ∀ y ∈ ({r', k1, k2, k3} : Finset κ),
      x ≠ y ∧ ((x = r ∧ y = r') ∨ T x y + T y x = 0)) : False := by
  have a1 := S_ne hG hl1; have a2 := S_ne hG hl2; have a3 := S_ne hG hl3
  have b1 := S_ne hG hk1; have b2 := S_ne hG hk2; have b3 := S_ne hG hk3
  have hd : Disjoint ({r, l1, l2, l3} : Finset κ) {r', k1, k2, k3} :=
    disjoint_left.mpr fun x hx hy => (hc x hx x hy).1 rfl
  have nX : r ∉ ({l1, l2, l3} : Finset κ) := by simp [a1, a2, a3]
  have nX1 : l1 ∉ ({l2, l3} : Finset κ) := by simp [d12, d13]
  have nX2 : l2 ∉ ({l3} : Finset κ) := by simp [d23]
  have nY : r' ∉ ({k1, k2, k3} : Finset κ) := by simp [b1, b2, b3]
  have nY1 : k1 ∉ ({k2, k3} : Finset κ) := by simp [e12, e13]
  have nY2 : k2 ∉ ({k3} : Finset κ) := by simp [e23]
  have hX : #({r, l1, l2, l3} : Finset κ) = 4 := by
    rw [card_insert_of_notMem nX, card_insert_of_notMem nX1, card_insert_of_notMem nX2,
      card_singleton]
  have hY : #({r', k1, k2, k3} : Finset κ) = 4 := by
    rw [card_insert_of_notMem nY, card_insert_of_notMem nY1, card_insert_of_notMem nY2,
      card_singleton]
  have h := two_sets_N hG hμ _ _ hd (hX.trans hY.symm)
  have hXY : eN T {r, l1, l2, l3} {r', k1, k2, k3} ≤ 1 := by
    have hle : ∀ x ∈ ({r, l1, l2, l3} : Finset κ), ∀ y ∈ ({r', k1, k2, k3} : Finset κ),
        T x y + T y x ≤ if x = r ∧ y = r' then 1 else 0 := fun x hx y hy => by
      rcases (hc x hx y hy).2 with ⟨rfl, rfl⟩ | h0
      · simp [hrr]
      · omega
    calc eN T {r, l1, l2, l3} {r', k1, k2, k3}
        ≤ ∑ x ∈ ({r, l1, l2, l3} : Finset κ), ∑ y ∈ ({r', k1, k2, k3} : Finset κ),
            if x = r ∧ y = r' then 1 else 0 :=
          sum_le_sum fun x hx => sum_le_sum fun y hy => hle x hx y hy
      _ ≤ 1 := by
          rw [sum_insert nX, sum_insert nX1, sum_insert nX2, sum_singleton]
          simp only [sum_insert nY, sum_insert nY1, sum_insert nY2, sum_singleton]
          simp [a1.symm, a2.symm, a3.symm, b1.symm, b2.symm, b3.symm]
  have hXX : 6 ≤ eN T {r, l1, l2, l3} {r, l1, l2, l3} := by
    simp only [eN]
    rw [sum_insert nX, sum_insert nX1, sum_insert nX2, sum_singleton]
    simp only [sum_insert nX, sum_insert nX1, sum_insert nX2, sum_singleton]
    omega
  have hYY : 6 ≤ eN T {r', k1, k2, k3} {r', k1, k2, k3} := by
    simp only [eN]
    rw [sum_insert nY, sum_insert nY1, sum_insert nY2, sum_singleton]
    simp only [sum_insert nY, sum_insert nY1, sum_insert nY2, sum_singleton]
    omega
  rw [hX] at h
  omega

/-! ## The clique lemma (Lemma `l:clique`) -/

/-- Indicator of a finset, over `ℝ`. -/
noncomputable def ind (U : Finset κ) (a : κ) : ℝ := if a ∈ U then 1 else 0

omit [Fintype κ] in
lemma ind_mul_ind (U V : Finset κ) (a b : κ) (f : ℝ) :
    ind U a * ind V b * f = (if a ∈ U then (1 : ℝ) else 0) * (if b ∈ V then 1 else 0) * f := rfl

lemma sum_ind (U : Finset κ) : ∑ a, ind U a = #U := by
  simp [ind]

/-- Expansion of `zᵀ f z` for `z = c₁ 1_{U₁} + c₂ 1_{U₂} + c₃ 1_{U₃}`. -/
lemma quad3 (U1 U2 U3 : Finset κ) (c1 c2 c3 : ℝ) (f : κ → κ → ℝ) :
    ∑ a, ∑ b, (c1 * ind U1 a + c2 * ind U2 a + c3 * ind U3 a) *
      (c1 * ind U1 b + c2 * ind U2 b + c3 * ind U3 b) * f a b =
    c1 * c1 * ∑ a ∈ U1, ∑ b ∈ U1, f a b + c1 * c2 * ∑ a ∈ U1, ∑ b ∈ U2, f a b +
    c1 * c3 * ∑ a ∈ U1, ∑ b ∈ U3, f a b + c2 * c1 * ∑ a ∈ U2, ∑ b ∈ U1, f a b +
    c2 * c2 * ∑ a ∈ U2, ∑ b ∈ U2, f a b + c2 * c3 * ∑ a ∈ U2, ∑ b ∈ U3, f a b +
    c3 * c1 * ∑ a ∈ U3, ∑ b ∈ U1, f a b + c3 * c2 * ∑ a ∈ U3, ∑ b ∈ U2, f a b +
    c3 * c3 * ∑ a ∈ U3, ∑ b ∈ U3, f a b := by
  rw [← ind_sum U1 U1 f, ← ind_sum U1 U2 f, ← ind_sum U1 U3 f, ← ind_sum U2 U1 f,
    ← ind_sum U2 U2 f, ← ind_sum U2 U3 f, ← ind_sum U3 U1 f, ← ind_sum U3 U2 f,
    ← ind_sum U3 U3 f]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  unfold ind
  ring

lemma sum3 (U1 U2 U3 : Finset κ) (c1 c2 c3 : ℝ) :
    ∑ a, (c1 * ind U1 a + c2 * ind U2 a + c3 * ind U3 a) = c1 * #U1 + c2 * #U2 + c3 * #U3 := by
  simp only [sum_add_distrib, ← mul_sum, sum_ind]

lemma sumsq3 (U1 U2 U3 : Finset κ) (h12 : Disjoint U1 U2) (h13 : Disjoint U1 U3)
    (h23 : Disjoint U2 U3) (c1 c2 c3 : ℝ) :
    ∑ a, (c1 * ind U1 a + c2 * ind U2 a + c3 * ind U3 a) ^ 2 =
      c1 ^ 2 * #U1 + c2 ^ 2 * #U2 + c3 ^ 2 * #U3 := by
  have e : ∀ a, (c1 * ind U1 a + c2 * ind U2 a + c3 * ind U3 a) ^ 2 =
      c1 ^ 2 * ind U1 a + c2 ^ 2 * ind U2 a + c3 ^ 2 * ind U3 a := fun a => by
    unfold ind
    by_cases a1 : a ∈ U1
    · have : a ∉ U2 := disjoint_left.mp h12 a1
      have : a ∉ U3 := disjoint_left.mp h13 a1
      simp [*]
    · by_cases a2 : a ∈ U2
      · have : a ∉ U3 := disjoint_left.mp h23 a2
        simp [*]
      · by_cases a3 : a ∈ U3 <;> simp [*]
  simp only [e, sum_add_distrib, ← mul_sum, sum_ind]

/-- The polynomial inequality behind Lemma `l:clique`: `χ(-θ) > 0` at `θ = 71/34`. -/
lemma chi_pos {t u : ℝ} (ht : 3 ≤ t) (hu : 2 ≤ u) (hs : 12 ≤ t + u) :
    0 < t * u - (37 / 34) ^ 3 - (37 / 34) ^ 2 * t - (37 / 34) ^ 2 * u - (37 / 34) ^ 2 -
      37 / 34 * u := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)]

/-- **Lemma `l:clique`.** -/
theorem clique (hG : AllYGraph μ T) (hμ : 9 ≤ μ) (i : κ) (Z : Finset κ) (hZ : Z ⊆ Rn T i)
    (hind : ∀ a ∈ Z, ∀ b ∈ Z, ¬ adjG T i a b) (h11 : 11 ≤ #Z) (r : κ) (hr : r ∈ Rn T i)
    (hrZ : r ∉ Z) :
    #(Z.filter (adjG T i r)) ≤ 1 ∨ #Z ≤ #(Z.filter (adjG T i r)) + 1 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hd2, hdZ⟩ := hcon
  set B := Z.filter (adjG T i r) with hB
  set A := insert i (Z.filter fun b => ¬ adjG T i r b) with hA
  have hiZ : i ∉ Z := fun h => comp_not_self i (hZ h)
  have hri : r ≠ i := (comp_mem_Rn.mp hr).1
  have hcardA : #A + #B = #Z + 1 := by
    rw [hA, card_insert_of_notMem (fun h => hiZ (mem_filter.mp h).1), hB]
    have := card_filter_add_card_filter_not (s := Z) (adjG T i r)
    omega
  -- `S` vanishes on `K = A ∪ B = {i} ∪ Z`
  have hK : ∀ a, a = i ∨ a ∈ Z → ∀ b, b = i ∨ b ∈ Z → T a b + T b a = 0 := by
    intro a ha b hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rw [hG.diag]
    · exact (comp_mem_Rn.mp (hZ hb)).2
    · have := (comp_mem_Rn.mp (hZ ha)).2; omega
    · have h1 := hind a ha b hb
      rcases S01 hG a b with h | h
      · exact h
      · exact absurd ⟨hZ ha, hZ hb, h⟩ h1
  have hAK : ∀ a ∈ A, a = i ∨ a ∈ Z := fun a ha => by
    rcases mem_insert.mp ha with h | h
    · exact Or.inl h
    · exact Or.inr (mem_filter.mp h).1
  have hBK : ∀ a ∈ B, a = i ∨ a ∈ Z := fun a ha => Or.inr (mem_filter.mp ha).1
  have hrA : ∀ b ∈ A, T r b + T b r = 0 := fun b hb => by
    rcases mem_insert.mp hb with rfl | hb
    · have := (comp_mem_Rn.mp hr).2; omega
    · obtain ⟨hbZ, hnb⟩ := mem_filter.mp hb
      rcases S01 hG r b with h | h
      · exact h
      · exact absurd ⟨hr, hZ hbZ, h⟩ hnb
  have hrB : ∀ b ∈ B, T r b + T b r = 1 := fun b hb => (mem_filter.mp hb).2.2.2
  -- the test vector
  set t : ℝ := ((#A : ℕ) : ℝ) with ht
  set u : ℝ := ((#B : ℕ) : ℝ) with hu
  set α : ℝ := 37 / 34 with hα
  set x : ℝ := -t * (α + u)
  set Y : ℝ := (1 + α) * (α + u)
  set w : ℝ := -t * (1 + α)
  have d1 : Disjoint ({r} : Finset κ) A := by
    rw [disjoint_singleton_left]
    intro h
    rcases mem_insert.mp h with h | h
    · exact hri h
    · exact hrZ (mem_filter.mp h).1
  have d2 : Disjoint ({r} : Finset κ) B := by
    rw [disjoint_singleton_left]; exact fun h => hrZ (mem_filter.mp h).1
  have d3 : Disjoint A B := by
    rw [disjoint_left]
    intro a ha hb
    rcases mem_insert.mp ha with rfl | ha
    · exact hiZ (mem_filter.mp hb).1
    · exact (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hq := sform hG hμ (fun a => x * ind {r} a + Y * ind A a + w * ind B a)
  rw [quad3, sum3, sumsq3 _ _ _ d1 d2 d3] at hq
  set f : κ → κ → ℝ := fun a b => (T a b : ℝ) + T b a with hf
  have z0 : ∀ U V : Finset κ, (∀ a ∈ U, ∀ b ∈ V, T a b + T b a = 0) →
      ∑ a ∈ U, ∑ b ∈ V, f a b = 0 := fun U V h =>
    sum_eq_zero fun a ha => sum_eq_zero fun b hb => by
      have := h a ha b hb
      simp only [hf]
      have h1 : T a b = 0 := by omega
      have h2 : T b a = 0 := by omega
      rw [h1, h2]; simp
  have hrr : ∑ a ∈ ({r} : Finset κ), ∑ b ∈ ({r} : Finset κ), f a b = 0 := by
    simp [hf, hG.diag]
  have hrA' : ∑ a ∈ ({r} : Finset κ), ∑ b ∈ A, f a b = 0 :=
    z0 _ _ fun a ha b hb => by rw [mem_singleton.mp ha]; exact hrA b hb
  have hAr : ∑ a ∈ A, ∑ b ∈ ({r} : Finset κ), f a b = 0 :=
    z0 _ _ fun a ha b hb => by rw [mem_singleton.mp hb]; have := hrA a ha; omega
  have hAA := z0 A A fun a ha b hb => hK a (hAK a ha) b (hAK b hb)
  have hAB := z0 A B fun a ha b hb => hK a (hAK a ha) b (hBK b hb)
  have hBA := z0 B A fun a ha b hb => hK a (hBK a ha) b (hAK b hb)
  have hBB := z0 B B fun a ha b hb => hK a (hBK a ha) b (hBK b hb)
  have hrB' : ∑ a ∈ ({r} : Finset κ), ∑ b ∈ B, f a b = u := by
    rw [sum_singleton, hu, card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun b hb => ?_
    have := hrB b hb
    simp only [hf]; push_cast; exact_mod_cast this
  have hBr : ∑ a ∈ B, ∑ b ∈ ({r} : Finset κ), f a b = u := by
    rw [← hrB']
    simp only [sum_singleton, hf]
    exact sum_congr rfl fun b _ => by ring
  rw [hrr, hrA', hAr, hAA, hAB, hBA, hBB, hrB', hBr, card_singleton] at hq
  -- `t ≥ 3`, `u ≥ 2`, `t + u ≥ 12`
  have ht3 : (3 : ℝ) ≤ t := by rw [ht]; exact_mod_cast (by omega : 3 ≤ #A)
  have hu2 : (2 : ℝ) ≤ u := by rw [hu]; exact_mod_cast hd2
  have hs : (12 : ℝ) ≤ t + u := by rw [ht, hu]; exact_mod_cast (by omega : 12 ≤ #A + #B)
  have hchi := chi_pos ht3 hu2 hs
  have key : x * w * u + w * x * u - (x * 1 + Y * t + w * u) ^ 2 -
      α * (x ^ 2 * 1 + Y ^ 2 * t + w ^ 2 * u) =
      t * (α + 1) * (α + u) * (t * u - α ^ 3 - α ^ 2 * t - α ^ 2 * u - α ^ 2 - α * u) := by
    simp only [x, Y, w]; ring
  have hpos : 0 < t * (α + 1) * (α + u) *
      (t * u - α ^ 3 - α ^ 2 * t - α ^ 2 * u - α ^ 2 - α * u) := by
    have : 0 < α := by rw [hα]; norm_num
    apply mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    rw [hα]; exact hchi
  rw [← ht, ← hu, Nat.cast_one, ← hα] at hq
  simp only [mul_zero, add_zero, zero_add] at hq
  linarith

/-! ## Odd closed walks in `G_i` are long (Lemma `l:local`(a), (b)) -/

/-- `h_r(o) = ±1` according as `r → o` or not. -/
def hv (T : κ → κ → ℕ) (r o : κ) : ℤ := 2 * (T r o : ℤ) - 1

/-- Adjacent `r, r'` in `G_i`: `|X_r ∩ X_{r'}| ≤ 1` and `|X_r| = |X_{r'}| = μ`, so `h_r ≈ -h_{r'}`. -/
lemma drift_step (hG : AllYGraph μ T) {i a b : κ} (hab : adjG T i a b) :
    ∑ o ∈ Ov T i, |hv T a o + hv T b o| ≤ 4 := by
  obtain ⟨ha, hb, h1⟩ := hab
  have hne := S_ne hG h1
  have e : ∀ o, |hv T a o + hv T b o| =
      2 - 2 * (T a o : ℤ) - 2 * (T b o : ℤ) + 4 * ((T a o * T b o : ℕ) : ℤ) := fun o => by
    unfold hv
    rcases T01 hG a o with h | h <;> rcases T01 hG b o with h' | h' <;> simp [h, h']
  have hab : ∑ o ∈ Ov T i, T a o * T b o ≤ 1 := by
    have := hG.gram a b hne
    rw [if_pos h1] at this
    rw [← this]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  have hsa := sumO_R hG ha
  have hsb := sumO_R hG hb
  have hc := card_Ov hG i
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  have c1 : ∑ o ∈ Ov T i, (T a o : ℤ) = μ := by exact_mod_cast hsa
  have c2 : ∑ o ∈ Ov T i, (T b o : ℤ) = μ := by exact_mod_cast hsb
  have c3 : ∑ o ∈ Ov T i, ((T a o * T b o : ℕ) : ℤ) ≤ 1 := by exact_mod_cast hab
  rw [c1, c2, hc]
  push_cast
  linarith

lemma abs_hv (r o : κ) (hG : AllYGraph μ T) : |hv T r o| = 1 := by
  unfold hv; rcases T01 hG r o with h | h <;> simp [h]

/-- An odd closed walk in `G_i` has length at least `μ`. -/
theorem oddlong (hG : AllYGraph μ T) (i : κ) (ℓ : ℕ) (w : ℕ → κ)
    (hw : Deg.CW (adjG T i) ℓ w) (hodd : Odd ℓ) : μ ≤ ℓ := by
  have key : ∀ k ≤ ℓ,
      ∑ o ∈ Ov T i, |hv T (w k) o - (-1) ^ k * hv T (w 0) o| ≤ 4 * k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hs := drift_step hG (hw.2 k (by omega))
      have : ∀ o, |hv T (w (k + 1)) o - (-1) ^ (k + 1) * hv T (w 0) o| ≤
          |hv T (w k) o + hv T (w (k + 1)) o| + |hv T (w k) o - (-1) ^ k * hv T (w 0) o| :=
        fun o => by
          rw [pow_succ]
          have := abs_sub (hv T (w k) o + hv T (w (k + 1)) o)
            (hv T (w k) o - (-1) ^ k * hv T (w 0) o)
          calc _ = |(hv T (w k) o + hv T (w (k + 1)) o) -
                (hv T (w k) o - (-1) ^ k * hv T (w 0) o)| := by ring_nf
            _ ≤ _ := this
      calc _ ≤ ∑ o ∈ Ov T i, (|hv T (w k) o + hv T (w (k + 1)) o| +
            |hv T (w k) o - (-1) ^ k * hv T (w 0) o|) := sum_le_sum fun o _ => this o
        _ ≤ 4 + 4 * (k : ℤ) := by rw [sum_add_distrib]; exact add_le_add hs ih'
        _ = 4 * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
  have h := key ℓ le_rfl
  rw [hw.1, hodd.neg_one_pow] at h
  have e : ∀ o, |hv T (w 0) o - (-1) * hv T (w 0) o| = 2 := fun o => by
    have := abs_hv (w 0) o hG
    rw [show hv T (w 0) o - (-1) * hv T (w 0) o = 2 * hv T (w 0) o by ring, abs_mul, this]
    norm_num
  simp only [e, sum_const, card_Ov hG i, nsmul_eq_mul] at h
  push_cast at h
  omega

/-! ## Edge count of `G_i` and inequality (C) (Lemma `l:local`(e)) -/

/-- `p_j = (T²)_{ij} = |O_i ∩ I_j|`. -/
noncomputable def pv (T : κ → κ → ℕ) (i j : κ) : ℕ := ∑ o ∈ Ov T i, T o j

lemma pv_self (hG : AllYGraph μ T) (i : κ) : pv T i i = 0 :=
  sum_eq_zero fun o ho => by
    have := (mem_filter.mp ho).2; have := hG.asym i o; omega

lemma sum_pv (hG : AllYGraph μ T) (i : κ) : ∑ j, pv T i j = 2 * μ * (2 * μ) := by
  unfold pv; rw [sum_comm]; simp [hG.out, card_Ov hG i]

lemma sumO_pv (hG : AllYGraph μ T) (i : κ) : ∑ j ∈ Ov T i, pv T i j = 2 * μ := by
  unfold pv; rw [sum_comm, sum_congr rfl fun o ho => sumO_O hG ho]; simp [card_Ov hG i]

/-- `TTᵀ = μ I + μ J - (μ - 1) S`, as an identity in `ℕ`. -/
lemma gram_nat (hG : AllYGraph μ T) (a b : κ) :
    ∑ l, T a l * T b l + (μ - 1) * (T a b + T b a) = μ + if a = b then μ else 0 := by
  by_cases hab : a = b
  · subst hab
    have : ∑ l, T a l * T a l = 2 * μ := by
      rw [← hG.out a]; exact sum_congr rfl fun l _ => by rcases T01 hG a l with h | h <;> simp [h]
    rw [this, hG.diag]; simp; ring
  · rw [hG.gram a b hab, if_neg hab]
    have := hG.card
    rcases S01 hG a b with h | h <;> simp only [h] <;> simp; omega

lemma sumsq_pv (hG : AllYGraph μ T) (i : κ) :
    ∑ j, pv T i j ^ 2 + (μ - 1) * (4 * μ) = μ * (2 * μ) * (2 * μ) + μ * (2 * μ) := by
  have e1 : ∑ j, pv T i j ^ 2 = ∑ a ∈ Ov T i, ∑ b ∈ Ov T i, ∑ l, T a l * T b l := by
    unfold pv
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
  have e2 : ∑ a ∈ Ov T i, ∑ b ∈ Ov T i, (T a b + T b a) = 4 * μ := by
    simp only [sum_add_distrib]
    rw [sum_congr rfl fun o ho => sumO_O hG ho]
    rw [sum_comm, sum_congr rfl fun o ho => sumO_O hG ho]
    simp [card_Ov hG i]; ring
  rw [e1, ← e2, mul_sum]
  simp only [mul_sum, ← sum_add_distrib, gram_nat hG]
  simp only [sum_add_distrib, sum_const, card_Ov hG i, smul_eq_mul, sum_ite_eq]
  rw [sum_congr rfl fun a ha => (if_pos ha : (if a ∈ Ov T i then μ else 0) = μ)]
  simp [card_Ov hG i]; ring

/-- Lemma `l:local`(e), first part: `2 |E(G_i)| = 2c - 8μ`, `c = ∑_{j ∈ I} p_j`. -/
lemma edge_count (hG : AllYGraph μ T) (i : κ) :
    ∑ r ∈ Rn T i, #((Rn T i).filter (adjG T i r)) + 8 * μ =
      2 * ∑ j ∈ Iv T i, pv T i j := by
  -- degree formula
  have hdeg : ∀ r ∈ Rn T i, #((Rn T i).filter (adjG T i r)) + pv T i r +
      ∑ l ∈ Iv T i, T r l = 2 * μ := fun r hr => by
    rw [deg_eq hG hr]
    have htot := sum_split4 hG i (fun l => T r l + T l r)
    simp only [sum_add_distrib, hG.out, hG.inn] at htot
    have h1 := sumO_R hG hr
    have h2 := sumI_R hG hr
    have := (comp_mem_Rn.mp hr).2
    unfold pv
    rw [sum_add_distrib]
    omega
  have hsum := sum_congr rfl hdeg
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at hsum
  -- `∑_R p`
  have hp := sum_split4 hG i (pv T i)
  rw [sum_pv hG, pv_self hG, sumO_pv hG] at hp
  -- `∑_R ∑_I T r l`
  have hq : ∑ r ∈ Rn T i, ∑ l ∈ Iv T i, T r l + ∑ j ∈ Iv T i, pv T i j + 2 * μ =
      2 * μ * (2 * μ) := by
    rw [sum_comm]
    have : ∀ l ∈ Iv T i, ∑ r ∈ Rn T i, T r l + pv T i l + 1 = 2 * μ := fun l hl => by
      have htot := sum_split4 hG i (fun r => T r l)
      rw [hG.inn l] at htot
      have h1 := sumI_I hG hl
      have := (mem_filter.mp hl).2; have := hG.asym i l
      unfold pv
      omega
    have := sum_congr rfl this
    simp only [sum_add_distrib, sum_const, smul_eq_mul, card_Iv hG i] at this
    linarith
  have hc := comp_card hG i
  have h6 : #(Rn T i) * (2 * μ) + 12 * μ = 2 * (2 * μ * (2 * μ)) := by
    calc #(Rn T i) * (2 * μ) + 12 * μ = (#(Rn T i) + 6) * (2 * μ) := by ring
      _ = 2 * (2 * μ * (2 * μ)) := by rw [hc]; ring
  omega

/-- The polynomial inequality at the end of Lemma `l:degone`. -/
lemma C_poly {m e : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e) :
    let μ := m + 9
    0 < (4 * μ - 6) * (4 * μ ^ 2 - 12 * μ + e) ^ 2 + 2 * μ * (10 * μ - e) ^ 2 -
      2 * μ * (4 * μ - 6) * (4 * μ ^ 3 - 2 * μ ^ 2 + 2 * μ) := by
  intro μ
  have : (4 * μ - 6) * (4 * μ ^ 2 - 12 * μ + e) ^ 2 + 2 * μ * (10 * μ - e) ^ 2 -
      2 * μ * (4 * μ - 6) * (4 * μ ^ 3 - 2 * μ ^ 2 + 2 * μ) =
      48600 + 9720 * e + 48 * e ^ 2 + 140400 * m + 4608 * m * e + 6 * m * e ^ 2 +
        65688 * m ^ 2 + 680 * m ^ 2 * e + 12256 * m ^ 3 + 32 * m ^ 3 * e + 1024 * m ^ 4 +
        32 * m ^ 5 := by
    simp only [μ]; ring
  rw [this]; positivity

/-- **Dense case of Lemma `l:degone`**: `|E(G_i)| ≥ 2μ(2μ - 8)` contradicts (C). -/
theorem dense (hG : AllYGraph μ T) (hμ : 9 ≤ μ) (i : κ)
    (h : 4 * μ * (2 * μ - 8) ≤ ∑ r ∈ Rn T i, #((Rn T i).filter (adjG T i r))) : False := by
  have hE := edge_count hG i
  have hsq := sumsq_pv hG i
  have hp := sum_split4 hG i (pv T i)
  rw [sum_pv hG, pv_self hG, sumO_pv hG] at hp
  have hp2 := sum_split4 hG i (fun j => pv T i j ^ 2)
  rw [pv_self hG] at hp2
  have hc := comp_card hG i
  -- Cauchy–Schwarz on `O`, `I`, `R`
  have cO := sq_sum_le_card_mul_sum_sq (s := Ov T i) (f := fun j => (pv T i j : ℝ))
  have cI := sq_sum_le_card_mul_sum_sq (s := Iv T i) (f := fun j => (pv T i j : ℝ))
  have cR := sq_sum_le_card_mul_sum_sq (s := Rn T i) (f := fun j => (pv T i j : ℝ))
  rw [card_Ov hG i] at cO
  rw [card_Iv hG i] at cI
  set c : ℝ := ∑ j ∈ Iv T i, (pv T i j : ℝ) with hcdef
  set D : ℝ := ∑ j ∈ Rn T i, (pv T i j : ℝ) with hD
  set PO : ℝ := ∑ j ∈ Ov T i, (pv T i j : ℝ) ^ 2
  set PI : ℝ := ∑ j ∈ Iv T i, (pv T i j : ℝ) ^ 2
  set PR : ℝ := ∑ j ∈ Rn T i, (pv T i j : ℝ) ^ 2
  have hO : ∑ j ∈ Ov T i, (pv T i j : ℝ) = 2 * μ := by exact_mod_cast sumO_pv hG i
  rw [hO] at cO
  have hμr : (9 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hRr : ((#(Rn T i) : ℕ) : ℝ) = 4 * μ - 6 := by
    have : ((#(Rn T i) : ℕ) : ℝ) + 6 = 4 * μ := by exact_mod_cast hc
    linarith
  rw [hRr] at cR
  have hsum : PO + PI + PR = 4 * μ ^ 3 - 2 * μ ^ 2 + 4 * μ := by
    have h1 : ((∑ j, pv T i j ^ 2 : ℕ) : ℝ) = PR + PO + PI := by
      rw [hp2]; push_cast; ring
    have h2 : ((∑ j, pv T i j ^ 2 : ℕ) : ℝ) + ((μ - 1 : ℕ) : ℝ) * (4 * μ) =
        μ * (2 * μ) * (2 * μ) + μ * (2 * μ) := by exact_mod_cast hsq
    have h3 : ((μ - 1 : ℕ) : ℝ) = μ - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [h1, h3] at h2
    linarith
  have hDc : D + c + 2 * μ = 2 * μ * (2 * μ) := by
    have : ((∑ j ∈ Rn T i, pv T i j + 2 * μ + ∑ j ∈ Iv T i, pv T i j : ℕ) : ℝ) =
        ((2 * μ * (2 * μ) : ℕ) : ℝ) := by rw [hp]; simp
    push_cast at this
    linarith
  have hEc : ((∑ r ∈ Rn T i, #((Rn T i).filter (adjG T i r)) : ℕ) : ℝ) + 8 * μ = 2 * c := by
    rw [hcdef, ← Nat.cast_sum]; exact_mod_cast hE
  have hdense : (4 * μ * (2 * μ - 8) : ℝ) ≤
      ((∑ r ∈ Rn T i, #((Rn T i).filter (adjG T i r)) : ℕ) : ℝ) := by
    have : ((4 * μ * (2 * μ - 8) : ℕ) : ℝ) ≤
        ((∑ r ∈ Rn T i, #((Rn T i).filter (adjG T i r)) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
    simpa using this
  -- `P_O ≥ 2μ`
  push_cast at cO cI
  have hPO : 2 * μ ≤ PO := by
    by_contra hlt
    push_neg at hlt
    have := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 2 * μ by linarith)
    nlinarith
  have hPIR : PI + PR ≤ 4 * μ ^ 3 - 2 * μ ^ 2 + 2 * μ := by linarith
  have h4 : (4 * μ - 6) * c ^ 2 + 2 * μ * D ^ 2 ≤
      2 * μ * (4 * μ - 6) * (4 * μ ^ 3 - 2 * μ ^ 2 + 2 * μ) := by
    have a1 : (4 * μ - 6) * c ^ 2 ≤ (4 * μ - 6) * (2 * μ * PI) :=
      mul_le_mul_of_nonneg_left cI (by linarith)
    have a2 : 2 * μ * D ^ 2 ≤ 2 * μ * ((4 * μ - 6) * PR) :=
      mul_le_mul_of_nonneg_left cR (by linarith)
    have a3 : 2 * μ * (4 * μ - 6) * (PI + PR) ≤
        2 * μ * (4 * μ - 6) * (4 * μ ^ 3 - 2 * μ ^ 2 + 2 * μ) :=
      mul_le_mul_of_nonneg_left hPIR (by nlinarith)
    nlinarith
  have hpoly := C_poly (m := (μ : ℝ) - 9) (e := 10 * μ - D) (by linarith) (by nlinarith)
  simp only [sub_add_cancel] at hpoly
  have hcD : c = 4 * μ ^ 2 - 12 * μ + (10 * μ - D) := by nlinarith
  rw [← hcD] at hpoly
  have : D = 10 * μ - (10 * μ - D) := by ring
  rw [show (10 : ℝ) * μ - (10 * μ - D) = D by ring] at hpoly
  linarith

/-! ## Assembly -/

lemma adjG_S (hG : AllYGraph μ T) {i a b : κ} (ha : a ∈ Rn T i) (hb : b ∈ Rn T i)
    (h : ¬ adjG T i a b) : T a b + T b a = 0 := by
  rcases S01 hG a b with h' | h'
  · exact h'
  · exact absurd ⟨ha, hb, h'⟩ h

/-- The hypotheses of the abstract Lemma `l:degone` hold for every `G_i`. -/
theorem hyp (hG : AllYGraph μ T) (hμ : 9 ≤ μ) (i : κ) : Deg.Hyp μ (Rn T i) (adjG T i) where
  hμ := hμ
  sub := fun _ _ h => ⟨h.1, h.2.1⟩
  symm := fun _ _ h => ⟨h.2.1, h.1, by rw [add_comm]; exact h.2.2⟩
  irrefl := fun a h => by have := h.2.2; rw [hG.diag] at this; omega
  card := comp_card hG i
  deg_le := deg_le hG i
  clique := fun Z hZ hind h11 r hr hrZ => clique hG hμ i Z hZ hind h11 r hr hrZ
  noP3 := by
    intro x1 x2 x3 y1 y2 y3 h12 h23 g12 g23 h13 g13 hc
    have hx : ∀ x ∈ ({x1, x2, x3} : Finset κ), x ∈ Rn T i := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [h12.1, h23.1, h23.2.1]
    have hy : ∀ y ∈ ({y1, y2, y3} : Finset κ), y ∈ Rn T i := by
      intro y hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      exacts [g12.1, g23.1, g23.2.1]
    exact noP3_T hG hμ x1 x2 x3 y1 y2 y3 h12.2.2 h23.2.2 g12.2.2 g23.2.2 h13 g13
      fun x hx' y hy' => ⟨(hc x hx' y hy').1, adjG_S hG (hx x hx') (hy y hy') (hc x hx' y hy').2⟩
  noS33 := by
    intro r r' l1 l2 l3 k1 k2 k3 hrr hl1 hl2 hl3 hk1 hk2 hk3 d12 d13 d23 e12 e13 e23 hc
    have hx : ∀ x ∈ ({r, l1, l2, l3} : Finset κ), x ∈ Rn T i := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hrr.1, hl1.2.1, hl2.2.1, hl3.2.1]
    have hy : ∀ y ∈ ({r', k1, k2, k3} : Finset κ), y ∈ Rn T i := by
      intro y hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      exacts [hrr.2.1, hk1.2.1, hk2.2.1, hk3.2.1]
    refine noS33_T hG hμ r r' l1 l2 l3 k1 k2 k3 hrr.2.2 hl1.2.2 hl2.2.2 hl3.2.2 hk1.2.2 hk2.2.2
      hk3.2.2 d12 d13 d23 e12 e13 e23 fun x hx' y hy' => ⟨(hc x hx' y hy').1, ?_⟩
    rcases (hc x hx' y hy').2 with h | h
    · exact Or.inl h
    · exact Or.inr (adjG_S hG (hx x hx') (hy y hy') h)
  oddlong := oddlong hG i
  dense := dense hG hμ i

end AllYGraph

/-- **Section `s:allY`** (Lemmas `l:spec`–`l:components`): for `μ ≥ 9` there is no oriented graph
as in `AllYGraph μ`. -/
theorem allYGraphExcluded (μ : ℕ) (hμ : 9 ≤ μ) : AllYGraphExcluded μ := by
  intro κ _ T hG
  refine AllYGraph.components hG hμ fun i r hr => ?_
  rw [← AllYGraph.adjG_filter i r hr]
  exact Deg.degone (AllYGraph.hyp hG hμ i) r

end Plane26.Three

namespace Plane26

/-- **Theorem 1.6.** Let `m ≥ 12`, `n = (m + 2)² + 3`, and let `p = n - m` be prime. A projective
plane of order `n` has no collineation `σ` of order `p` (`σ ^ p = 1`, `σ ≠ 1`) that fixes a subplane
of order `m` pointwise. -/
theorem Three.no_collineation {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}
    (pl : ProjectivePlane P L n) (σ : Collineation pl) (m p : ℕ) [Fact p.Prime] (hm : 12 ≤ m)
    (hn : n = (m + 2) ^ 2 + 3) (hp : p = n - m) (hσ : σ.toP ^ p = 1) (hσ1 : σ.toP ≠ 1)
    (S : Finset P) (T : Finset L) (hS : BandPlane.IsSubplane pl S T m)
    (hfix : ∀ x ∈ S, σ.toP x = x) : False :=
  Three.no_collineation_of Three.allYGraphExcluded pl σ m p hm hn hp hσ hσ1 S T hS hfix

end Plane26

#print axioms Plane26.Three.Deg.degone
#print axioms Plane26.Three.AllYGraph.components
#print axioms Plane26.Three.AllYGraph.sform
#print axioms Plane26.Three.AllYGraph.clique
#print axioms Plane26.Three.AllYGraph.dense
#print axioms Plane26.Three.allYGraphExcluded
#print axioms Plane26.Three.no_collineation
