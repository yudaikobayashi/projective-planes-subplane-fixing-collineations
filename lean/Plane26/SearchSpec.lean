import Mathlib
import Plane26.Search

/-!
# Correctness of the search

`no_sol_of_check : noSolution = true → ¬ ∃ A, IsSol A`.

1. Symmetry: among all matrices obtained from a solution by permuting rows and columns, take one
   whose rows, read in order, are lexicographically largest (`Key`). It is again a solution, its rows
   are strictly decreasing and its columns are lexicographically non-increasing (`exists_DL`;
   this is the "doubly lexical" normal form, proved here directly).
2. Completeness: the rows of such a matrix pass every test of the search, so the search would get
   through (`searchFrom_true`); hence `noSolution = false`.
-/

open Finset

namespace Plane26

/-! ## The matrix problem -/

/-- A `17 × 17` matrix of natural numbers with row and column sums `14` and
`A Aᵀ = Aᵀ A = 26 I + 10 J` (diagonal `36`, off-diagonal `10`). -/
def IsSol (A : Fin 17 → Fin 17 → ℕ) : Prop :=
  (∀ i, ∑ j, A i j = 14) ∧ (∀ j, ∑ i, A i j = 14) ∧
    (∀ i i', ∑ j, A i j * A i' j = if i = i' then 36 else 10) ∧
    (∀ j j', ∑ i, A i j * A i j' = if j = j' then 36 else 10)

lemma IsSol.perm {A : Fin 17 → Fin 17 → ℕ} (hA : IsSol A) (σ τ : Equiv.Perm (Fin 17)) :
    IsSol fun i j => A (σ i) (τ j) := by
  obtain ⟨h1, h2, h3, h4⟩ := hA
  refine ⟨fun i => ?_, fun j => ?_, fun i i' => ?_, fun j j' => ?_⟩
  · rw [Equiv.sum_comp τ (fun j => A (σ i) j)]; exact h1 _
  · rw [Equiv.sum_comp σ (fun i => A i (τ j))]; exact h2 _
  · rw [Equiv.sum_comp τ (fun j => A (σ i) j * A (σ i') j), h3]
    simp [σ.injective.eq_iff]
  · rw [Equiv.sum_comp σ (fun i => A i (τ j) * A i (τ j')), h4]
    simp [τ.injective.eq_iff]

/-! ## Lexicographic order and the normal form -/

/-- `u < v` lexicographically. -/
abbrev RLt {n : ℕ} (u v : Fin n → ℕ) : Prop := ∃ i, (∀ j < i, u j = v j) ∧ u i < v i

/-- Rows read in order, compared lexicographically. -/
def Key (B : Fin 17 → Fin 17 → ℕ) : Lex (Fin 17 → Lex (Fin 17 → ℕ)) := toLex fun i => toLex (B i)

lemma key_lt {B B' : Fin 17 → Fin 17 → ℕ} (i : Fin 17) (h1 : ∀ i' < i, B i' = B' i')
    (h2 : RLt (B i) (B' i)) : Key B < Key B' := by
  show Pi.Lex (· < ·) (· < ·) (fun i => toLex (B i)) (fun i => toLex (B' i))
  exact Exists.intro i ⟨fun j hj => congrArg toLex (h1 j hj), h2⟩

lemma rlt_of_toLex_lt {u v : Fin 17 → ℕ} (h : toLex u < toLex v) : RLt u v := h

/-- The doubly lexical normal form exists. -/
theorem exists_DL (A : Fin 17 → Fin 17 → ℕ) (hA : IsSol A) :
    ∃ B, IsSol B ∧ (∀ i i' : Fin 17, i < i' → RLt (B i') (B i)) ∧
      (∀ j j' : Fin 17, j < j' → ¬ RLt (fun i => B i j) (fun i => B i j')) := by
  let F : Equiv.Perm (Fin 17) × Equiv.Perm (Fin 17) → Fin 17 → Fin 17 → ℕ :=
    fun x i j => A (x.1 i) (x.2 j)
  obtain ⟨x, hmax⟩ := Finite.exists_max (fun x => Key (F x))
  refine ⟨F x, hA.perm _ _, ?_, ?_⟩
  · intro i i' hii
    rcases lt_trichotomy (toLex (F x i')) (toLex (F x i)) with h | h | h
    · exact h
    · exfalso
      have he : F x i' = F x i := h
      have h3 := (hA.perm x.1 x.2).2.2.1 i i'
      have h4 := (hA.perm x.1 x.2).2.2.1 i i
      rw [if_neg hii.ne] at h3
      rw [if_pos rfl] at h4
      simp only [F] at he h3 h4
      have : ∑ j, A (x.1 i) (x.2 j) * A (x.1 i') (x.2 j)
          = ∑ j, A (x.1 i) (x.2 j) * A (x.1 i) (x.2 j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show A (x.1 i') (x.2 j) = A (x.1 i) (x.2 j) from congrFun he j]
      omega
    · exfalso
      let y : Equiv.Perm (Fin 17) × Equiv.Perm (Fin 17) := (x.1 * Equiv.swap i i', x.2)
      have hlt : Key (F x) < Key (F y) := by
        refine key_lt i (fun i'' hi'' => ?_) ?_
        · funext j
          simp only [F, y, Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne hi''.ne (hi''.trans hii).ne]
        · have : F y i = F x i' := by
            funext j
            show A (x.1 (Equiv.swap i i' i)) (x.2 j) = A (x.1 i') (x.2 j)
            rw [Equiv.swap_apply_left]
          rw [this]; exact h
      exact absurd (hmax y) (not_le.mpr hlt)
  · rintro j j' hjj ⟨i0, hi0, hlt0⟩
    let y : Equiv.Perm (Fin 17) × Equiv.Perm (Fin 17) := (x.1, x.2 * Equiv.swap j j')
    have hrow : ∀ i, ∀ c, F y i c = F x i (Equiv.swap j j' c) := by
      intro i c; simp [F, y, Equiv.Perm.mul_apply]
    have hlt : Key (F x) < Key (F y) := by
      refine key_lt i0 (fun i hi => ?_) ⟨j, fun c hc => ?_, ?_⟩
      · funext c
        rw [hrow]
        have := hi0 i hi
        dsimp only at this
        by_cases hcj : c = j
        · rw [hcj, Equiv.swap_apply_left]; exact this
        · by_cases hcj' : c = j'
          · rw [hcj', Equiv.swap_apply_right]; exact this.symm
          · rw [Equiv.swap_apply_of_ne_of_ne hcj hcj']
      · rw [hrow, Equiv.swap_apply_of_ne_of_ne hc.ne (hc.trans hjj).ne]
      · rw [hrow, Equiv.swap_apply_left]; exact hlt0
    exact absurd (hmax y) (not_le.mpr hlt)

/-! ## List lemmas -/

lemma ip_ofFn : ∀ {n : ℕ} (u v : Fin n → ℕ), ip (List.ofFn u) (List.ofFn v) = ∑ j, u j * v j
  | 0, u, v => by simp [ip]
  | n + 1, u, v => by
    rw [List.ofFn_succ, List.ofFn_succ, ip, ip_ofFn, Fin.sum_univ_succ]

lemma lexLt_ofFn : ∀ {n : ℕ} (u v : Fin n → ℕ), RLt u v → lexLt (List.ofFn u) (List.ofFn v) = true
  | 0, _, _, ⟨i, _⟩ => i.elim0
  | n + 1, u, v, ⟨i, hi, hlt⟩ => by
    rw [List.ofFn_succ, List.ofFn_succ, lexLt]
    induction i using Fin.cases with
    | zero => simp [hlt]
    | succ i =>
      have h0 : u 0 = v 0 := hi 0 (Fin.succ_pos i)
      have : RLt (fun j : Fin n => u j.succ) (fun j => v j.succ) :=
        ⟨i, fun j hj => hi j.succ (Fin.succ_lt_succ_iff.mpr hj), hlt⟩
      simp [h0, lexLt_ofFn _ _ this]

lemma vadd_ofFn : ∀ {n : ℕ} (u v : Fin n → ℕ),
    vadd (List.ofFn u) (List.ofFn v) = List.ofFn fun j => u j + v j
  | 0, _, _ => by simp [vadd]
  | n + 1, u, v => by
    rw [List.ofFn_succ, List.ofFn_succ, vadd, vadd_ofFn, List.ofFn_succ]

lemma gaddRow_ofFn : ∀ {n : ℕ} (g : Fin n → ℕ) (ca : ℕ) (c : Fin n → ℕ),
    gaddRow (List.ofFn g) ca (List.ofFn c) = List.ofFn fun b => g b + ca * c b
  | 0, _, _, _ => by simp [gaddRow]
  | n + 1, g, ca, c => by
    rw [List.ofFn_succ, List.ofFn_succ, gaddRow, gaddRow_ofFn, List.ofFn_succ]

lemma gaddAux_ofFn : ∀ {n : ℕ} (G : Fin n → List ℕ) (c : Fin n → ℕ) (cl : List ℕ),
    gaddAux (List.ofFn G) (List.ofFn c) cl = List.ofFn fun a => gaddRow (G a) (c a) cl
  | 0, _, _, _ => by simp [gaddAux]
  | n + 1, G, c, cl => by
    rw [List.ofFn_succ, List.ofFn_succ, gaddAux, gaddAux_ofFn, List.ofFn_succ]

lemma gadd_ofFn {n : ℕ} (G : Fin n → Fin n → ℕ) (c : Fin n → ℕ) :
    gadd (List.ofFn fun a => List.ofFn (G a)) (List.ofFn c)
      = List.ofFn fun a => List.ofFn fun b => G a b + c a * c b := by
  rw [gadd, gaddAux_ofFn]
  congr 1; funext a; rw [gaddRow_ofFn]

lemma adjEq_ofFn : ∀ {n : ℕ} (u : Fin (n + 1) → ℕ),
    adjEq (List.ofFn u) = List.ofFn fun j : Fin n => u j.castSucc == u j.succ
  | 0, u => by simp [adjEq]
  | n + 1, u => by
    have e : List.ofFn u = u 0 :: List.ofFn fun j : Fin (n + 1) => u j.succ := List.ofFn_succ (f := u)
    have e2 : (List.ofFn fun j : Fin (n + 1) => u j.succ)
        = u (Fin.succ 0) :: List.ofFn fun j : Fin n => u j.succ.succ := List.ofFn_succ
    rw [e, e2, adjEq, ← e2, adjEq_ofFn (fun j : Fin (n + 1) => u j.succ), List.ofFn_succ]
    rfl

lemma band_ofFn : ∀ {n : ℕ} (e f : Fin n → Bool),
    band (List.ofFn e) (List.ofFn f) = List.ofFn fun j => e j && f j
  | 0, _, _ => by simp [band]
  | n + 1, e, f => by
    rw [List.ofFn_succ, List.ofFn_succ, band, band_ofFn, List.ofFn_succ]

lemma classOK_ofFn : ∀ {n : ℕ} (e : Fin n → Bool) (u : Fin (n + 1) → ℕ),
    (∀ j, e j = true → u j.succ ≤ u j.castSucc) → classOK (List.ofFn e) (List.ofFn u) = true
  | 0, _, _, _ => by simp [classOK]
  | n + 1, e, u, h => by
    have e1 : List.ofFn u = u 0 :: List.ofFn fun j : Fin (n + 1) => u j.succ := List.ofFn_succ (f := u)
    have e2 : (List.ofFn fun j : Fin (n + 1) => u j.succ)
        = u (Fin.succ 0) :: List.ofFn fun j : Fin n => u j.succ.succ := List.ofFn_succ
    rw [e1, e2, List.ofFn_succ, classOK, ← e2]
    have ih := classOK_ofFn (fun j : Fin n => e j.succ) (fun j : Fin (n + 1) => u j.succ)
      (fun j hj => h j.succ hj)
    rw [ih, Bool.and_true]
    have h0 := h 0
    simp only [Fin.castSucc_zero] at h0
    cases he : e 0
    · simp
    · exact decide_eq_true (h0 he)

lemma colOK_ofFn : ∀ {n : ℕ} (s x : Fin n → ℕ), (∀ j, s j + x j ≤ 14) →
    colOK (List.ofFn s) (List.ofFn x) = true
  | 0, _, _, _ => by simp [colOK]
  | n + 1, s, x, h => by
    rw [List.ofFn_succ, List.ofFn_succ, colOK, colOK_ofFn _ _ (fun j => h j.succ)]
    simpa using h 0

lemma rowOK_ofFn : ∀ {n : ℕ} (g bb : Fin n → ℕ) (da : ℕ) (x : Fin n → ℕ),
    (∀ b, g b + da * x b ≤ bb b) → rowOK (List.ofFn g) (List.ofFn bb) da (List.ofFn x) = true
  | 0, _, _, _, _, _ => by simp [rowOK]
  | n + 1, g, bb, da, x, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, rowOK,
      rowOK_ofFn _ _ _ _ (fun b => h b.succ)]
    simpa using h 0

lemma gramOK_ofFn : ∀ {n : ℕ} (G Bd : Fin n → List ℕ) (d : Fin n → ℕ) (dl : List ℕ),
    (∀ a, rowOK (G a) (Bd a) (d a) dl = true) →
    gramOK (List.ofFn G) (List.ofFn Bd) (List.ofFn d) dl = true
  | 0, _, _, _, _, _ => by simp [gramOK]
  | n + 1, G, Bd, d, dl, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, gramOK,
      gramOK_ofFn _ _ _ _ (fun a => h a.succ), h 0]
    rfl

/-! ## The generator -/

/-- `Run step s v u`: feeding `v` to the state machine from `s` succeeds and ends in `u`. -/
inductive Run {σ : Type} (step : σ → ℕ → Option σ) : σ → List ℕ → σ → Prop
  | nil (s : σ) : Run step s [] s
  | cons {s t u : σ} {x : ℕ} {xs : List ℕ} : step s x = some t → Run step t xs u →
      Run step s (x :: xs) u

lemma mem_gen {σ : Type} (step : σ → ℕ → Option σ) (done : σ → Bool) :
    ∀ (v : List ℕ) (s u : σ) (acc : List ℕ), Run step s v u → done u = true → (∀ x ∈ v, x < 6) →
      acc.reverse ++ v ∈ gen step done v.length s acc
  | [], s, u, acc, h, hd, _ => by
    cases h
    simp [gen, hd]
  | x :: xs, s, u, acc, h, hd, hx => by
    cases h with
    | cons hst hrun =>
      have ih := mem_gen step done xs _ u (x :: acc) hrun hd (fun y hy => hx y (by simp [hy]))
      simp only [List.length_cons, gen, List.mem_flatMap, List.mem_range]
      refine ⟨x, hx x (by simp), ?_⟩
      rw [hst]
      simpa using ih

lemma hv_add (a b : ℕ) : hv a + hv b ≤ hv (a + b) := by
  unfold hv
  rcases a with _ | a
  · simp
  rcases b with _ | b
  · simp
  simp only [Nat.add_sub_cancel, show a + 1 + (b + 1) - 1 = a + b + 1 by omega]
  nlinarith

lemma hsum_le : ∀ xs : List ℕ, (xs.map hv).sum ≤ hv xs.sum
  | [] => by simp [hv]
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add_left (hsum_le xs) _).trans (hv_add _ _)

lemma le_maxL : ∀ {r : ℕ} {rs : List ℕ}, r ∈ rs → r ≤ maxL rs
  | _, [], h => by simp at h
  | r, a :: t, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact (le_maxL h).trans (le_max_right _ _)

lemma ip_le_sum_mul_max : ∀ (xs rs : List ℕ), ip xs rs ≤ xs.sum * maxL rs
  | [], _ => by simp [ip]
  | _ :: _, [] => by simp [ip]
  | x :: xs, r :: rs => by
    simp only [ip, List.sum_cons, maxL]
    have h1 := ip_le_sum_mul_max xs rs
    have h2 : x * r ≤ x * max r (maxL rs) := Nat.mul_le_mul_left _ (le_max_left _ _)
    have h3 : xs.sum * maxL rs ≤ xs.sum * max r (maxL rs) :=
      Nat.mul_le_mul_left _ (le_max_right _ _)
    nlinarith

lemma run_stepI : ∀ (v r : List ℕ) (s h p : ℕ), v.length = r.length → s + v.sum = 14 →
    h + (v.map hv).sum = 22 → p + ip v r = 10 → Run stepI (s, h, p, r) v (14, 22, 10, [])
  | [], r, s, h, p, hl, hs, hh, hp => by
    have : r = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
    subst this
    simp only [List.sum_nil, List.map_nil, ip] at hs hh hp
    rw [show s = 14 by omega, show h = 22 by omega, show p = 10 by omega]
    exact Run.nil _
  | x :: xs, [], s, h, p, hl, _, _, _ => by simp at hl
  | x :: xs, r :: rs, s, h, p, hl, hs, hh, hp => by
    simp only [List.length_cons, List.sum_cons, List.map_cons, ip] at hl hs hh hp
    have hsum := hsum_le xs
    have hip := ip_le_sum_mul_max xs rs
    refine Run.cons (t := (s + x, h + hv x, p + x * r, rs)) ?_
      (run_stepI xs rs _ _ _ (by omega) (by omega) (by omega) (by omega))
    have e1 : 14 - (s + x) = xs.sum := by omega
    have e2 : 22 - (h + hv x) = (xs.map hv).sum := by omega
    have e3 : 10 - (p + x * r) = ip xs rs := by omega
    have c1 : s + x ≤ 14 := by omega
    have c2 : h + hv x ≤ 22 := by omega
    have c3 : p + x * r ≤ 10 := by omega
    have c4 : 22 - (h + hv x) ≤ (14 - (s + x)) * (14 - (s + x) - 1) := by
      rw [e1, e2]; exact hsum
    have c5 : 10 - (p + x * r) ≤ (14 - (s + x)) * maxL rs := by
      rw [e1, e3]; exact hip
    simp [stepI, c1, c2, c3, c4, c5]

lemma run_stepR : ∀ (v : List ℕ) (s h prev : ℕ), (∀ x ∈ v, x ≤ prev) →
    v.Pairwise (· ≥ ·) → s + v.sum = 14 → h + (v.map hv).sum = 22 →
    ∃ t, Run stepR (s, h, prev) v t ∧ doneR t = true
  | [], s, h, prev, _, _, hs, hh => by
    simp only [List.sum_nil, List.map_nil] at hs hh
    refine ⟨(s, h, prev), Run.nil _, ?_⟩
    simp [doneR, show s = 14 by omega, show h = 22 by omega]
  | x :: xs, s, h, prev, hx, hp, hs, hh => by
    simp only [List.sum_cons, List.map_cons] at hs hh
    rw [List.pairwise_cons] at hp
    obtain ⟨t, ht, hdone⟩ := run_stepR xs (s + x) (h + hv x) x (fun y hy => hp.1 y hy) hp.2
      (by omega) (by omega)
    refine ⟨t, Run.cons ?_ ht, hdone⟩
    have c0 : x ≤ prev := hx x (by simp)
    have c1 : s + x ≤ 14 := by omega
    have c2 : h + hv x ≤ 22 := by omega
    simp [stepR, c0, c1, c2]

/-! ## Completeness of the search for a doubly lexical solution -/

section complete

variable {B : Fin 17 → Fin 17 → ℕ} (hB : IsSol B)
  (hrows : ∀ i i' : Fin 17, i < i' → RLt (B i') (B i))
  (hcols : ∀ j j' : Fin 17, j < j' → ¬ RLt (fun i => B i j) (fun i => B i j'))

/-- The first `k` rows. -/
def low (k : ℕ) : Finset (Fin 17) := univ.filter fun i => (i : ℕ) < k

lemma low_succ (k : ℕ) (hk : k < 17) : low (k + 1) = insert ⟨k, hk⟩ (low k) := by
  ext i
  simp only [low, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, Fin.val_mk]
  omega

lemma not_mem_low (k : ℕ) (hk : k < 17) : (⟨k, hk⟩ : Fin 17) ∉ low k := by simp [low]

lemma low_one : low 1 = {0} := by decide

/-- Column sums of the first `k` rows. -/
def csk (B : Fin 17 → Fin 17 → ℕ) (k : ℕ) (c : Fin 17) : ℕ := ∑ i ∈ low k, B i c

/-- Column Gram matrix of the first `k` rows. -/
def Gk (B : Fin 17 → Fin 17 → ℕ) (k : ℕ) (a b : Fin 17) : ℕ := ∑ i ∈ low k, B i a * B i b

/-- Consecutive columns agreeing in the first `k` rows. -/
def ek (B : Fin 17 → Fin 17 → ℕ) : ℕ → Fin 16 → Bool
  | 0, _ => true
  | k + 1, j => if h : k < 17 then ek B k j && (B ⟨k, h⟩ j.castSucc == B ⟨k, h⟩ j.succ)
      else ek B k j

lemma ek_spec (j : Fin 16) : ∀ k : ℕ, ek B k j = true →
    ∀ i : Fin 17, (i : ℕ) < k → B i j.castSucc = B i j.succ
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, h, i, hi => by
    by_cases hk : k < 17
    · rw [ek, dif_pos hk, Bool.and_eq_true, beq_iff_eq] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact ek_spec j k h.1 i hi
      · have : i = ⟨k, hk⟩ := Fin.ext hi
        subst this
        exact h.2
    · rw [ek, dif_neg hk] at h
      exact ek_spec j k h i (by omega)

lemma csk_succ (k : ℕ) (hk : k < 17) (c : Fin 17) :
    csk B (k + 1) c = csk B k c + B ⟨k, hk⟩ c := by
  rw [csk, csk, low_succ k hk, sum_insert (not_mem_low k hk), add_comm]

lemma Gk_succ (k : ℕ) (hk : k < 17) (a b : Fin 17) :
    Gk B (k + 1) a b = Gk B k a b + B ⟨k, hk⟩ a * B ⟨k, hk⟩ b := by
  rw [Gk, Gk, low_succ k hk, sum_insert (not_mem_low k hk), add_comm]

lemma ek_succ (k : ℕ) (hk : k < 17) (j : Fin 16) :
    ek B (k + 1) j = (ek B k j && (B ⟨k, hk⟩ j.castSucc == B ⟨k, hk⟩ j.succ)) := by
  rw [ek, dif_pos hk]

include hB in
lemma row_sum_hv (i : Fin 17) : ∑ j, hv (B i j) = 22 := by
  have h1 := hB.1 i
  have h2 := hB.2.2.1 i i
  rw [if_pos rfl] at h2
  have e : ∀ a : ℕ, a * a = hv a + a := by
    intro a; unfold hv; rcases a with _ | a
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  simp only [e, sum_add_distrib] at h2
  omega

include hB in
lemma entry_le_five (i j : Fin 17) : B i j ≤ 5 := by
  have h := row_sum_hv hB i
  have hle : hv (B i j) ≤ ∑ j, hv (B i j) :=
    Finset.single_le_sum (f := fun j => hv (B i j)) (fun _ _ => Nat.zero_le _) (mem_univ j)
  by_contra hc
  push_neg at hc
  have : 6 * 5 ≤ hv (B i j) := by
    unfold hv; exact Nat.mul_le_mul (by omega) (by omega)
  omega

include hB in
lemma sub_sum_le_col (k : ℕ) (i : Fin 17) (hi : k ≤ (i : ℕ)) (c : Fin 17) :
    csk B k c + B i c ≤ 14 := by
  have hni : i ∉ low k := by simp only [low, mem_filter, mem_univ, true_and, not_lt]; exact hi
  rw [csk, add_comm, ← sum_insert hni (f := fun i => B i c), ← hB.2.1 c]
  exact Finset.sum_le_sum_of_subset (subset_univ _)

include hB in
lemma sub_sum_le_gram (k : ℕ) (i : Fin 17) (hi : k ≤ (i : ℕ)) (a b : Fin 17) :
    Gk B k a b + B i a * B i b ≤ if a = b then 36 else 10 := by
  have hni : i ∉ low k := by simp only [low, mem_filter, mem_univ, true_and, not_lt]; exact hi
  rw [Gk, add_comm, ← sum_insert hni (f := fun i => B i a * B i b), ← hB.2.2.2 a b]
  exact Finset.sum_le_sum_of_subset (subset_univ _)

include hB hrows in
/-- Rows below the `k`-th one survive the filter `keep`. -/
lemma keep_rows (k : ℕ) (hk : k < 17) (i : Fin 17) (hi : k < (i : ℕ))
    (cs : List ℕ) (hcs : cs = List.ofFn (csk B (k + 1)))
    (G : List (List ℕ)) (hG : G = List.ofFn fun a => List.ofFn (Gk B (k + 1) a)) :
    keep (List.ofFn (B ⟨k, hk⟩)) cs G (List.ofFn (B i)) = true := by
  subst hcs hG
  have hne : (⟨k, hk⟩ : Fin 17) ≠ i := by intro h; rw [← h] at hi; simp at hi
  have h1 : ip (List.ofFn (B ⟨k, hk⟩)) (List.ofFn (B i)) = 10 := by
    rw [ip_ofFn, hB.2.2.1, if_neg hne]
  have h2 : lexLt (List.ofFn (B i)) (List.ofFn (B ⟨k, hk⟩)) = true :=
    lexLt_ofFn _ _ (hrows _ _ (show (⟨k, hk⟩ : Fin 17) < i from hi))
  have h3 : colOK (List.ofFn (csk B (k + 1))) (List.ofFn (B i)) = true :=
    colOK_ofFn _ _ fun c => sub_sum_le_col hB (k + 1) i hi c
  have h4 : gramOK (List.ofFn fun a => List.ofFn (Gk B (k + 1) a)) bnd (List.ofFn (B i))
      (List.ofFn (B i)) = true := by
    unfold bnd
    refine gramOK_ofFn _ _ _ _ fun a => rowOK_ofFn _ _ _ _ fun b => ?_
    exact sub_sum_le_gram hB (k + 1) i hi a b
  unfold keep
  rw [h1, h2, h3, h4]
  rfl

include hB hrows hcols in
/-- The invariant of `go`. -/
theorem go_true : ∀ f k : ℕ, k + f = 17 → ∀ cands : List (List ℕ),
    (∀ i : Fin 17, k ≤ (i : ℕ) → List.ofFn (B i) ∈ cands) →
    ∀ cs, cs = List.ofFn (csk B k) → ∀ G, G = (List.ofFn fun a => List.ofFn (Gk B k a)) →
    ∀ eqm, eqm = List.ofFn (ek B k) → go f cs G eqm cands = true
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp [go]
  | f + 1, k, hkf, cands, hc, cs, hcs, G, hG, eqm, heqm => by
    subst hcs hG heqm
    have hk : k < 17 := by omega
    rw [go, List.any_eq_true]
    refine ⟨List.ofFn (B ⟨k, hk⟩), hc _ le_rfl, ?_⟩
    have hclass : classOK (List.ofFn (ek B k)) (List.ofFn (B ⟨k, hk⟩)) = true := by
      refine classOK_ofFn _ _ fun j hj => ?_
      by_contra hlt
      push_neg at hlt
      refine hcols j.castSucc j.succ Fin.castSucc_lt_succ ⟨⟨k, hk⟩, fun i hi => ?_, hlt⟩
      exact ek_spec j k hj i (Fin.lt_iff_val_lt_val.mp hi)
    rw [hclass, Bool.true_and, vadd_ofFn, gadd_ofFn, adjEq_ofFn, band_ofFn]
    have e1 : (List.ofFn fun j => csk B k j + B ⟨k, hk⟩ j) = List.ofFn (csk B (k + 1)) := by
      congr 1; funext j; rw [csk_succ k hk]
    have e2 : (List.ofFn fun a => List.ofFn fun b => Gk B k a b + B ⟨k, hk⟩ a * B ⟨k, hk⟩ b)
        = List.ofFn fun a => List.ofFn (Gk B (k + 1) a) := by
      congr 1; funext a; congr 1; funext b; rw [Gk_succ k hk]
    have e3 : (List.ofFn fun j : Fin 16 => ek B k j && (B ⟨k, hk⟩ j.castSucc == B ⟨k, hk⟩ j.succ))
        = List.ofFn (ek B (k + 1)) := by
      congr 1; funext j; rw [ek_succ k hk]
    rw [e1, e2, e3]
    refine go_true f (k + 1) (by omega) _ (fun i hi => ?_) _ rfl _ rfl _ rfl
    rw [List.mem_filter]
    exact ⟨hc i (by omega), keep_rows hB hrows k hk i (by omega) _ rfl _ rfl⟩

include hB hrows hcols in
theorem searchFrom_true : searchFrom (List.ofFn (B 0)) = true := by
  have e1 : List.ofFn (B 0) = List.ofFn (csk B 1) := by
    rw [show csk B 1 = B 0 from funext fun c => by simp [csk, low_one]]
  have e1' : (List.ofFn fun a => List.ofFn (Gk B 1 a))
      = gadd zeroG (List.ofFn (B 0)) := by
    rw [zeroG, zeroRow, gadd_ofFn]
    congr 1; funext a; congr 1; funext b
    simp [Gk, low_one]
  have e2 : adjEq (List.ofFn (B 0)) = List.ofFn (ek B 1) := by
    rw [adjEq_ofFn]
    rw [show ek B 1 = fun j : Fin 16 => (B 0 j.castSucc == B 0 j.succ) from funext fun j => by
      rw [ek, dif_pos (by norm_num : 0 < 17), ek, Bool.true_and]
      rfl]
  have hgo := go_true hB hrows hcols 16 1 rfl
    ((gen stepI doneI 17 (0, 0, 0, List.ofFn (B 0)) []).filter
      (keep (List.ofFn (B 0)) (List.ofFn (B 0)) (gadd zeroG (List.ofFn (B 0))))) (fun i hi => by
    rw [List.mem_filter]
    have hne : (0 : Fin 17) ≠ i := by intro h; rw [← h] at hi; simp at hi
    constructor
    · have hrun := run_stepI (List.ofFn (B i)) (List.ofFn (B 0)) 0 0 0 (by simp)
        (by rw [List.sum_ofFn, hB.1 i])
        (by rw [List.map_ofFn, List.sum_ofFn, zero_add]; exact row_sum_hv hB i)
        (by rw [ip_ofFn, zero_add, hB.2.2.1 i 0, if_neg (Ne.symm hne)])
      have := mem_gen stepI doneI (List.ofFn (B i)) _ _ [] hrun rfl (fun x hx => by
        rw [List.mem_ofFn] at hx
        obtain ⟨j, rfl⟩ := hx
        exact Nat.lt_succ_of_le (entry_le_five hB i j))
      simpa using this
    · exact keep_rows hB hrows 0 (by norm_num) i (by omega) _ e1 _ e1'.symm)
    _ e1 _ e1'.symm _ e2
  unfold searchFrom
  exact hgo

include hB hcols in
theorem root_mem : List.ofFn (B 0) ∈ roots := by
  unfold roots
  rw [List.mem_filter]
  constructor
  · obtain ⟨t, ht, hdone⟩ := run_stepR (List.ofFn (B 0)) 0 0 5
      (fun x hx => by
        rw [List.mem_ofFn] at hx
        obtain ⟨j, rfl⟩ := hx
        exact entry_le_five hB 0 j)
      (by
        rw [List.pairwise_ofFn]
        intro a b hab
        by_contra hlt
        push_neg at hlt
        exact hcols a b hab ⟨0, fun i hi => absurd hi (Fin.not_lt_zero i), hlt⟩)
      (by rw [List.sum_ofFn, hB.1 0])
      (by rw [List.map_ofFn, List.sum_ofFn, zero_add]; exact row_sum_hv hB 0)
    have := mem_gen stepR doneR (List.ofFn (B 0)) _ _ [] ht hdone (fun x hx => by
      rw [List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      exact Nat.lt_succ_of_le (entry_le_five hB 0 j))
    simpa using this
  · unfold zeroG zeroRow bnd
    refine gramOK_ofFn _ _ _ _ fun a => rowOK_ofFn _ _ _ _ fun b => ?_
    have := sub_sum_le_gram hB 0 0 le_rfl a b
    simpa [Gk, low] using this

end complete

/-- **Reduction to the computation.** If the search reports no solution, there is none. -/
theorem no_sol_of_check (h : noSolution = true) : ¬ ∃ A, IsSol A := by
  rintro ⟨A, hA⟩
  obtain ⟨B, hB, hrows, hcols⟩ := exists_DL A hA
  unfold noSolution at h
  rw [List.all_eq_true] at h
  have := h _ (root_mem hB hcols)
  rw [searchFrom_true hB hrows hcols] at this
  simp at this

end Plane26
