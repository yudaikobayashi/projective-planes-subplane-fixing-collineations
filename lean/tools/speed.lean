/-!
# The search (computational part)

Plain Lean code (no Mathlib): a depth-first search for `17 × 17` matrices of natural numbers with
row and column sums `14`, `A Aᵀ = Aᵀ A = 26 I + 10 J`, rows strictly lexicographically decreasing
and columns lexicographically non-increasing ("doubly lexical").

* Rows are lists of length `17`. The first row `r0` runs over `roots`: non-increasing vectors with
  sum `14`, `∑ a (a - 1) = 22` and pairwise products `≤ 10`.
* For a fixed `r0`, the candidate rows are produced by `gen` (digit by digit, entries `≤ 5`, pruned by
  partial sums), then filtered by `keep`.
* `go` picks the next row `c` from the candidate list (subject to the column-class condition
  `classOK`) and passes on the candidates `d` that are still possible below `c`: `⟨c, d⟩ = 10`,
  `d < c` lexicographically, and the column sums and column inner products stay within their final
  values (these conditions only get stronger as rows are added).

`go` returns `true` as soon as it has placed all rows ("not refuted"); `noSolution = true` says that
no branch gets through. The correctness of this reading is proved in `Plane26.SearchSpec`.
-/

namespace Plane26

/-- Inner product of two lists. -/
def ip : List Nat → List Nat → Nat
  | a :: as, b :: bs => a * b + ip as bs
  | _, _ => 0

/-- `a (a - 1)`. -/
def hv (a : Nat) : Nat := a * (a - 1)

/-- Strict lexicographic order on lists of equal length. -/
def lexLt : List Nat → List Nat → Bool
  | a :: as, b :: bs => if a < b then true else if a = b then lexLt as bs else false
  | _, _ => false

/-- Entrywise sum. -/
def vadd : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a + b) :: vadd as bs
  | _, _ => []

/-- One row of `G + c cᵀ`: `g_b + ca * c_b`. -/
def gaddRow : List Nat → Nat → List Nat → List Nat
  | g :: gs, ca, cb :: cs => (g + ca * cb) :: gaddRow gs ca cs
  | _, _, _ => []

/-- `G + c cᵀ` (first argument runs over the rows of `G` and the entries of `c`). -/
def gaddAux : List (List Nat) → List Nat → List Nat → List (List Nat)
  | Ga :: G, ca :: cs, c => gaddRow Ga ca c :: gaddAux G cs c
  | _, _, _ => []

def gadd (G : List (List Nat)) (c : List Nat) : List (List Nat) := gaddAux G c c

/-- Equality of consecutive entries. -/
def adjEq : List Nat → List Bool
  | a :: b :: t => (a == b) :: adjEq (b :: t)
  | _ => []

/-- Entrywise conjunction. -/
def band : List Bool → List Bool → List Bool
  | a :: as, b :: bs => (a && b) :: band as bs
  | _, _ => []

/-- Column-class condition: where two consecutive columns agree in all rows so far (`e = true`), the
new row is non-increasing there. -/
def classOK : List Bool → List Nat → Bool
  | e :: es, a :: b :: t => (!e || b ≤ a) && classOK es (b :: t)
  | _, _ => true

/-- Column sums stay `≤ 14`. -/
def colOK : List Nat → List Nat → Bool
  | s :: ss, x :: xs => s + x ≤ 14 && colOK ss xs
  | _, _ => true

/-- One row of the Gram condition: `g_b + da * d_b ≤ bound_b`. -/
def rowOK : List Nat → List Nat → Nat → List Nat → Bool
  | g :: gs, b :: bs, da, x :: xs => g + da * x ≤ b && rowOK gs bs da xs
  | _, _, _, _ => true

/-- Gram condition: `G + d dᵀ ≤ bound` entrywise. -/
def gramOK : List (List Nat) → List (List Nat) → List Nat → List Nat → Bool
  | Ga :: G, Ba :: Bd, da :: ds, d => rowOK Ga Ba da d && gramOK G Bd ds d
  | _, _, _, _ => true

/-- The final values of the column Gram matrix: `36` on the diagonal, `10` off it. -/
def bnd : List (List Nat) :=
  (List.range 17).map fun a => (List.range 17).map fun b => if a = b then 36 else 10

def zeroRow : List Nat := List.replicate 17 0

def zeroG : List (List Nat) := List.replicate 17 zeroRow

/-- A candidate `d` stays possible below the new row `c` (with column data `cs`, `G` including `c`). -/
def keep (c : List Nat) (cs : List Nat) (G : List (List Nat)) (d : List Nat) : Bool :=
  ip c d == 10 && lexLt d c && colOK cs d && gramOK G bnd d d

/-- The search. `f`: number of rows still to place; `cs`: column sums; `G`: column Gram matrix;
`eqm`: which consecutive columns agree so far; `cands`: candidate rows. -/
def go : Nat → List Nat → List (List Nat) → List Bool → List (List Nat) → Bool
  | 0, _, _, _, _ => true
  | f + 1, cs, G, eqm, cands => cands.any fun c =>
      classOK eqm c &&
        go f (vadd cs c) (gadd G c) (band eqm (adjEq c)) (cands.filter (keep c (vadd cs c) (gadd G c)))

/-- All lists `acc.reverse ++ v` with `v` of length `n`, entries `< 6`, driven by a state machine:
`step s v = none` prunes. -/
def gen {σ : Type} (step : σ → Nat → Option σ) (done : σ → Bool) :
    Nat → σ → List Nat → List (List Nat)
  | 0, s, acc => if done s then [acc.reverse] else []
  | n + 1, s, acc => (List.range 6).flatMap fun v =>
      match step s v with
      | some s' => gen step done n s' (v :: acc)
      | none => []

/-- State for the first row: `(sum, ∑ a(a-1), previous entry)`; non-increasing. -/
def stepR : Nat × Nat × Nat → Nat → Option (Nat × Nat × Nat)
  | (s, h, prev), v =>
    if v ≤ prev && s + v ≤ 14 && h + hv v ≤ 22 then some (s + v, h + hv v, v) else none

def doneR : Nat × Nat × Nat → Bool
  | (s, h, _) => s == 14 && h == 22

/-- Candidates for the first row. -/
def roots : List (List Nat) :=
  (gen stepR doneR 17 (0, 0, 5) []).filter fun r => gramOK zeroG bnd r r

/-- Maximum of a list. -/
def maxL : List Nat → Nat
  | [] => 0
  | a :: t => max a (maxL t)

/-- State for the other rows: `(sum, ∑ a(a-1), partial inner product with r0, rest of r0)`. -/
def stepI : Nat × Nat × Nat × List Nat → Nat → Option (Nat × Nat × Nat × List Nat)
  | (s, h, p, r :: rs), v =>
    let s' := s + v
    let h' := h + hv v
    let p' := p + v * r
    if s' ≤ 14 && h' ≤ 22 && p' ≤ 10 && 22 - h' ≤ (14 - s') * (14 - s' - 1) &&
        10 - p' ≤ (14 - s') * maxL rs then
      some (s', h', p', rs)
    else none
  | (_, _, _, []), _ => none

def doneI : Nat × Nat × Nat × List Nat → Bool
  | (s, h, p, _) => s == 14 && h == 22 && p == 10

/-- The search below a fixed first row `r0`. -/
def searchFrom (r0 : List Nat) : Bool :=
  go 16 r0 (gadd zeroG r0) (adjEq r0)
    ((gen stepI doneI 17 (0, 0, 0, r0) []).filter (keep r0 r0 (gadd zeroG r0)))

/-- No branch of the search gets through. -/
def noSolution : Bool := roots.all fun r0 => !searchFrom r0

end Plane26

open Plane26
def main : IO Unit := do
  IO.println s!"roots {roots}"
  for r0 in roots do
    let t0 ← IO.monoMsNow
    let c := (gen stepI doneI 17 (0, 0, 0, r0) []).filter (keep r0 r0 (gadd zeroG r0))
    IO.println s!"r0 {r0} cands {c.length}"
    let t1 ← IO.monoMsNow
    IO.println s!"gen ms {t1 - t0}"
    let b := searchFrom r0
    let t2 ← IO.monoMsNow
    IO.println s!"search {b} ms {t2 - t1}"
