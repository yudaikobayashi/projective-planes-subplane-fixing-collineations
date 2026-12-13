import Plane26.Derivation

/-!
# Main theorem

A projective plane of order `26` has no collineation of order `23` with exactly `13` fixed points
(equivalently: fixing a subplane of order `3`).

The only computational step is `noSolution_true`, checked with `native_decide` (the compiled search
of `Plane26.Search`); everything else is checked by the kernel.
-/

namespace Plane26

/-- The search finds nothing (evaluated by compiled code). -/
theorem noSolution_true : noSolution = true := by native_decide

/-- There is no `17 × 17` matrix of natural numbers with row and column sums `14` and
`A Aᵀ = Aᵀ A = 26 I + 10 J`. -/
theorem no_orbit_matrix : ¬ ∃ A, IsSol A := no_sol_of_check noSolution_true

/-- **Main theorem.** A collineation `σ` of a projective plane of order `26` with `σ ^ 23 = 1`
(on points and on lines) cannot have exactly `13` fixed points. -/
theorem no_collineation_order23_fixing_13 {P L : Type*} [Fintype P] [Fintype L]
    (pl : ProjectivePlane P L 26) (σ : Collineation pl) (hσP : σ.toP ^ 23 = 1)
    (hσL : σ.toL ^ 23 = 1) (hf : σ.fixedPts.card = 13) : False :=
  no_orbit_matrix (orbit_matrix_exists pl σ hσP hσL hf)

end Plane26
