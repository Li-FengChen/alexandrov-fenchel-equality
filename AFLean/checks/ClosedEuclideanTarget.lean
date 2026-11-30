import AFEquality.EuclideanLoritz

open AFEquality Set MeasureTheory
open scoped BigOperators

-- Exact closed declaration required by verify.sh --full.
example : AFEquality.PaperTheorem := AFEquality.paper_unconditional

-- No input provides an area measure, an AF inequality or a classical face formula.
example {m : ℕ} (C : Fin m → Body (m+2)) (K L : Body (m+2))
    (full : ∀ i,(interior (C i : Set (Fin (m+2) → ℝ))).Nonempty) (positive : 0<mixedQ C K L) :
    (mixedQ C K L)^2=mixedQ C K K*mixedQ C L L ↔
      ∃ (a : ℝ) (v : Fin (m+2) → ℝ),0<a ∧
        ∀ u : {u : Fin (m+2) → ℝ // ∑ i,u i*u i=1},
          (∀ O : Set (Dir (m+2)), IsOpen O → u ∈ O →
            euclideanMixedArea C (euclideanBall (m+2)) O ≠ 0) →
          supportFn K u=a*supportFn L u+∑ i,v i*u.val i :=
  loritz_positive_actual C K L full positive

-- Characterizes the chosen measure by integration of all support functions.
example {m : ℕ} (C : Fin m → Body (m+2)) (Z : Body (m+2)) :
    ∃! μ : Measure (Dir (m+2)), IsFiniteMeasure μ ∧ ∀ X : Body (m+2),
      (∫ u,supportFn X u ∂μ)=((m+2:ℕ):ℝ)*mixedQ C X Z :=
  ⟨euclideanMixedArea C Z,euclideanMixedArea_spec ..,fun _ h => euclideanMixedArea_unique C Z h⟩

#print axioms AFEquality.anchored_top_difference
#print axioms AFEquality.summand_halfspaces
#print axioms AFEquality.shared_rows_variation
#print axioms AFEquality.polarized_facet_rows
#print axioms AFEquality.mixed_increment_on_shared_rows
#print axioms AFEquality.joint_polytope_area_moments
#print axioms AFEquality.finite_area_next
#print axioms AFEquality.all_euclidean_area_families
#print axioms AFEquality.euclideanMixedArea_spec
#print axioms AFEquality.euclideanMixedArea_unique
#print axioms AFEquality.loritz_positive_actual
#print axioms AFEquality.ball_point_zero_branch
#print axioms AFEquality.paper_unconditional
