import AFEquality.FiniteAreaCriterion
open AFEquality Set MeasureTheory
example : PolytopeFaceSum 0 := polytopeFaceSum_three_unconditional
example (m : ℕ) (area : ∀ G : Fin (m+1) → Body (m+3), areaFamily G) : PolytopeFaceSum m :=
  polytopeFaceSum_of_ambient_area area
example (K L : Body 2) (C : Fin 0 → Body 2) :
    mixedQ C K K * mixedQ C L L ≤ (mixedQ C K L)^2 := PlanarSlices.ordinary_planar_AF C K L
example (K L : Body 2) (C : Fin 0 → Body 2) (pos : 0 < mixedQ C K L) :
    (mixedQ C K L)^2=mixedQ C K K*mixedQ C L L ↔
      ∃ (a : ℝ) (v : Point 2), 0 < a ∧
        fits K L (planar_area_unconditional C (euclideanBall 2)).choose a v :=
  loritz_planar_unconditional C _ K L _ (euclideanBall_isUnit 2) (planar_area_unconditional C _).choose_spec pos
example (area : ∀ k, FiniteAreaRepresentation (k+3))
    (af : ∀ k (G : Fin (k+1) → Body (k+3)) (X Y : Body (k+3)),
      (∀ i, FiniteHull (G i)) → FiniteHull X → FiniteHull Y → mixedQ G X X * mixedQ G Y Y ≤ (mixedQ G X Y)^2) :
    PaperTheorem := paper_of_finite_AF_and_high_area area af
#print axioms AFEquality.PlanarSlices.ordinary_planar_AF
#print axioms AFEquality.loritz_planar_unconditional
#print axioms AFEquality.polytopeFaceSum_of_ambient_area
#print axioms AFEquality.paper_of_finite_AF_and_high_area
