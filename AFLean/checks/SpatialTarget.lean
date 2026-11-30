import AFEquality.SpatialEquality
open MeasureTheory Set AFEquality

example (R K L : Body 3) :
    mixedQ (m := 1) (fun _ => R) K K * mixedQ (fun _ => R) L L ≤ (mixedQ (fun _ => R) K L)^2 :=
  SpatialCubic.spatial_ordinary_AF _ K L

example (R K L : Body 3) (full : (interior (R : Set (Point 3))).Nonempty)
    (pos : 0 < mixedQ (m := 1) (fun _ => R) K L) :
    (mixedQ (m := 1) (fun _ => R) K L)^2 = mixedQ (fun _ => R) K K * mixedQ (fun _ => R) L L ↔
      ∃ (a : ℝ) (v : Point 3), 0 < a ∧ ∀ u ∈ measureSupport (spatial_area_unconditional
        (fun _ => R) (euclideanBall 3)).choose, supportFn K u=a*supportFn L u+dot v u.val := by
  let C : Fin 1 → Body 3 := fun _ => R
  let μ := (spatial_area_unconditional C (euclideanBall 3)).choose
  have eq := loritz_three_unconditional C _ K L μ (fun _ => full) (euclideanBall_isUnit 3)
    (spatial_area_unconditional C _).choose_spec pos
  refine eq.trans ?_
  constructor <;> rintro ⟨a,v,ha,h⟩ <;> refine ⟨a,v,ha,fun u hu => ?_⟩
  · have z := h u hu
    unfold AFEquality.residual at z
    linarith
  · have z := h u hu
    unfold AFEquality.residual
    linarith

example (area : ∀ m, FiniteAreaRepresentation (m+3))
    (af : ∀ m (G : Fin (m+2) → Body (m+4)) (X Y : Body (m+4)),
      (∀ i, FiniteHull (G i)) → FiniteHull X → FiniteHull Y → mixedQ G X X * mixedQ G Y Y ≤ (mixedQ G X Y)^2) :
    PaperTheorem := paper_of_finite_AF_from_four_and_area_from_five area af

#print axioms AFEquality.SpatialSlices.spatial_midpoint_volume
#print axioms AFEquality.SpatialCubic.spatial_ordinary_AF
#print axioms AFEquality.loritz_three_unconditional
#print axioms AFEquality.paper_of_finite_AF_from_four_and_area_from_five
