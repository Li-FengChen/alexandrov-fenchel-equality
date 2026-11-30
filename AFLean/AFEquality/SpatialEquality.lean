import AFEquality.SpatialNumericalAF

open Set MeasureTheory
noncomputable section
namespace AFEquality

/-- Three-dimensional instance of the equality statement, with the numerical
AF input discharged by the slice proof of three-dimensional midpoint volume. -/
theorem loritz_three_unconditional (C : Fin 1 → Body 3) (B K L : Body 3) (μ : Measure (Dir 3))
    (full : ∀ i, (interior (C i : Set (Point 3))).Nonempty)
    (ball : isUnitBall B) (rep : representsArea C B μ) (pos : 0 < mixedQ C K L) :
    (mixedQ C K L)^2=mixedQ C K K*mixedQ C L L ↔
    ∃ (a : ℝ) (v : Point 3), 0 < a ∧ fits K L μ a v :=
  loritz_three_of_finite_AF (fun G X Y _ _ _ => SpatialCubic.spatial_ordinary_AF G X Y)
    C B K L μ full ball rep pos

/-- All inputs to the paper's equality theorem through dimension three are
proved in this project. The remaining two classical families involve only
finite hulls and start in ambient dimensions four and five, respectively. -/
theorem paper_of_finite_AF_from_four_and_area_from_five
    (highArea : ∀ k, FiniteAreaRepresentation (k+3))
    (polyAF : ∀ k (G : Fin (k+2) → Body (k+4)) (X Y : Body (k+4)),
      (∀ i, FiniteHull (G i)) → FiniteHull X → FiniteHull Y →
      mixedQ G X X*mixedQ G Y Y ≤ (mixedQ G X Y)^2) : PaperTheorem := by
  apply paper_of_finite_AF_and_high_area highArea
  intro m
  cases m with
  | zero => exact fun G X Y _ _ _ => SpatialCubic.spatial_ordinary_AF G X Y
  | succ k => exact polyAF k

end AFEquality
