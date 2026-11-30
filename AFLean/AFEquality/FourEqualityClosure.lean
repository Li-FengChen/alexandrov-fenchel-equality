import AFEquality.FourNumericalAF

open Set MeasureTheory
noncomputable section
namespace AFEquality

/-- Positive-mixed-volume branch for arbitrary full-dimensional reference
bodies in four dimensions. The numerical AF input is proved from volume. -/
theorem loritz_four_unconditional (G : Fin 2 → Body 4) (B K L : Body 4) (μ : Measure (Dir 4))
    (full : ∀ i, (interior (G i : Set (Point 4))).Nonempty)
    (ball : isUnitBall B) (rep : representsArea G B μ) (pos : 0<mixedQ G K L) :
    (mixedQ G K L)^2=mixedQ G K K*mixedQ G L L ↔
      ∃ (a : ℝ) (v : Point 4), 0 < a ∧ fits K L μ a v :=
  loritz_four_of_finite_AF FanBochnerFour.finite_AF G B K L μ full ball rep pos

/-- Concrete Euclidean unit ball and actual mixed area, with the fitting
condition expanded. Only the two reference interiors and positivity of the
mixed volume are assumed. -/
theorem loritz_four_actual (C D K L : Body 4)
    (fullC : (interior (C : Set (Point 4))).Nonempty)
    (fullD : (interior (D : Set (Point 4))).Nonempty)
    (pos : 0 < mixedQ (m := 2) ![C,D] K L) :
    (mixedQ (m := 2) ![C,D] K L)^2 = mixedQ ![C,D] K K*mixedQ ![C,D] L L ↔
      ∃ (a : ℝ) (v : Point 4), 0<a ∧ ∀ u ∈ measureSupport (actualMixedArea4 C D (euclideanBall 4)),
        supportFn K u=a*supportFn L u+dot v u.val := by
  have full (i : Fin 2) : (interior ((![C,D] i : Body 4) : Set (Point 4))).Nonempty := by
    fin_cases i
    · exact fullC
    · exact fullD
  have result := loritz_four_unconditional ![C,D] (euclideanBall 4) K L
    (actualMixedArea4 C D (euclideanBall 4)) full (euclideanBall_isUnit _) (actualMixedArea4_represents ..) pos
  refine result.trans ?_
  constructor <;> rintro ⟨a,v,ha,h⟩ <;> refine ⟨a,v,ha,fun u hu => ?_⟩
  · have value := h u hu
    unfold residual at value
    linarith
  · unfold residual
    linarith only [h u hu]

/-- All dimensions through four have been discharged. Both finite-polytope
hypotheses below start in ambient dimension five. -/
theorem paper_of_finite_AF_and_area_from_five
    (highArea : ∀ k, FiniteAreaRepresentation (k+3))
    (polyAF : ∀ k (G : Fin (k+3) → Body (k+5)) (X Y : Body (k+5)),
        (∀ i, FiniteHull (G i)) → FiniteHull X → FiniteHull Y →
          mixedQ G X X*mixedQ G Y Y ≤ (mixedQ G X Y)^2) : PaperTheorem := by
  apply paper_of_finite_AF_from_four_and_area_from_five highArea
  intro k
  cases k with
  | zero => exact FanBochnerFour.finite_AF
  | succ k => exact polyAF k

end AFEquality
