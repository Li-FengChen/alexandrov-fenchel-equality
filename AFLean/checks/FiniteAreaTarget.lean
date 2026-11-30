import AFEquality.PolarizationNormalization

open AFEquality MeasureTheory

/-- The single input is the high-dimensional finite-polytope measure formula,
expanded here instead of assuming the project's named predicate. -/
example (h : ∀ k (C : Fin (k+3) → Body (k+5)) (Z : Body (k+5)),
    (∀ i, FiniteHull (C i)) → FiniteHull Z →
    ∃ μ : Measure (Dir (k+5)), IsFiniteMeasure μ ∧
      ∀ X : Body (k+5), FiniteHull X →
        (∫ u, supportFn X u ∂μ)=((k+5 : ℕ):ℝ)*mixedQ C X Z) :
    PaperTheorem :=
  paper_of_finite_area_from_five h

#print axioms AFEquality.positive_mixed_seed
#print axioms AFEquality.positive_full_mixed
#print axioms AFEquality.InductiveAF.ordinary_next
#print axioms AFEquality.paper_of_finite_area_from_five
#print axioms AFEquality.mixedQ_inversion
