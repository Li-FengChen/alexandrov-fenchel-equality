import AFEquality.FacetAreaBalance

open AFEquality MeasureTheory Set
open scoped NNReal

example {m : ℕ} (P : Body (m+2)) (hp : FiniteHull P)
    (inside : (0 : Point (m+2)) ∈ interior (P : Set (Point (m+2)))) :
    ∃ (d : ℕ) (u : Fin d → Dir (m+2)) (w : Fin d → ℝ≥0),
      (∀ i, (w i:ℝ)=realVolume (chartBody (euclideanFacetFrame (u i)).projection
        (exposedFaceBody (u i) P))) ∧
      ∀ (v : Point (m+2)) (a : ℝ), 0≤a →
        (∫ z, supportFn (pointBody v+a • P) z ∂(∑ i, w i • Measure.dirac (u i)))=
        ((m+2:ℕ):ℝ)*mixedQ (m := m) (fun _ => P) (pointBody v+a • P) P := by
  obtain ⟨d,u,w,_,weights,formula⟩ := finite_hull_homothetic_facet_measure P hp inside
  exact ⟨d,u,w,weights,formula⟩

#print axioms AFEquality.facet_pyramid_volume
#print axioms AFEquality.polytope_pyramid_sum
#print axioms AFEquality.finite_hull_diagonal_facets
#print axioms AFEquality.mixedQ_diagonal_volume
#print axioms AFEquality.mixedQ_diagonal_facet_measure
#print axioms AFEquality.mixedQ_diagonal_dilation
#print axioms AFEquality.polytope_facet_balance
#print axioms AFEquality.mixedQ_translate_test
#print axioms AFEquality.finite_hull_homothetic_facet_measure
