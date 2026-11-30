import AFEquality.FacetVariationMeasure

open AFEquality Set Filter MeasureTheory
open scoped BigOperators Topology NNReal

example {n : ℕ} (P : Body (n+1)) (hp : FiniteHull P)
    (inside : (0 : Point (n+1)) ∈ interior (P : Set (Point (n+1)))) :
    ∃ (d : ℕ) (u : Fin d → Dir (n+1)) (w : Fin d → ℝ≥0),
      (∀ i, (w i:ℝ)=realVolume (chartBody (euclideanFacetFrame (u i)).projection (exposedFaceBody (u i) P))) ∧
      ∀ X : Body (n+1), Tendsto (fun t : ℝ => (realVolume (P+t • X)-realVolume P)/t)
        (𝓝[>] 0) (𝓝 (∫ z,supportFn X z ∂(∑ i,w i • Measure.dirac (u i)))) := by
  obtain ⟨d,u,w,_,weight,formula⟩ := finite_hull_first_variation_measure P hp inside
  exact ⟨d,u,w,weight,formula⟩

#print axioms AFEquality.radial_facet_parameter
#print axioms AFEquality.facet_volume_majorant
#print axioms AFEquality.contracted_facet_motion
#print axioms AFEquality.facet_shell_lower
#print axioms AFEquality.polytope_first_variation_at_facets
#print axioms AFEquality.first_variation_arbitrary_test
#print axioms AFEquality.finite_hull_first_variation_measure
