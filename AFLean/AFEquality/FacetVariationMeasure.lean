import AFEquality.PolytopeFirstVariation

open MeasureTheory Set Filter
open scoped BigOperators Pointwise Topology NNReal
noncomputable section
namespace AFEquality

theorem smul_pointBody {n : ℕ} (t : ℝ) (p : Point n) :
    t • pointBody p=pointBody (t • p) := by
  apply SetLike.coe_injective
  change t • ({p} : Set (Point n))={t • p}; exact Set.smul_set_singleton ..

/-- The fixed facets compute the first variation for every test body,
without any normalization of the test body's position. -/
theorem first_variation_arbitrary_test {n d : ℕ} (P : Body (n+1)) (u : Fin d → Dir (n+1))
    (rows : (P : Set (Point (n+1)))=halfspaceRegion u (fun i => supportFn P (u i)))
    (pos : ∀ i,0<supportFn P (u i))
    (witness : ∀ i, ∃ p : Point (n+1), dot (u i).val p=supportFn P (u i) ∧
      ∀ j,j≠i → dot (u j).val p<supportFn P (u j)) (X : Body (n+1)) :
    Tendsto (fun t : ℝ => (realVolume (P+t • X)-realVolume P)/t) (𝓝[>] 0)
      (𝓝 (∑ i,supportFn X (u i)*realVolume (chartBody (euclideanFacetFrame (u i)).projection
        (exposedFaceBody (u i) P)))) := by
  obtain ⟨q,hq⟩ := X.nonempty
  let Z := pointBody (-q)+X
  have z : (0 : Point (n+1)) ∈ Z := ⟨-q,rfl,q,hq,neg_add_cancel q⟩
  have first := polytope_first_variation_at_facets P Z u rows pos z witness
  have same (t : ℝ) : realVolume (P+t • Z)=realVolume (P+t • X) := by
    dsimp only [Z]; rw [smul_add,smul_pointBody,add_left_comm,translate_volume]
  have sv (i) : supportFn Z (u i)=dot (u i).val (-q)+supportFn X (u i) := by
    rw [support_add_body,point_support]; congr 1; simp only [dot,mul_comm]
  simp_rw [same,sv,add_mul] at first
  rw [Finset.sum_add_distrib,polytope_facet_balance P u rows pos witness (-q),zero_add] at first
  exact first

/-- A single explicit facet measure works for all right volume derivatives.
The test bodies may be nonsmooth, nonsymmetric, or lower-dimensional. -/
theorem finite_hull_first_variation_measure {n : ℕ} (P : Body (n+1)) (finite : FiniteHull P)
    (zero : (0 : Point (n+1)) ∈ interior (P : Set (Point (n+1)))) :
    ∃ (d : ℕ) (u : Fin d → Dir (n+1)) (w : Fin d → ℝ≥0),
      (P : Set (Point (n+1)))=halfspaceRegion u (fun i => supportFn P (u i)) ∧
      (∀ i, (w i:ℝ)=realVolume (chartBody (euclideanFacetFrame (u i)).projection
        (exposedFaceBody (u i) P))) ∧
      ∀ X : Body (n+1),
        Tendsto (fun t : ℝ => (realVolume (P+t • X)-realVolume P)/t) (𝓝[>] 0)
          (𝓝 (∫ z, supportFn X z ∂(∑ i,w i • Measure.dirac (u i)))) := by
  classical
  obtain ⟨d,u,rows,pos,witness⟩ := irredundant_finite_hull P finite zero
  let w (i : Fin d) : ℝ≥0 := ⟨realVolume (chartBody (euclideanFacetFrame (u i)).projection
      (exposedFaceBody (u i) P)), ENNReal.toReal_nonneg⟩
  refine ⟨d,u,w,rows,fun _ => rfl,fun X => ?_⟩
  have int (i) : Integrable (supportFn X) (w i • Measure.dirac (u i)) :=
    sphere_integrable _ (supportFn_continuous X)
  have atom (i) : (∫ z, supportFn X z ∂(w i • Measure.dirac (u i)))=supportFn X (u i)*(w i:ℝ) := by
    change (∫ z, supportFn X z ∂((w i : ENNReal) • Measure.dirac (u i)))=_
    rw [integral_smul_measure,integral_dirac]; exact mul_comm ..
  rw [integral_finset_sum_measure (fun i _ => int i)]
  simp_rw [atom]
  exact first_variation_arbitrary_test P u rows pos witness X

end AFEquality
