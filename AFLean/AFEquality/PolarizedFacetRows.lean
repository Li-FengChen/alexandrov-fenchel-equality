import AFEquality.SummandVariation
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter
open scoped BigOperators Pointwise Topology
noncomputable section
namespace AFEquality

/-- Taking an exposed face in its orthogonal coordinates preserves
Minkowski addition and the origin body. -/
def facetChartHom {n : ℕ} (u : Dir (n+1)) : Body (n+1) →+ Body n where
  toFun K := chartBody (euclideanFacetFrame u).projection (exposedFaceBody u K)
  map_zero' := by
    have face : exposedFaceBody u 0=0 := by
      ext x; change x ∈ exposedFaceBody u 0 ↔ x=(0:Point (n+1))
      rw [mem_exposedFaceBody]
      constructor
      · exact And.left
      · rintro rfl
        refine ⟨rfl,?_⟩
        change dot u.val 0=supportFn (pointBody 0) u
        rw [point_support]; simp [dot]
    rw [face]
    ext x
    change x ∈ (euclideanFacetFrame u).projection '' {(0 : Point (n+1))} ↔ x ∈ {(0 : Point n)}
    rw [image_singleton,map_zero]
  map_add' X Y := by rw [face_add,chart_add]

/-- Alternating the Euclidean first-variation facet weights cuts the
polarization down by one dimension. The arbitrary frozen body H disappears. -/
theorem polarized_facet_rows {m d : ℕ} (area : ∀ C : Fin m → Body (m+2), areaFamily C)
    (A : Fin (m+2) → Body (m+3)) (u : Fin d → Dir (m+3)) (X H : Body (m+3)) :
    (∑ J ∈ (Finset.univ : Finset (Fin (m+2))).powerset,
      (-1:ℝ)^(m+2-J.card)*∑ i,supportFn X (u i)*
        realVolume (facetChartHom (u i) (H+∑ j ∈ J,A j)))=
      ∑ i,supportFn X (u i)*bodyDifference (fun j => facetChartHom (u i) (A j)) realVolume := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←anchored_top_difference area _ (facetChartHom (u i) H)]
  unfold bodyDifference
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  simp only [map_add,map_sum]; ring

private theorem derivative_from_increments (f : ℝ → ℝ) (v x : ℝ)
    (lim : Tendsto (fun t : ℝ => (f (x+t)-f x)/t) (𝓝[>] 0) (𝓝 v)) :
    HasDerivWithinAt f v (Ici x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_diff_left]
  have shift : Tendsto (fun y : ℝ => y-x) (𝓝[>] x) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have shift0 := (continuous_id.sub (continuous_const (y := x))).continuousAt (x := x)
      simpa only [id_eq,sub_self] using shift0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy using (show 0<y-x from sub_pos.mpr (show x<y from hy))
  exact (lim.comp shift).congr' (Eventually.of_forall (fun y => by simp [Function.comp_def,slope_def_field]))

/-- On the unit interval, a continuous function with constant right
derivative has increment equal to that derivative. -/
private theorem constant_right_increment (f : ℝ → ℝ) (c : ℝ)
    (hc : ContinuousOn f (Icc 0 1))
    (der : ∀ x ∈ Ico (0:ℝ) 1,HasDerivWithinAt f c (Ici x) x) : f 1-f 0=c := by
  let g (x : ℝ) := f x-x*c
  have cont : ContinuousOn g (Icc 0 1) := hc.sub (continuous_id.continuousOn.mul continuousOn_const)
  have d (x) (hx : x ∈ Ico (0:ℝ) 1) : HasDerivWithinAt g 0 (Ici x) x := by
    simpa only [one_mul,sub_self] using
      (der x hx).sub (((hasDerivAt_id x).mul_const c).hasDerivWithinAt (s := Ici x))
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment cont d (C := (0:ℝ)) (fun _ _ => by simp)
    (1:ℝ) (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  have z : g 1-g 0=0 := norm_le_zero_iff.mp (by simpa using h)
  dsimp [g] at z; linarith

end AFEquality
