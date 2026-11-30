import AFEquality.FanThickening
import AFEquality.SphereOperator4

open Set
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

/-- Orthogonal facet coordinates. The ambient coordinate topology uses the
product norm; the isometry assertion below concerns the Euclidean dot product. -/
def facetProjection4 (u : Dir 4) : Point 4 →L[ℝ] Point 3 :=
  ContinuousLinearMap.pi (fun i => ∑ j : Fin 4, sphereFrame u.val i j • ContinuousLinearMap.proj j)

def facetLift4 (u : Dir 4) : Point 3 →L[ℝ] Point 4 :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i).smulRight (sphereFrame u.val i)

private theorem projection_apply (u : Dir 4) (x : Point 4) (i : Fin 3) :
    facetProjection4 u x i = dot (sphereFrame u.val i) x := by
  simp [facetProjection4,dot,ContinuousLinearMap.sum_apply,smul_eq_mul]

private theorem lift_apply (u : Dir 4) (z : Point 3) :
    facetLift4 u z = ∑ i : Fin 3, z i • sphereFrame u.val i := by
  simp [facetLift4,ContinuousLinearMap.sum_apply]

theorem facetProjection_lift4 (u : Dir 4) (z : Point 3) : facetProjection4 u (facetLift4 u z)=z := by
  ext i
  rw [projection_apply,lift_apply,←normalLinear_apply,map_sum]
  simp only [map_smul,smul_eq_mul,normalLinear_apply,frame_orthonormal,mul_ite,mul_one,mul_zero]
  simp

theorem facetLift_tangent4 (u : Dir 4) (z : Point 3) : dot u.val (facetLift4 u z)=0 := by
  rw [lift_apply,←normalLinear_apply,map_sum]
  simp only [map_smul,smul_eq_mul,normalLinear_apply,frame_tangent,mul_zero,Finset.sum_const_zero]

theorem facetLift_projection4 (u : Dir 4) (x : Point 4) :
    facetLift4 u (facetProjection4 u x)=x-dot u.val x • u.val := by
  rw [lift_apply]
  simp only [projection_apply]
  exact eq_sub_of_add_eq' (frame_decomposition u x).symm

theorem facetLift_isometric4 (u : Dir 4) (z w : Point 3) :
    dot (facetLift4 u z) (facetLift4 u w) = dot z w := by
  have flip (x y : Point 4) : dot x y=dot y x := by simp only [dot,mul_comm]
  rw [flip,lift_apply u z,←normalLinear_apply,map_sum]
  simp only [map_smul,smul_eq_mul,normalLinear_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [flip,←projection_apply,facetProjection_lift4]

/-- For the actual four-dimensional orthogonal charts, an arbitrarily small
height perturbation realizes all summands and all of their positive thickenings
on one fan, and every thickened exposed facet has three-dimensional interior. -/
theorem simultaneous_refining_charts4 {ι : Type*} [Fintype ι] (W : Body 4)
    (u : ι → Dir 4) (description : (W : Set (Point 4)) = halfspaceRegion u (fun i => supportFn W (u i)))
    (positive : ∀ i, 0 < supportFn W (u i))
    (facets : ∀ i, ∃ x : Point 4, dot (u i).val x = supportFn W (u i) ∧
      ∀ j, j ≠ i → dot (u j).val x < supportFn W (u j))
    {U : Set (ι → ℝ)} (near : U ∈ 𝓝 (fun i => supportFn W (u i))) :
    ∃ k ∈ U, ∃ V : HalfspaceVertexData u k, (∀ i, 0 < k i) ∧
      ∀ X Y : Body 4, W=X+Y → bodyOnFan u V.vertex k X ∧
        ∀ t : ℝ, 0 < t → let A := X+t • fanVertexHull V.vertex
          bodyOnFan u V.vertex k A ∧ (∀ i, (interior
            (chartBody (facetProjection4 (u i)) (exposedFaceBody (u i) A) : Set (Point 3))).Nonempty) ∧
          ((0 : Point 4) ∈ X → ∀ i, 0 < supportFn A (u i)) := by
  obtain ⟨k,inU,V,pos,strict,summands⟩ := common_fan_for_summands W u description positive facets near
  refine ⟨k,inU,V,pos,fun X Y h => ⟨summands X Y h,fun t pt => ?_⟩⟩
  dsimp only
  refine ⟨(thickened_reference_on_fan V (summands X Y h) pt).1,fun i => ?_,fun zero i => ?_⟩
  · exact thickened_facet_interior V i (facetProjection4 (u i)) (facetLift4 (u i))
      (facetProjection_lift4 _) (facetLift_tangent4 _) (strict i) X pt
  · have lo : 0 ≤ supportFn X (u i) := by simpa [dot] using point_le_support X 0 zero (u i)
    rw [support_add_body,support_scale_body _ _ pt.le,reference_fan_heights]
    exact add_pos_of_nonneg_of_pos lo (mul_pos pt (pos i))

end AFEquality
