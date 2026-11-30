import AFEquality.SharedFacetRows

open Set Filter
open scoped Pointwise BigOperators Topology
noncomputable section
namespace AFEquality

open private AFEquality.translated_facet_area from AFEquality.FacetAreaBalance in
theorem charted_facet_translate {n : ℕ} (Y : Body (n+1)) (a : Point (n+1)) (u : Dir (n+1)) :
    realVolume (chartBody (euclideanFacetFrame u).projection (exposedFaceBody u (pointBody a+Y)))=
      realVolume (chartBody (euclideanFacetFrame u).projection (exposedFaceBody u Y)) := by
  exact AFEquality.translated_facet_area a Y u

/-- The normals of W work for the variation at eW+T when this body is
also a Minkowski summand of kW. The other summand and T need not contain zero. -/
theorem shared_rows_variation {n d : ℕ} (W T R X : Body (n+1)) (u : Fin d → Dir (n+1))
    (rows : (W : Set (Point (n+1)))=halfspaceRegion u (fun i => supportFn W (u i)))
    (pos : ∀ i,0<supportFn W (u i))
    (witness : ∀ i,∃ p : Point (n+1),dot (u i).val p=supportFn W (u i) ∧
      ∀ j,j≠i → dot (u j).val p<supportFn W (u j)) {e k : ℝ}
    (he : 0<e) (hk : 0<k) (sum : (e • W+T)+R=k • W) :
    Tendsto (fun t : ℝ => (realVolume ((e • W+T)+t • X)-realVolume (e • W+T))/t) (𝓝[>] 0)
      (𝓝 (∑ i,supportFn X (u i)*realVolume (chartBody (euclideanFacetFrame (u i)).projection
        (exposedFaceBody (u i) (e • W+T))))) := by
  obtain ⟨p,hp⟩ := T.nonempty
  let T' := pointBody (-p)+T
  let Y := e • W+T'
  have tr : Y=pointBody (-p)+(e • W+T) := add_left_comm ..
  have cancel : pointBody (-p)+pointBody p=0 := by
    apply SetLike.coe_injective
    change ({-p} : Set (Point (n+1)))+{p}={0}
    rw [singleton_add_singleton,neg_add_cancel]
  have total : Y+(pointBody p+R)=k • W := by
    rw [tr,←sum]
    calc
      _ = (pointBody (-p)+pointBody p)+((e • W+T)+R) := by simp only [add_assoc,add_left_comm,add_comm]
      _ = _ := by rw [cancel,zero_add]
  have sys := summand_halfspaces W Y (pointBody p+R) u rows hk total
  have zero : (0 : Point (n+1)) ∈ T' := ⟨-p,rfl,p,hp,neg_add_cancel p⟩
  have positive (i) : 0<supportFn Y (u i) := by
    rw [support_add_body,support_scale_body _ _ he.le]
    have lo : 0≤supportFn T' (u i) := by simpa [dot] using dot_normal_upper T' zero (u i)
    exact add_pos_of_pos_of_nonneg (mul_pos he (pos i)) lo
  have derivative := first_variation_arbitrary_test Y u sys positive (sum_strict_facet_rows W T' u he witness) X
  rw [tr] at derivative
  simp only [add_assoc (pointBody (-p)),translate_volume,charted_facet_translate] at derivative
  exact derivative

end AFEquality
