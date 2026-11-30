import AFEquality.PolarizedFacetRows

open Set Filter Metric
open scoped BigOperators Pointwise Topology NNReal
noncomputable section
namespace AFEquality

theorem body_dilation_continuous {n : ℕ} (X : Body n) : Continuous (fun t : ℝ => t • X) := by
  obtain ⟨M,pm,bd⟩ := X.isBounded.exists_pos_norm_le
  have est (t s : ℝ) : dist (t • X) (s • X) ≤ dist t s*M := by
    have near (a b : ℝ) (x : Point n) (hx : x ∈ X) : dist (a • x) (b • x)≤dist a b*M := by
      rw [dist_eq_norm,←sub_smul,norm_smul,←dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (bd x hx) dist_nonneg
    rw [←ConvexBody.hausdorffDist_coe]
    apply hausdorffDist_le_of_mem_dist (mul_nonneg dist_nonneg pm.le)
    · rintro _ ⟨x,hx,rfl⟩; exact ⟨s • x,⟨x,hx,rfl⟩,near t s x hx⟩
    · rintro _ ⟨x,hx,rfl⟩; exact ⟨t • x,⟨x,hx,rfl⟩,by simpa only [dist_comm s t] using near s t x hx⟩
  apply continuous_iff_continuousAt.mpr
  intro s; rw [Metric.continuousAt_iff]
  intro e ep
  exact ⟨e/M,div_pos ep pm,fun t ht => (est t s).trans_lt ((lt_div_iff₀ pm).mp ht)⟩

theorem positive_scalars_add_body {n : ℕ} (X : Body n) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    (a+b) • X=a • X+b • X := by
  let x : ℝ≥0 := ⟨a,ha⟩
  let y : ℝ≥0 := ⟨b,hb⟩
  exact add_smul x y X

open private AFEquality.derivative_from_increments AFEquality.constant_right_increment from AFEquality.PolarizedFacetRows in
/-- Integrating the constant right derivative of the polarized volume on
[0,1] gives an actual finite difference at the upper endpoint. -/
theorem mixed_increment_on_shared_rows {m d : ℕ} (area : ∀ C : Fin m → Body (m+2), areaFamily C)
    (W X : Body (m+3)) (A : Fin (m+2) → Body (m+3)) (u : Fin d → Dir (m+3))
    (rows : (W : Set (Point (m+3)))=halfspaceRegion u (fun i => supportFn W (u i)))
    (pos : ∀ i,0<supportFn W (u i))
    (witness : ∀ i,∃ p : Point (m+3),dot (u i).val p=supportFn W (u i) ∧
      ∀ j,j≠i → dot (u j).val p<supportFn W (u j))
    {e : ℝ} (he : 0<e)
    (cover : ∀ (s : ℝ),s ∈ Ico 0 1 → ∀ J : Finset (Fin (m+2)),
      ∃ (R : Body (m+3)) (k : ℝ),0<k ∧ (e • W+((∑ j ∈ J,A j)+s • X))+R=k • W) :
    bodyDifference A (fun T => realVolume (e • W+T+X)-realVolume (e • W+T)) =
      ∑ i,supportFn X (u i)*bodyDifference (fun j => facetChartHom (u i) (A j)) realVolume := by
  classical
  let b (J : Finset (Fin (m+2))) := ∑ j ∈ J,A j
  let f (J : Finset (Fin (m+2))) (s : ℝ) := realVolume (e • W+(b J+s • X))
  let g (s : ℝ) := bodyDifference A (fun T => realVolume (e • W+(T+s • X)))
  let v (J : Finset (Fin (m+2))) (s : ℝ) := ∑ i,supportFn X (u i)*
    realVolume (facetChartHom (u i) (e • W+(b J+s • X)))
  have cont (J) : Continuous (f J) :=
    (realVolume_continuous _).comp (continuous_const.add (continuous_const.add (body_dilation_continuous X)))
  have cg : Continuous g := by
    unfold g bodyDifference
    exact continuous_finset_sum _ (fun J _ => continuous_const.mul (cont J))
  have der (J) (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : HasDerivWithinAt (f J) (v J s) (Ici s) s := by
    obtain ⟨R,k,hk,total⟩ := cover s hs J
    have dv := shared_rows_variation W (b J+s • X) R X u rows pos witness he hk total
    apply AFEquality.derivative_from_increments
    apply dv.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0<t := ht
    dsimp only [f]
    simp only [positive_scalars_add_body X s t hs.1 ht.le,add_assoc]
  let H := ∑ i,supportFn X (u i)*bodyDifference (fun j => facetChartHom (u i) (A j)) realVolume
  have slope (s) (hs : s ∈ Ico (0:ℝ) 1) : HasDerivWithinAt g H (Ici s) s := by
    have sum := HasDerivWithinAt.sum (u := (Finset.univ : Finset (Fin (m+2))).powerset)
      (fun J _ => (der J s hs).const_mul ((-1:ℝ)^(m+2-J.card)))
    have val : (∑ J ∈ (Finset.univ : Finset (Fin (m+2))).powerset,
        (-1:ℝ)^(m+2-J.card)*v J s)=H := by
      simp only [v,b,show ∀ T : Body (m+3), e • W+(T+s • X)=(e • W+s • X)+T from
        fun T => by rw [add_assoc,add_comm (s • X)]]
      exact polarized_facet_rows area A u X (e • W+s • X)
    rw [val] at sum
    exact sum
  have eq := AFEquality.constant_right_increment g H cg.continuousOn slope
  rw [bodyDifference_sub]
  have z : (0:ℝ) • X=0 := SetLike.ext' (Set.zero_smul_set X.nonempty)
  simpa only [g,one_smul,z,add_zero,add_assoc] using eq

end AFEquality
