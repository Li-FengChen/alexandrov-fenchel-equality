import AFEquality.RadialComparison4

open MeasureTheory Metric Set Filter Matrix
open scoped Topology
noncomputable section
namespace AFEquality

theorem support_pos_interior4 {K : Body 4} (hk : (K : Set (Point 4)) ∈ 𝓝 0) (u : Dir 4) :
    0 < supportFn K u := by
  have hn : ∀ᶠ s : ℝ in 𝓝 0, s • u.val ∈ (K : Set (Point 4)) := by
    apply (continuous_id.smul continuous_const).continuousAt.tendsto.eventually
    simpa using hk
  obtain ⟨r,hr,hr0⟩ := ((hn.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  have eq : dot (r • u.val) u.val = r := by
    calc
      _ = r * dot u.val u.val := by simp [dot,Finset.mul_sum,smul_eq_mul,mul_assoc]
      _ = r := by rw [u.property,mul_one]
  exact hr0.trans_le (eq ▸ point_le_support K _ hr u)

/-- A supporting plane bounds the radial length of L on every contact ray of K. -/
theorem support_ratio_volume_bound4 {K L : Body 4} (hk : (K : Set (Point 4)) ∈ 𝓝 0)
    (hl : (L : Set (Point 4)) ∈ 𝓝 0) (hc : SphereC2 (ambientSupport K))
    (normals : Function.Injective (fun u : Dir 4 => supportGradient K u.val)) :
    4 * realVolume L ≤ ∫ u, (supportFn L u / supportFn K u)^4 *
      (supportFn K u * (tangentHessian (ambientSupport K) u).det) ∂sphereArea 4 := by
  rw [relative_radial_volume4 hk hl hc normals]
  let p := fun u : Dir 4 => supportGradient K u.val
  let γ := fun u : Dir 4 => gauge (L : Set (Point 4)) (p u)
  have cg : Continuous γ := (continuous_gauge L.convex hl).comp
    (continuous_iff_continuousAt.mpr fun u => (supportGradient_differentiableAt (hc u)).continuousAt.comp
      continuous_subtype_val.continuousAt)
  have contact (u : Dir 4) : dot u.val (p u) = supportFn K u :=
    ((contact_iff_gradient ((hc u).differentiableAt (by norm_num)) _).mpr rfl).2
  have positive (u : Dir 4) : 0 < γ u := by
    apply (gauge_pos (absorbent_nhds_zero hl) (NormedSpace.isVonNBounded_of_isBounded ℝ L.isBounded)).mpr
    intro e
    have bad := contact u
    simp [e,dot] at bad
    linarith [support_pos_interior4 hk u]
  have cwt := (supportFn_continuous K).mul (tangentHessian_continuous hc).matrix_det
  apply integral_mono (sphere_integrable _ (((cg.inv₀ fun u => (positive u).ne').pow 4).mul cwt))
    (sphere_integrable _ ((((supportFn_continuous L).div (supportFn_continuous K)
      fun u => (support_pos_interior4 hk u).ne').pow 4).mul cwt))
  intro u
  have bz : (γ u)⁻¹ • p u ∈ L := by
    change _ ∈ (L : Set (Point 4))
    rw [←L.isCompact.isClosed.closure_eq]
    apply (gauge_le_one_iff_mem_closure L.convex hl).mp
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr (positive u).le)]
    change (γ u)⁻¹ * γ u ≤ 1
    rw [inv_mul_cancel₀ (positive u).ne']
  have h := point_le_support L _ bz u
  have ep : dot ((γ u)⁻¹ • p u) u.val = (γ u)⁻¹ * supportFn K u := by
    rw [←contact]
    simp [dot,Finset.mul_sum,smul_eq_mul,mul_assoc,mul_comm (u.val _) _]
  change (γ u)⁻¹^4 * _ ≤ _
  rw [ep] at h
  apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (positive u).le)
    ((le_div_iff₀ (support_pos_interior4 hk u)).mpr h) 4)
  apply mul_nonneg (support_pos_interior4 hk u).le
  have hp := tangentHessian_support_posSemidef (hc u)
  rw [←hp.sqrt_mul_self,Matrix.det_mul]; exact mul_self_nonneg _

namespace C2Body4

/-- The classical first-variation integrand bounds the actual right derivative
from above. K has unique normals and 0 lies in its interior; W contains 0. -/
theorem firstVariation_upper (K W : C2Body4) (hk : (K.val : Set (Point 4)) ∈ 𝓝 0)
    (hw : (0 : Point 4) ∈ W.val)
    (normals : Function.Injective (fun u : Dir 4 => supportGradient K.val u.val)) :
    4 * mixedQ (m := 2) ![K.val,K.val] W.val K.val ≤ form W K K K := by
  let b := fun u : Dir 4 => supportFn W.val u / supportFn K.val u
  let wt := fun u : Dir 4 => supportFn K.val u * (K.H u).det
  have cb : Continuous b := (supportFn_continuous _).div (supportFn_continuous _)
    (fun u => (support_pos_interior4 hk u).ne')
  have cw : Continuous wt := (supportFn_continuous _).mul (tangentHessian_continuous K.smooth).matrix_det
  let J := fun p : ℝ × Dir 4 => ((4:ℝ)*b p.2+6*p.1*(b p.2)^2+
    4*p.1^2*(b p.2)^3+p.1^3*(b p.2)^4)*wt p.2
  have cont : Continuous J := by dsimp only [J]; fun_prop
  let G : C(ℝ,C(Dir 4,ℝ)) := ContinuousMap.curry ⟨J,cont⟩
  have lim := ((continuous_sphere_integral (sphereArea 4)).comp G.continuous).continuousAt (x := (0:ℝ))
  have deriv := (volume_ray_derivative K W).mono (show Ioi (0:ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self)
  have left := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp deriv
  have est (t : ℝ) (ht : 0 < t) : 4 * slope (fun s : ℝ => realVolume (K.val+s • W.val)) 0 t ≤
      ∫ u, G t u ∂sphereArea 4 := by
    let L := K.val + t • W.val
    have hl : (L : Set (Point 4)) ∈ 𝓝 0 := mem_of_superset hk (fun x hx => by
      have z : t • (0:Point 4) ∈ t • W.val := Set.smul_mem_smul_set hw
      exact ⟨x,hx,_,z,by simp⟩)
    have h := support_ratio_volume_bound4 hk hl K.smooth normals
    have ident : (∫ u, (supportFn L u/supportFn K.val u)^4*wt u ∂sphereArea 4) =
        4*realVolume K.val+t*(∫ u, G t u ∂sphereArea 4) := by
      rw [realVolume_support_det K.val K.smooth,←integral_const_mul,←integral_add
        (sphere_integrable _ cw) (sphere_integrable _ (continuous_const.mul (G t).continuous))]
      apply integral_congr_ae (Eventually.of_forall fun u => ?_)
      change (supportFn (K.val+t • W.val) u / supportFn K.val u)^4 * wt u = wt u + t*J (t,u)
      rw [support_add_body,support_scale_body _ _ ht.le]
      dsimp only [J,b]
      field_simp [(support_pos_interior4 hk u).ne']; ring
    change 4*realVolume L ≤ ∫ u, (supportFn L u/supportFn K.val u)^4*wt u ∂sphereArea 4 at h
    rw [ident] at h
    rw [slope_def_field]
    have z : (0:ℝ) • W.val = 0 := SetLike.ext' (Set.zero_smul_set W.val.nonempty)
    simp only [sub_zero,z,add_zero]
    rw [←mul_div_assoc,div_le_iff₀ ht]
    dsimp [L] at h
    linarith only [h]
  change Tendsto _ (𝓝[>] (0:ℝ)) _ at left
  have h := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := (4:ℝ))).mul left)
    (lim.tendsto.mono_left nhdsWithin_le_nhds) (by filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht using est t ht)
  have eq : (∫ u, G 0 u ∂sphereArea 4) = 4*form W K K K := by
    unfold form
    rw [←integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall fun u => ?_)
    change J (0,u) = _
    have det (H : Mat3) : disc3 H H H = H.det := by simp only [disc3,det_fin_three,Matrix.add_apply]; ring
    rw [det]
    dsimp [J,b,wt]; field_simp [(support_pos_interior4 hk u).ne']; ring
  change 4*(4 * mixedQ (m := 2) ![K.val,K.val] W.val K.val) ≤ ∫ u, G 0 u ∂sphereArea 4 at h
  linarith only [h,eq]

end C2Body4
end AFEquality
