import AFEquality.ConeJacobian4

open Set Filter
open scoped Topology
noncomputable section
namespace AFEquality

section Scaling
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem deriv_at_scale {F : Point 4 → V} {L : Point 4 →L[ℝ] V}
    (hom : ∀ r : ℝ, 0 < r → ∀ z, F (r • z) = r • F z)
    {x : Point 4} (d : HasFDerivAt F L x) {r : ℝ} (hr : 0 < r) : HasFDerivAt F L (r • x) := by
  let S := r⁻¹ • ContinuousLinearMap.id ℝ (Point 4)
  have hx : S (r • x) = x := by simp [S,hr.ne']
  have hd : HasFDerivAt F L (S (r • x)) := hx.symm ▸ d
  have e := (hd.comp (r • x) S.hasFDerivAt).const_smul r
  have near : F =ᶠ[𝓝 (r • x)] (fun z => r • (F ∘ S) z) := by
    apply Eventually.of_forall
    intro z
    simp [S,Function.comp_def,hom _ (inv_pos.mpr hr),hr.ne']
  have hL : r • L.comp S = L := by
    ext z
    simp [S,hr.ne']
  exact hL ▸ e.congr_of_eventuallyEq near

/-- Even at a point of nondifferentiability the default Fréchet derivative
respects scaling, since differentiability is equivalent along each open ray. -/
theorem fderiv_homogeneous_ray {F : Point 4 → V}
    (hom : ∀ r : ℝ, 0 < r → ∀ z, F (r • z) = r • F z) {r : ℝ} (hr : 0 < r) (x : Point 4) :
    fderiv ℝ F (r • x) = fderiv ℝ F x := by
  by_cases hx : DifferentiableAt ℝ F x
  · exact (deriv_at_scale hom hx.hasFDerivAt hr).fderiv
  · have hn : ¬ DifferentiableAt ℝ F (r • x) := by
      intro h
      have e := (deriv_at_scale hom h.hasFDerivAt (inv_pos.mpr hr)).differentiableAt
      exact hx (by simpa [smul_smul,hr.ne'] using e)
    rw [fderiv_zero_of_not_differentiableAt hx,fderiv_zero_of_not_differentiableAt hn]

end Scaling

theorem support_positive_homogeneous (K : Body 4) (r : ℝ) (hr : 0 < r) (x : Point 4) :
    ambientSupport K (r • x) = r • ambientSupport K x := by
  obtain ⟨p,hp,ep⟩ := ambient_support_attained K x
  obtain ⟨q,hq,eq⟩ := ambient_support_attained K (r • x)
  have h := ambient_support_ge K hp (r • x)
  have k := ambient_support_ge K hq x
  rw [←eq,←pointFunctional_apply,map_smul,map_smul,pointFunctional_apply p x,ep] at h
  rw [←eq,←pointFunctional_apply,map_smul]
  exact le_antisymm (mul_le_mul_of_nonneg_left k hr.le) h

theorem supportCone_homogeneous (K : Body 4) (r : ℝ) (hr : 0 < r) (x : Point 4) :
    supportCone K (r • x) = r • supportCone K x := by
  simp only [supportCone,supportGradient,support_positive_homogeneous _ _ hr,
    fderiv_homogeneous_ray (support_positive_homogeneous K) hr,smul_smul,smul_eq_mul]

theorem supportCone_diff_unit {K : Body 4} {u : Dir 4}
    (hc : ContDiffAt ℝ 2 (ambientSupport K) u.val) : DifferentiableAt ℝ (supportCone K) u.val := by
  apply DifferentiableAt.smul ((ballSupport_C2 (euclideanBall_isUnit 4) u).differentiableAt (by norm_num))
  exact supportGradient_differentiableAt hc

theorem supportCone_deriv_ray {K : Body 4} {u : Dir 4}
    (hc : ContDiffAt ℝ 2 (ambientSupport K) u.val) {r : ℝ} (hr : 0 < r) :
    HasFDerivAt (supportCone K) (fderiv ℝ (supportCone K) u.val) (r • u.val) :=
  deriv_at_scale (supportCone_homogeneous K) (supportCone_diff_unit hc).hasFDerivAt hr

theorem supportCone_jacobian_ray {K : Body 4} {u : Dir 4}
    (hc : ContDiffAt ℝ 2 (ambientSupport K) u.val) {r : ℝ} (hr : 0 < r) :
    LinearMap.det (fderiv ℝ (supportCone K) (r • u.val)).toLinearMap =
      supportFn K u * (tangentHessian (ambientSupport K) u).det := by
  rw [(supportCone_deriv_ray hc hr).fderiv,supportCone_jacobian hc]

end AFEquality
