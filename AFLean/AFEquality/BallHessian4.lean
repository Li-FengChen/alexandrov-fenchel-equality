import AFEquality.SphereOperator4
import AFEquality.SupportDensity

open Matrix Filter
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

private def dp : Point 4 →L[ℝ] Point 4 →L[ℝ] ℝ :=
  ∑ i : Fin 4, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (ContinuousLinearMap.proj i)

private theorem dp_apply (x y : Point 4) : dp x y = dot x y := by
  simp [dp,dot,ContinuousLinearMap.sum_apply,smul_eq_mul]

private theorem dp_comm (x y : Point 4) : dp x y = dp y x := by
  simp only [dp_apply,dot]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def euclideanRadius (x : Point 4) : ℝ := Real.sqrt (dp x x)

private theorem radC2 {x : Point 4} (hx : dp x x ≠ 0) : ContDiffAt ℝ 2 euclideanRadius x :=
  (dp.contDiff.clm_apply contDiff_id).contDiffAt.sqrt hx

/-- At a nonzero vector, the differential of the radius paired with a
fixed vector satisfies the gradient identity coming from the squared norm. -/
private theorem radius_first {x : Point 4} (hx : dp x x ≠ 0) (w : Point 4) :
    euclideanRadius x * fderiv ℝ euclideanRadius x w = dp x w := by
  have hp : 0 < dp x x := lt_of_le_of_ne
    (by rw [dp_apply]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)) hx.symm
  have hd := (dp.hasFDerivAt.clm_apply (hasFDerivAt_id x)).sqrt hx
  have he := congrArg (fun L : Point 4 →L[ℝ] ℝ => L w) hd.fderiv
  change fderiv ℝ euclideanRadius x w = _ at he
  rw [he]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply,smul_eq_mul,id_eq]
  rw [dp_comm w x]
  unfold euclideanRadius
  field_simp [(Real.sqrt_pos.mpr hp).ne']
  ring

/-- The ball has identity tangential Hessian at every unit direction. Differentiate
radius times its first derivative; the normal term vanishes on tangent vectors. -/
theorem tangentHessian_radius (u : Dir 4) : tangentHessian euclideanRadius u = 1 := by
  have hu : dp u.val u.val = 1 := (dp_apply _ _).trans u.property
  have hne := hu.trans_ne one_ne_zero
  have hr : euclideanRadius u.val = 1 := by simp [euclideanRadius,hu]
  have smooth := radC2 hne
  have hder : DifferentiableAt ℝ (fderiv ℝ euclideanRadius) u.val :=
    (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  ext i j
  let v := sphereFrame u.val i
  let w := sphereFrame u.val j
  have hw : fderiv ℝ euclideanRadius u.val w = 0 := by
    have := radius_first hne w
    simpa only [hr,one_mul,dp_apply,w,frame_tangent] using this
  let g := fun z : Point 4 => fderiv ℝ euclideanRadius z w
  have dg := hder.hasFDerivAt.clm_apply (hasFDerivAt_const w u.val)
  have eqNear : (fun z => euclideanRadius z * g z) =ᶠ[𝓝 u.val] fun z => dp.flip w z := by
    have hc : Continuous (fun z : Point 4 => dp z z) := dp.continuous.clm_apply continuous_id
    filter_upwards [hc.continuousAt.eventually_ne hne] with z hz
    exact radius_first hz w
  have dr := ((smooth.differentiableAt (by norm_num)).hasFDerivAt.mul dg).congr_of_eventuallyEq eqNear.symm
  have he := congrArg (fun L : Point 4 →L[ℝ] ℝ => L v) (dr.unique (dp.flip w).hasFDerivAt)
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.flip_apply,smul_eq_mul,zero_mul,mul_zero,zero_add,add_zero,
    hr,one_mul,hw,map_zero] at he
  change fderiv ℝ (fderiv ℝ euclideanRadius) u.val v w = _
  rw [he,dp_apply]
  change dot (sphereFrame u.val i) (sphereFrame u.val j) = _
  rw [frame_orthonormal]
  rfl

private theorem ambient_radial (K : Body 4) (u : Dir 4) (r : ℝ) :
    ambientSupport K (r • u.val) = supportFn (r • K) u := by
  unfold ambientSupport supportFn
  congr 1
  ext t
  have pair (y : Point 4) : dot (r • u.val) y = dot u.val (r • y) := by
    simp only [← dp_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨r • y,Set.smul_mem_smul_set hy,(pair y).symm⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y,hy,pair y⟩

/-- Identification with the actual support function, in the full ambient space
where derivatives are taken. Agreement just on the sphere would not suffice. -/
theorem ambientSupport_ball {B : Body 4} (hB : isUnitBall B) :
    ambientSupport B = euclideanRadius := by
  funext x
  have nonneg : 0 ≤ dp x x := by rw [dp_apply]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  by_cases hzero : dp x x = 0
  · have hx : x = 0 := by
      ext i
      have h : x i*x i ≤ ∑ j, x j*x j := Finset.single_le_sum
        (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
      change x i = 0
      rw [dp_apply] at hzero
      change ∑ j, x j*x j = 0 at hzero
      nlinarith [sq_nonneg (x i)]
    subst x
    simp [ambientSupport,dot,B.nonempty,euclideanRadius,hzero]
  let r := euclideanRadius x
  have hr : 0 < r := Real.sqrt_pos.mpr (nonneg.lt_of_ne' hzero)
  have hrs : r^2 = dp x x := Real.sq_sqrt nonneg
  have unit : dot (r⁻¹ • x) (r⁻¹ • x) = 1 := by
    simp only [← dp_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [← hrs]; field_simp; ring
  let u : Dir 4 := ⟨r⁻¹ • x,unit⟩
  have he : r • u.val = x := by
    change r • (r⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hr.ne',one_smul]
  calc
    ambientSupport B x = ambientSupport B (r • u.val) := congrArg _ he.symm
    _ = supportFn (r • B) u := ambient_radial B u r
    _ = r := by rw [support_scale_body B r hr.le,unitBall_support hB,mul_one]

theorem ballSupport_C2 {B : Body 4} (hB : isUnitBall B) (u : Dir 4) :
    ContDiffAt ℝ 2 (ambientSupport B) u.val := by
  rw [ambientSupport_ball hB]
  apply radC2
  rw [dp_apply,u.property]; norm_num

theorem tangentHessian_unitBall {B : Body 4} (hB : isUnitBall B) (u : Dir 4) :
    tangentHessian (ambientSupport B) u = 1 := by
  rw [ambientSupport_ball hB,tangentHessian_radius]

end AFEquality
