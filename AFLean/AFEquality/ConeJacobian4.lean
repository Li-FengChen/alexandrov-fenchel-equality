import AFEquality.SupportBoundary4

open Matrix MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

/-- Cone over the inverse Gauss parametrization; the scalar factor is |x|. -/
def supportCone (K : Body 4) (x : Point 4) : Point 4 :=
  ambientSupport (euclideanBall 4) x • supportGradient K x

private theorem radius_deriv_unit (u : Dir 4) : HasFDerivAt (ambientSupport (euclideanBall 4))
    (pointFunctional u.val) u.val := by
  have hd := (ballSupport_C2 (euclideanBall_isUnit 4) u).differentiableAt (by norm_num)
  have hm : u.val ∈ euclideanBall 4 := (euclideanBall_isUnit _ _).2 u.property.le
  have he : dot u.val u.val = ambientSupport (euclideanBall 4) u.val :=
    u.property.trans (unitBall_support (euclideanBall_isUnit 4) u).symm
  rw [← support_derivative_at_contact hm he hd]
  exact hd.hasFDerivAt

theorem supportGradient_differentiableAt {K : Body 4} {x : Point 4} (hc : ContDiffAt ℝ 2 (ambientSupport K) x) :
    DifferentiableAt ℝ (supportGradient K) x := by
  apply differentiableAt_pi.mpr
  intro i
  exact ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).clm_apply
    (differentiableAt_const (Pi.single i 1 : Point 4))

/-- Coordinate-free entries of the derivative in any two ambient directions. -/
theorem supportCone_derivative {K : Body 4} {u : Dir 4} (hc : ContDiffAt ℝ 2 (ambientSupport K) u.val)
    (v w : Point 4) :
    dot w (fderiv ℝ (supportCone K) u.val v) =
    dot v u.val * (fderiv ℝ (ambientSupport K) u.val w) +
      fderiv ℝ (fderiv ℝ (ambientSupport K)) u.val v w := by
  let F := ambientSupport K
  let ρ := ambientSupport (euclideanBall 4)
  have hu : ρ u.val = 1 := unitBall_support (euclideanBall_isUnit 4) u
  have r := radius_deriv_unit u
  have hcone := r.differentiableAt.smul (supportGradient_differentiableAt hc)
  let l := pointFunctional w
  have ident (y : Point 4) : l (supportCone K y) = ρ y * (fderiv ℝ F y w) := by
    rw [supportCone,map_smul]
    change _ * pointFunctional w (dualPoint _) = _
    rw [pointFunctional_apply]
    have hs (a b : Point 4) : dot a b = dot b a := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hs _ w,dot_dualPoint]
  have h₂ := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have deriv := r.mul (h₂.hasFDerivAt.clm_apply (hasFDerivAt_const w u.val))
  have same := (l.hasFDerivAt.comp u.val hcone.hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => (ident y).symm)
  have e := congrArg (fun L : Point 4 →L[ℝ] ℝ => L v) (same.unique deriv)
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply,ContinuousLinearMap.flip_apply,
    zero_add,add_zero,id_eq,smul_eq_mul,mul_zero,zero_mul,map_zero] at e
  change pointFunctional w (fderiv ℝ (supportCone K) u.val v) = _ at e
  rw [pointFunctional_apply] at e
  rw [show dot w (fderiv ℝ (supportCone K) u.val v) =
      dot (fderiv ℝ (supportCone K) u.val v) w from Finset.sum_congr rfl fun _ _ => mul_comm _ _,e]
  change ρ u.val * _ + _ * pointFunctional u.val v = _
  rw [hu,one_mul,pointFunctional_apply]
  ring

private def frame4 (u : Dir 4) : Fin 4 → Point 4 := Fin.cons u.val (sphereFrame u.val)

private theorem frame4_orth (u : Dir 4) (i j : Fin 4) :
    dot (frame4 u i) (frame4 u j) = if i = j then 1 else 0 := by
  refine Fin.cases ?_ (fun k => ?_) i
  · refine Fin.cases ?_ (fun l => ?_) j
    · simpa [frame4] using u.property
    · simp [frame4,frame_tangent,Ne.symm (Fin.succ_ne_zero l)]
  · refine Fin.cases ?_ (fun l => ?_) j
    · have e : dot (sphereFrame u.val k) u.val = dot u.val (sphereFrame u.val k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      simp [frame4,e,frame_tangent]
    · simp [frame4,frame_orthonormal]

/-- Express a real linear endomorphism in the orthonormal frame and take its
determinant without assuming any orientation of the chosen frame. -/
private theorem det_frame (u : Dir 4) (L : Point 4 →ₗ[ℝ] Point 4) :
    Matrix.det (fun i j => dot (frame4 u i) (L (frame4 u j))) =
    LinearMap.det L := by
  let U : Matrix (Fin 4) (Fin 4) ℝ := frame4 u
  let M := LinearMap.toMatrix' L
  have gram : U * U.transpose = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact frame4_orth u i j
  have he (x : Point 4) : M.mulVec x = L x := by
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  have mat : ((fun i j => dot (frame4 u i) (L (frame4 u j))) : Matrix (Fin 4) (Fin 4) ℝ) =
      U * (M * U.transpose) := by
    ext i j
    rw [← he]
    rfl
  have du := congrArg Matrix.det gram
  rw [det_mul,det_transpose,det_one] at du
  rw [mat,det_mul,det_mul,det_transpose,show U.det*(M.det*U.det) = (U.det*U.det)*M.det by ring,
      du,one_mul,LinearMap.det_toMatrix']

/-- The true Euclidean Jacobian of the cone map at every unit direction. -/
theorem supportCone_jacobian {K : Body 4} {u : Dir 4}
    (hc : ContDiffAt ℝ 2 (ambientSupport K) u.val) :
    LinearMap.det (fderiv ℝ (supportCone K) u.val).toLinearMap =
      supportFn K u * (tangentHessian (ambientSupport K) u).det := by
  let L := fderiv ℝ (supportCone K) u.val
  let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j => dot (frame4 u i) (L (frame4 u j))
  have entry (i j : Fin 4) : M i j = dot (frame4 u j) u.val *
      fderiv ℝ (ambientSupport K) u.val (frame4 u i) +
      fderiv ℝ (fderiv ℝ (ambientSupport K)) u.val (frame4 u j) (frame4 u i) :=
    supportCone_derivative hc _ _
  have tangent (i : Fin 3) : dot (sphereFrame u.val i) u.val = 0 := by
    rw [show dot (sphereFrame u.val i) u.val = dot u.val (sphereFrame u.val i) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _,frame_tangent]
  have top : M 0 0 = supportFn K u := by
    rw [entry]
    simp [frame4,u.property,support_hessian_radial hc,support_euler (hc.differentiableAt (by norm_num)),
      ambientSupport_dir]
  have off (j : Fin 3) : M 0 j.succ = 0 := by
    rw [entry]
    simp [frame4,tangent,support_hessian_radial hc]
  have minor : M.submatrix Fin.succ Fin.succ = (tangentHessian (ambientSupport K) u).transpose := by
    ext i j
    change M i.succ j.succ = _
    rw [entry]
    simp [frame4,tangent,tangentHessian]
  rw [← det_frame u L.toLinearMap]
  change M.det = _
  rw [det_succ_row_zero,Fin.sum_univ_succ]
  simp [off,top,minor]

end AFEquality
