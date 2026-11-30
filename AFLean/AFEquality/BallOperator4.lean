import AFEquality.SphereEllipticity4

open Matrix
noncomputable section
namespace AFEquality

private theorem disc3_two_id (A : Mat3) : disc3 A 1 1 = A.trace / 3 := by
  simp [disc3,Matrix.det_fin_three,Matrix.add_apply,Matrix.one_apply,Matrix.trace,Fin.sum_univ_three]
  ring

/-- The pointwise operator for two actual balls is the normalized trace of
the restricted Hessian. This identifies the differential expression at the
end of the replacement chain. -/
theorem ballOperator_trace (F : Point 4 → ℝ) (u : Dir 4) :
    SmoothPair4.balls.operator F u = (tangentHessian F u).trace / 3 := by
  change ambientSupport (euclideanBall 4) u.val *
    disc3 _ (tangentHessian (ambientSupport (euclideanBall 4)) u)
      (tangentHessian (ambientSupport (euclideanBall 4)) u) /
    disc3 (tangentHessian (ambientSupport (euclideanBall 4)) u)
      (tangentHessian (ambientSupport (euclideanBall 4)) u)
      (tangentHessian (ambientSupport (euclideanBall 4)) u) = _
  rw [ambientSupport_dir,unitBall_support (euclideanBall_isUnit 4),
    tangentHessian_unitBall (euclideanBall_isUnit 4),disc3_two_id,disc3_two_id]
  norm_num

/-- A quadratic test isolates the second-order coefficient at a point. -/
theorem tangentHessian_halfSquare (l : Point 4 →L[ℝ] ℝ) (u : Dir 4) :
    tangentHessian (fun x => (1/2:ℝ) • (l x*l x)) u =
      vecMulVec (fun i => l (sphereFrame u.val i)) (fun i => l (sphereFrame u.val i)) := by
  have first (x : Point 4) :
      fderiv ℝ (fun z => (1/2:ℝ) • (l z*l z)) x = (l.smulRight l) x := by
    rw [((l.hasFDerivAt.mul l.hasFDerivAt).const_smul (1/2:ℝ)).fderiv]
    ext w
    simp [smul_eq_mul]
    ring
  ext i j
  unfold tangentHessian
  rw [funext first]
  simp [ContinuousLinearMap.fderiv,vecMulVec,smul_eq_mul]

/-- At u, take the covector with prescribed orthonormal tangent components and
zero normal component. The quadratic test has value and first jet zero at u. -/
def tangentCovector (u : Dir 4) (ξ : Point 3) : Point 4 →L[ℝ] ℝ :=
  ∑ i : Fin 3, ξ i • (∑ j : Fin 4, sphereFrame u.val i j • ContinuousLinearMap.proj j)

private theorem covector_pair (u : Dir 4) (ξ : Point 3) (v : Point 4) :
    tangentCovector u ξ v = ∑ i, ξ i * dot (sphereFrame u.val i) v := by
  simp [tangentCovector,ContinuousLinearMap.sum_apply,dot,smul_eq_mul]

theorem covector_frame (u : Dir 4) (ξ : Point 3) (j : Fin 3) :
    tangentCovector u ξ (sphereFrame u.val j) = ξ j := by
  rw [covector_pair]
  simp only [frame_orthonormal,mul_ite,mul_one,mul_zero]
  simp

theorem covector_normal (u : Dir 4) (ξ : Point 3) : tangentCovector u ξ u.val = 0 := by
  rw [covector_pair]
  apply Finset.sum_eq_zero
  intro i _
  have hs : dot (sphereFrame u.val i) u.val = dot u.val (sphereFrame u.val i) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hs,frame_tangent,mul_zero]

theorem symbol_from_quadratic (P : SmoothPair4) (u : Dir 4) (ξ : Point 3) :
    P.operator (fun y => (1/2:ℝ) • (tangentCovector u ξ y * tangentCovector u ξ y)) u =
      P.principalSymbol u ξ := by
  unfold SmoothPair4.operator sphereOperator SmoothPair4.principalSymbol
  rw [tangentHessian_halfSquare]
  simp only [covector_frame]
  rfl

end AFEquality
