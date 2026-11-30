import AFEquality.AbsoluteMoment4
import AFEquality.BallOperator4
import AFEquality.SphereMoment4

open MeasureTheory Filter
noncomputable section
namespace AFEquality.SmoothPair4

/-- Even for the ball, the Schwarz premise in the former all-ambient interface
fails for every coefficient. Restricting the ambient Hessian requires the
positive one-homogeneous representative of a spherical function. -/
theorem ambient_schwarz_counterexample :
    ∃ F : Point 4 → ℝ, SphereC2 F ∧ (∀ u : Dir 4, F u.val = balls.ref u.val) ∧
      ∀ k : ℝ, (2*(balls.smoothQ F balls.ref)^2/balls.smoothQ balls.ref balls.ref -
        balls.smoothQ F F)*k < (balls.smoothQ F balls.ref)^2 := by
  let O : Point 4 → ℝ := fun _ => 1
  let F : Point 4 → ℝ := fun x => (2:ℝ) • balls.ref x + (-1:ℝ) • O x
  have smoothO : SphereC2 O := fun _ => contDiffAt_const
  have R (u : Dir 4) : balls.ref u.val = 1 := unitBall_support (euclideanBall_isUnit 4) u
  have opR (u : Dir 4) : balls.operator balls.ref u = 1 :=
    (sphereOperator_reference (balls.firstCurvature u) (balls.secondCurvature u)).trans (R u)
  have opO (u : Dir 4) : balls.operator O u = 0 := by
    rw [ballOperator_trace]
    simp [tangentHessian,O,Matrix.trace]
  have f1 (u : Dir 4) : F u.val = 1 := by norm_num [F,O,R,smul_eq_mul]
  have opF (u : Dir 4) : balls.operator F u = 2 := by
    rw [show balls.operator F u = _ from
      balls.operator_linear_combination balls.firstC2 smoothO 2 (-1) u,opR,opO]
    norm_num
  let m := ∫ u, balls.weight u ∂sphereArea 4
  have pos : 0 < m := by
    letI := sphereArea_open_pos4
    apply lt_of_le_of_ne (integral_nonneg (fun u => (balls.weight_positive u).le))
    intro h
    have ae := (integral_eq_zero_iff_of_nonneg (fun u => (balls.weight_positive u).le)
      (sphere_integrable _ balls.weight_continuous)).mp h.symm
    have eq := Measure.eq_of_ae_eq ae balls.weight_continuous continuous_const
    let e : Dir 4 := ⟨Pi.single 0 1,by classical simp [dot,Pi.single_apply]⟩
    exact (balls.weight_positive e).ne' (congrFun eq e)
  have rr : balls.smoothQ balls.ref balls.ref = m := by
    rw [smoothQ,balls.integrate_weighted]
    simp only [m,R,opR,mul_one]
  have fr : balls.smoothQ F balls.ref = m := by
    rw [smoothQ,balls.integrate_weighted]
    simp only [m,f1,opR,mul_one]
  have ff : balls.smoothQ F F = m*2 := by
    rw [smoothQ,balls.integrate_weighted]
    simp only [m,f1,opF,one_mul,integral_mul_const]
  refine ⟨F,fun u => ((balls.firstC2 u).const_smul (2:ℝ)).add
    ((smoothO u).const_smul (-1:ℝ)),fun u => (f1 u).trans (R u).symm,?_⟩
  intro k
  rw [fr,ff,rr,show 2*m^2/m-m*2=0 by field_simp; ring,zero_mul]
  exact sq_pos_of_pos pos

end AFEquality.SmoothPair4
