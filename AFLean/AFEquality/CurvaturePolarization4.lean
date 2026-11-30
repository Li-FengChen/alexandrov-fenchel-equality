import AFEquality.SmoothSupport4

open MeasureTheory Matrix Set
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

theorem ambientSupport_add (K L : Body 4) :
    ambientSupport (K+L) = fun x => ambientSupport K x + ambientSupport L x := by
  funext x
  have lin (p q : Point 4) : dot x (p+q) = dot x p + dot x q := by
    simp [dot,mul_add,Finset.sum_add_distrib]
  obtain ⟨p,hp,ep⟩ := ambient_support_attained K x
  obtain ⟨q,hq,eq⟩ := ambient_support_attained L x
  obtain ⟨_,⟨j,hj,k,hk,rfl⟩,em⟩ := ambient_support_attained (K+L) x
  apply le_antisymm
  · rw [← em,lin]
    simpa only [←pointFunctional_apply] using add_le_add
      (ambient_support_ge K hj x) (ambient_support_ge L hk x)
  · have h := ambient_support_ge (K+L) (Set.add_mem_add hp hq) x
    simpa only [pointFunctional_apply,lin,ep,eq] using h

theorem ambientSupport_zero : ambientSupport (0 : Body 4) = 0 := by
  funext x
  change sSup ((fun y => dot x y) '' ({0} : Set (Point 4))) = 0
  simp [dot]

/-- C² on the unit sphere refers to the ambient homogeneous extension. -/
def smoothBodies4 : AddSubmonoid (Body 4) where
  carrier := {K | SphereC2 (ambientSupport K)}
  zero_mem' := by intro u; rw [ambientSupport_zero]; exact contDiffAt_const
  add_mem' := by
    intro K L hk hl u
    rw [ambientSupport_add]
    exact (hk u).add (hl u)

abbrev C2Body4 := ↥smoothBodies4

namespace C2Body4
abbrev h (A : C2Body4) := ambientSupport A.val
abbrev H (A : C2Body4) := tangentHessian A.h
theorem smooth (A : C2Body4) : SphereC2 A.h := A.property

theorem H_add (A B : C2Body4) (u : Dir 4) : (A+B).H u = A.H u + B.H u := by
  change tangentHessian (ambientSupport (A.val+B.val)) u = _
  rw [ambientSupport_add]
  simpa only [one_smul] using tangentHessian_linear_combination (A.smooth u) (B.smooth u) 1 1

/-- Integral with the support function in the first slot, without imposing symmetry in it. -/
def form (A B C D : C2Body4) : ℝ :=
  ∫ u, supportFn A.val u * disc3 (B.H u) (C.H u) (D.H u) ∂sphereArea 4

private theorem integrand (A B C D : C2Body4) : Integrable
    (fun u => supportFn A.val u * disc3 (B.H u) (C.H u) (D.H u)) (sphereArea 4) := by
  apply sphere_integrable
  apply (supportFn_continuous _).mul
  have b := tangentHessian_continuous B.smooth
  have c := tangentHessian_continuous C.smooth
  have d := tangentHessian_continuous D.smooth
  unfold disc3
  exact (((((((b.add c).add d).matrix_det.sub (b.add c).matrix_det).sub
    (c.add d).matrix_det).sub (b.add d).matrix_det).add b.matrix_det).add
    c.matrix_det |>.add d.matrix_det).div_const 6

theorem form_add₁ (A A' B C D : C2Body4) :
    form (A+A') B C D = form A B C D + form A' B C D := by
  unfold form
  simp only [AddSubmonoid.coe_add,support_add_body,add_mul]
  exact integral_add (integrand _ _ _ _) (integrand _ _ _ _)

theorem form_add₂ (A B B' C D : C2Body4) :
    form A (B+B') C D = form A B C D + form A B' C D := by
  have add (X Y R T : Mat3) : disc3 (X+Y) R T = disc3 X R T + disc3 Y R T := by
    simpa using disc3_linear_first 1 1 X Y R T
  unfold form
  simp only [H_add,add,mul_add]
  exact integral_add (integrand _ _ _ _) (integrand _ _ _ _)

theorem form_swap₂₃ (A B C D : C2Body4) : form A B C D = form A C B D := by
  have e (X Y Z : Mat3) : disc3 X Y Z = disc3 Y X Z := by
    unfold disc3
    rw [add_comm X Y]
    ring
  unfold form
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => congrArg (_ * ·) (e _ _ _))

theorem form_swap₃₄ (A B C D : C2Body4) : form A B C D = form A B D C := by
  have e (X Y Z : Mat3) : disc3 X Y Z = disc3 X Z Y := by
    unfold disc3
    rw [add_right_comm X Y Z,add_comm Y Z]
    ring
  unfold form
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => congrArg (_ * ·) (e _ _ _))

theorem form_add₃ (A B C C' D : C2Body4) :
    form A B (C+C') D = form A B C D + form A B C' D := by
  rw [form_swap₂₃ A B,form_add₂,form_swap₂₃ A C B,form_swap₂₃ A C' B]

theorem form_add₄ (A B C D D' : C2Body4) :
    form A B C (D+D') = form A B C D + form A B C D' := by
  rw [form_swap₃₄ A B C,form_add₃,form_swap₃₄ A B D C,form_swap₃₄ A B D' C]

theorem form_diagonal (A : C2Body4) : form A A A A =
    ∫ u, supportFn A.val u * (A.H u).det ∂sphereArea 4 := by
  have e (X : Mat3) : disc3 X X X = X.det := by
    simp only [disc3,det_fin_three,Matrix.add_apply]
    ring
  simp only [form,e]

end C2Body4
end AFEquality
