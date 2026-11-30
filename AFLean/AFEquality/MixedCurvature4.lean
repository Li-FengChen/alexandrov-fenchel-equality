import AFEquality.OrdinaryVolume4

open MeasureTheory Set Matrix
noncomputable section
namespace AFEquality.C2Body4

/-- Symmetrization as a four-slot form, with all slots actual convex bodies. -/
def symmetricForm (A B C D : C2Body4) : ℝ :=
  form A B C D + form B A C D + form C A B D + form D A B C

theorem mixedQ_add_smooth (A A' B C D : C2Body4) :
    mixedQ (m := 2) ![C.val,D.val] (A.val+A'.val) B.val =
      mixedQ (m := 2) ![C.val,D.val] A.val B.val + mixedQ (m := 2) ![C.val,D.val] A'.val B.val := by
  have h := actual_mixedQ_symmetrized (A+A') B C D
  simp only [form_add₁,form_add₂,AddSubmonoid.coe_add] at h
  linarith only [h,actual_mixedQ_symmetrized A B C D,actual_mixedQ_symmetrized A' B C D]

private def pt (v : Point 4) : C2Body4 := ⟨pointBody v,by
  intro u
  rw [ambientSupport_pointBody]
  exact (pointFunctional v).contDiff.contDiffAt⟩

private theorem form_point₂ (v : Point 4) (A B C : C2Body4) : form A (pt v) B C = 0 := by
  have lin : (pt v).h = pointFunctional v := ambientSupport_pointBody v
  have zz (u : Dir 4) : (pt v).H u = 0 := by
    change tangentHessian (pt v).h u = _
    rw [lin,tangentHessian_linear]
  have disc (X Y : Mat3) : disc3 0 X Y = 0 := by simp [disc3]; ring
  simp [form,zz,disc]

/-- Centroid of the polarized curvature density, proved before identifying it
as a mixed area measure. It applies to any three C² supports. -/
theorem curvature_centroid (v : Point 4) (B C D : C2Body4) :
    (∫ u, dot v u.val * disc3 (B.H u) (C.H u) (D.H u) ∂sphereArea 4) = 0 := by
  have h := actual_mixedQ_symmetrized (pt v) B C D
  change 16*mixedQ ![C.val,D.val] (pointBody v) B.val = _ at h
  rw [mixedQ_point,form_point₂,form_point₂,form_point₂] at h
  have e : form (pt v) B C D = 0 := by linarith only [h]
  simpa only [form,pt,point_support] using e

/-- It is enough to establish first variation with the last three curvature
inputs equal. Polarization below turns that two-body statement into the
four-body identity, without assuming integration by parts for four inputs. -/
theorem mixedQ_of_first_variation
    (variation : ∀ W X : C2Body4, form W X X X = form X W X X)
    (A B C D : C2Body4) :
    4 * mixedQ (m := 2) ![C.val,D.val] A.val B.val = form A B C D := by
  let defect (W X Y Z : C2Body4) := 4*form W X Y Z - symmetricForm W X Y Z
  have diagonal (X : C2Body4) : defect A X X X = 0 := by
    dsimp [defect,symmetricForm]
    rw [variation A X]
    ring
  have pol := congrArg (fun f : C2Body4 → ℝ =>
    f (B+C+D)-f (B+C)-f (B+D)-f (C+D)+f B+f C+f D)
    (funext diagonal : (fun X => defect A X X X) = fun _ => 0)
  set_option maxHeartbeats 1200000 in
    simp only [defect,symmetricForm,form_add₁,form_add₂,form_add₃,form_add₄,
      form_swap₂₃,form_swap₃₄] at pol
  have mixed := actual_mixedQ_symmetrized A B C D
  simp only [form_swap₂₃,form_swap₃₄] at mixed ⊢
  linarith only [mixed,pol]

end AFEquality.C2Body4
