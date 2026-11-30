import AFEquality.CurvaturePolarization4

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AFEquality

/-- Four forward differences based at zero. The grouping matches mixedQ. -/
private def difference4 {G : Type*} [AddCommMonoid G] (F : G → ℝ) (A B C D : G) : ℝ :=
  let E := fun t => F (t+(A+B)) - F (t+A) - F (t+B) + F t
  E (C+D) - E C - E D + E 0

private theorem difference_volume (A B C D : Body 4) :
    24 * mixedQ (m := 2) ![C,D] A B = difference4 realVolume A B C D := by
  have hs : (Finset.univ : Finset (Fin 2)).powerset = {∅,{0},{1},{0,1}} := by decide
  unfold mixedQ
  rw [hs]
  simp (disch := decide) [Finset.sum_insert,Nat.factorial,difference4]
  ring

namespace C2Body4

private theorem form_zero : form 0 0 0 0 = 0 := by
  have e := form_add₁ 0 0 0 0 0
  rw [zero_add] at e
  linarith

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 12000 in
/-- Pointwise polarization preserves all four choices for the undifferentiated
support function. Symmetry in that slot is deliberately not used here. -/
private theorem difference_form (A B C D : C2Body4) :
    difference4 (fun T => form T T T T) A B C D =
      6*(form A B C D + form B A C D + form C A B D + form D A B C) := by
  simp only [difference4,zero_add,form_zero,form_add₁,form_add₂,form_add₃,form_add₄,
    form_swap₂₃,form_swap₃₄]
  ring

/-- The only geometric premise here is the ordinary one-body volume formula.
It yields an exact symmetrized curvature integral for the actual mixed volume. -/
theorem mixedQ_symmetrized
    (singleVolume : ∀ T : C2Body4, 4 * realVolume T.val =
      ∫ u, supportFn T.val u * (T.H u).det ∂sphereArea 4) (A B C D : C2Body4) :
    16 * mixedQ (m := 2) ![C.val,D.val] A.val B.val =
      form A B C D + form B A C D + form C A B D + form D A B C := by
  have diag (T : C2Body4) : form T T T T = 4 * realVolume T.val :=
    (form_diagonal T).trans (singleVolume T).symm
  have d := difference_form A B C D
  simp only [difference4,diag] at d
  have v := difference_volume A.val B.val C.val D.val
  change 24 * mixedQ (m := 2) ![C.val,D.val] A.val B.val =
    difference4 (fun X : C2Body4 => realVolume X.val) A B C D at v
  dsimp only [difference4] at v
  linarith only [d,v]

/-- Exchanging the first two slots is precisely the integration-by-parts step.
All remaining symmetry and all polarization constants are proved here. -/
theorem mixedQ_curvature
    (singleVolume : ∀ T : C2Body4, 4 * realVolume T.val =
      ∫ u, supportFn T.val u * (T.H u).det ∂sphereArea 4)
    (reciprocity : ∀ W X Y Z : C2Body4, form W X Y Z = form X W Y Z)
    (A B C D : C2Body4) :
    4 * mixedQ (m := 2) ![C.val,D.val] A.val B.val = form A B C D := by
  have h := mixedQ_symmetrized singleVolume A B C D
  have hb := reciprocity B A C D
  have hc := (reciprocity C A B D).trans (form_swap₂₃ A C B D)
  have hd := (reciprocity D A B C).trans ((form_swap₂₃ A D B C).trans (form_swap₃₄ A B D C))
  linarith only [h,hb,hc,hd]

end C2Body4
end AFEquality
