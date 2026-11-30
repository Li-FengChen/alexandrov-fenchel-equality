import AFEquality.LoritzCriterion4
import AFEquality.OuterApproximation4

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AFEquality

set_option maxHeartbeats 1800000 in
/-- Symmetry between the two comparison slots and the two reference slots,
directly from the fourfold volume difference, for arbitrary compact bodies. -/
theorem mixedQ_swap_pairs4 (A B C D : Body 4) :
    mixedQ (m := 2) ![C,D] A B = mixedQ (m := 2) ![A,B] C D := by
  have hs : (Finset.univ : Finset (Fin 2)).powerset = {∅,{0},{1},{0,1}} := by decide
  unfold mixedQ
  rw [hs]
  simp (disch := decide) [Finset.sum_insert,Nat.factorial]
  simp only [add_comm,add_left_comm,add_assoc]
  ring

/-- Monotonicity in an arbitrary comparison slot follows from positivity of
the representing measure. No hypotheses on interiors occur. -/
theorem mixedQ_first_mono4 (C D Z : Body 4) {X Y : Body 4} (h : (X : Set (Point 4)) ⊆ Y) :
    mixedQ (m := 2) ![C,D] X Z ≤ mixedQ (m := 2) ![C,D] Y Z := by
  let μ := actualMixedArea4 C D Z
  have rep : representsArea (m := 2) ![C,D] Z μ := actualMixedArea4_represents C D Z
  letI := rep.1
  have e : (∫ u, supportFn X u ∂μ) ≤ ∫ u, supportFn Y u ∂μ := by
    apply integral_mono (sphere_integrable _ (supportFn_continuous X))
      (sphere_integrable _ (supportFn_continuous Y))
    intro u
    apply csSup_le (X.nonempty.image _)
    rintro _ ⟨z,hz,rfl⟩
    exact le_csSup (Y.isCompact.bddAbove_image (dot_continuous u.val).continuousOn) ⟨z,h hz,rfl⟩
  rw [rep.2,rep.2] at e
  norm_num at e
  linarith only [e]

theorem mixedQ_references_mono4 (X Y : Body 4) {C D C' D' : Body 4}
    (h : (C : Set (Point 4)) ⊆ C') (k : (D : Set (Point 4)) ⊆ D') :
    mixedQ (m := 2) ![C,D] X Y ≤ mixedQ (m := 2) ![C',D'] X Y := by
  rw [mixedQ_swap_pairs4 X Y C D,mixedQ_swap_pairs4 X Y C' D']
  apply (mixedQ_first_mono4 X Y D h).trans
  rw [mixedQ_comm _ C' D,mixedQ_comm _ C' D']
  exact mixedQ_first_mono4 X Y C' k

/-- For three balls the represented mixed area is the actual spherical area. -/
theorem ball_triple_area4 :
    actualMixedArea4 standardBall4.val standardBall4.val standardBall4.val = sphereArea 4 := by
  let B := standardBall4
  have h : B.mixedArea B B = sphereArea 4 := by
    have den : ∀ u : Dir 4, B.mixedDensity B B u = 1 := by
      intro u
      have hu : B.H u = 1 := tangentHessian_unitBall (euclideanBall_isUnit 4) u
      change disc3 (B.H u) (B.H u) (B.H u) = 1
      have diag (A : Mat3) : disc3 A A A = A.det := by
        simp only [disc3,Matrix.det_fin_three,Matrix.add_apply]; ring
      rw [hu,diag,Matrix.det_one]
    unfold C2Body4.mixedArea
    simp [den]
  rw [←h]
  exact representsArea_unique (euclideanBall_isUnit 4) (actualMixedArea4_represents ..)
    (B.mixedArea_represents B B)

end AFEquality
