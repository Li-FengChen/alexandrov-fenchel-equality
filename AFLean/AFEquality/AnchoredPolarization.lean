import AFEquality.FacetVariationMeasure

open scoped BigOperators
noncomputable section
namespace AFEquality

/-- The unnormalized top difference, with the two distinguished slots displayed. -/
theorem top_difference_mixedQ {m : ℕ} (C : Fin m → Body (m+2)) (X Z : Body (m+2)) :
    bodyDifference (Fin.cons (α := fun _ : Fin (m+2) => Body (m+2)) X (Fin.cons Z C)) realVolume =
      ((m+2).factorial:ℝ)*mixedQ C X Z := by
  rw [bodyDifference_cons,bodyDifference_cons]
  unfold mixedQ bodyDifference
  rw [mul_comm (((m+2).factorial:ℝ)),div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  apply Finset.sum_congr rfl
  intro s _
  simp only [add_assoc,add_comm Z X]; ring

theorem bodyDifference_sub {n k : ℕ} (C : Fin k → Body n) (f g : Body n → ℝ) :
    bodyDifference C (fun T => f T-g T) = bodyDifference C f-bodyDifference C g := by
  unfold bodyDifference
  simp only [mul_sub,Finset.sum_sub_distrib]

/-- For top-order mixed volume, adding a common base body to each summand
in the alternating sum does not change the result. The only hypothesis is
the area's existence in this same dimension. -/
theorem anchored_top_difference {m : ℕ} (area : ∀ C : Fin m → Body (m+2), areaFamily C)
    (A : Fin (m+2) → Body (m+2)) (H : Body (m+2)) :
    bodyDifference A (fun T => realVolume (H+T))=bodyDifference A realVolume := by
  let C : Fin m → Body (m+2) := fun j => A j.succ.succ
  let Z := A (0 : Fin (m+1)).succ
  let X := A 0
  let R := Fin.cons (α := fun _ : Fin (m+1) => Body (m+2)) Z C
  have cons : A=Fin.cons X R := by
    funext i; refine Fin.cases rfl (fun j => ?_) i; exact Fin.cases rfl (fun _ => rfl) j
  have unpack (B : Body (m+2)) : bodyDifference R (fun T => realVolume (T+B)-realVolume T)=
      ((m+2).factorial:ℝ)*mixedQ C B Z :=
    (bodyDifference_cons R B realVolume).symm.trans (top_difference_mixedQ C B Z)
  have step : (fun T : Body (m+2) => realVolume (H+(T+X))-realVolume (H+T))=
      fun T => (realVolume (T+(X+H))-realVolume T)-(realVolume (T+H)-realVolume T) := by
    funext T; simp only [add_assoc,add_left_comm,add_comm]; ring
  rw [cons,bodyDifference_cons,step,bodyDifference_sub,unpack,unpack,top_difference_mixedQ C X Z]
  have add : mixedQ C (X+H) Z=mixedQ C X Z+mixedQ C H Z := by
    simp only [←areaFamily.form_body_body C (area C),supportDifferences.ofBody_add,map_add,LinearMap.add_apply]
  rw [add]; ring

/-- Positivity of the anchored top difference requires no interior for
the base or any individual argument. -/
theorem anchored_top_nonnegative {m : ℕ} (area : ∀ C : Fin m → Body (m+2), areaFamily C)
    (A : Fin (m+2) → Body (m+2)) (H : Body (m+2)) :
    0≤bodyDifference A (fun T => realVolume (H+T)) := by
  rw [anchored_top_difference area]
  let C : Fin m → Body (m+2) := fun j => A j.succ.succ
  let Z := A (0 : Fin (m+1)).succ
  have cons : A=Fin.cons (A 0) (Fin.cons Z C) := by
    funext i; refine Fin.cases rfl (fun j => ?_) i; exact Fin.cases rfl (fun _ => rfl) j
  rw [cons,top_difference_mixedQ]
  exact mul_nonneg (by positivity) (areaFamily.nonneg_body C (area C) _ _)

end AFEquality
