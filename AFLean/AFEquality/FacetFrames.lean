import AFEquality.HalfspaceCones
import Mathlib.Analysis.InnerProductSpace.Projection

open Set
open scoped RealInnerProductSpace BigOperators Pointwise
noncomputable section
namespace AFEquality

/-- Orthogonal coordinates for an exposed hyperplane, expressed using the
Euclidean scalar product on the product-coordinate model. -/
structure FacetFrame {n : ℕ} (u : Dir (n+1)) where
  projection : Point (n+1) →L[ℝ] Point n
  lift : Point n →L[ℝ] Point (n+1)
  rightInv : ∀ z, projection (lift z)=z
  tangent : ∀ z, dot u.val (lift z)=0
  reconstruct : ∀ x, lift (projection x)=x-dot u.val x • u.val
  isometry : ∀ z w, dot (lift z) (lift w)=dot z w

private def dropFirst (n : ℕ) : Point (n+1) →L[ℝ] Point n :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj j.succ)

private def insertZero (n : ℕ) : Point n →L[ℝ] Point (n+1) :=
  ContinuousLinearMap.pi (Fin.cons 0 (fun j => ContinuousLinearMap.proj j))

private theorem dot_inner {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dot (EuclideanSpace.equiv (Fin n) ℝ x) (EuclideanSpace.equiv (Fin n) ℝ y) =
      @inner ℝ _ _ x y := by
  rw [PiLp.inner_apply]
  change (∑ i, x i*y i) = ∑ i, y i*x i
  simp only [mul_comm]

/-- Reflect the first coordinate axis to u. No global continuous tangent
frame on the sphere is required. This construction includes u equal to the
first axis and works in every positive ambient dimension. -/
theorem facet_frame_exists {n : ℕ} (u : Dir (n+1)) : Nonempty (FacetFrame u) := by
  classical
  let c := EuclideanSpace.equiv (Fin (n+1)) ℝ
  let a : Point (n+1) := Pi.single 0 1
  let v := c.symm a
  let y := c.symm u.val
  have norm1 (x : EuclideanSpace ℝ (Fin (n+1))) : ‖x‖^2=dot (c x) (c x) := by
    rw [dot_inner,real_inner_self_eq_norm_sq]
  have nv : ‖v‖=‖y‖ := by
    have va : c v=a := c.apply_symm_apply _
    have yu : c y=u.val := c.apply_symm_apply _
    have aa : dot a a=1 := by simp [a,dot,Pi.single_apply]
    have e := norm1 v
    have f := norm1 y
    rw [va,aa] at e
    rw [yu,u.property] at f
    nlinarith only [e,f,norm_nonneg v,norm_nonneg y]
  let R := ((ℝ ∙ (v-y))ᗮ).reflection
  let A := (c.symm.trans R.toContinuousLinearEquiv).trans c
  have axis : A a=u.val := by
    change c (R v)=u.val
    rw [show R v=y from Submodule.reflection_sub nv]
    exact c.apply_symm_apply _
  have preserve (x z : Point (n+1)) : dot (A x) (A z)=dot x z := by
    change dot (c (R (c.symm x))) (c (R (c.symm z)))=_
    rw [dot_inner,R.inner_map_map,←dot_inner,c.apply_symm_apply,c.apply_symm_apply]
  have head (x : Point (n+1)) : dot a x=x 0 := by simp [dot,a,Pi.single_apply,ite_mul]
  have insert (z : Point n) : insertZero n z=Fin.cons 0 z := by
    funext i; exact Fin.cases rfl (fun _ => rfl) i
  have back (x : Point (n+1)) : insertZero n (dropFirst n x)=x-x 0 • a := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [insert,a,Pi.single_apply]
    · simp [insert,dropFirst,a,Pi.single_apply,Fin.succ_ne_zero]
  refine ⟨⟨(dropFirst n).comp A.symm.toContinuousLinearMap,A.toContinuousLinearMap.comp (insertZero n),
    ?_,?_,?_,?_⟩⟩
  · intro z
    change dropFirst n (A.symm (A (insertZero n z)))=z
    rw [A.symm_apply_apply,insert]
    rfl
  · intro z
    change dot u.val (A (insertZero n z))=0
    rw [←axis,preserve,head,insert]; rfl
  · intro x
    change A (insertZero n (dropFirst n (A.symm x)))=_
    rw [back,map_sub,map_smul,A.apply_symm_apply,axis]
    have e := preserve a (A.symm x)
    rw [A.apply_symm_apply,axis,head] at e
    rw [e]
  · intro z w
    change dot (A (insertZero n z)) (A (insertZero n w))=_
    rw [preserve,insert,insert]
    simp [dot,Fin.sum_univ_succ]

def euclideanFacetFrame {n : ℕ} (u : Dir (n+1)) : FacetFrame u := (facet_frame_exists u).some

end AFEquality
