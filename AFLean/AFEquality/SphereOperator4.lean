import AFEquality.CurvaturePositive
import AFEquality.MeasureGeometry
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory Matrix
open scoped BigOperators Topology
noncomputable section
namespace AFEquality

/-- Three globally defined tangent vectors on the unit sphere in four
coordinates (left multiplication by the three imaginary quaternion units). -/
def sphereFrame (u : Point 4) : Fin 3 → Point 4 :=
  ![![-u 1,u 0,-u 3,u 2], ![-u 2,u 3,u 0,-u 1], ![-u 3,-u 2,u 1,u 0]]

theorem frame_tangent (u : Point 4) (i : Fin 3) : dot u (sphereFrame u i) = 0 := by
  fin_cases i <;> simp [sphereFrame,dot,Fin.sum_univ_succ] <;> ring

theorem frame_orthonormal (u : Dir 4) (i j : Fin 3) :
    dot (sphereFrame u.val i) (sphereFrame u.val j) = if i=j then 1 else 0 := by
  have hu := u.property
  fin_cases i <;> fin_cases j <;> simp [sphereFrame,dot,Fin.sum_univ_succ] at hu ⊢ <;> linarith

/-- Completeness, including the normal component. Orthogonality alone would
not assert that these derivatives account for every tangent direction. -/
theorem frame_decomposition (u : Dir 4) (x : Point 4) :
    x = dot u.val x • u.val + ∑ i, dot (sphereFrame u.val i) x • sphereFrame u.val i := by
  have hu := u.property
  ext j
  have hx : x j = x j * dot u.val u.val := by rw [hu,mul_one]
  rw [hx]
  fin_cases j <;> simp [sphereFrame,dot,Fin.sum_univ_succ,smul_eq_mul] <;> ring

/-- The homogeneous support function on ambient space restricts to supportFn. -/
def ambientSupport (K : Body 4) (x : Point 4) : ℝ := sSup ((fun y => dot x y) '' (K : Set (Point 4)))

theorem ambientSupport_dir (K : Body 4) (u : Dir 4) : ambientSupport K u.val = supportFn K u := rfl

/-- The ordinary second Fréchet derivative of the ambient extension, restricted
in both slots to the actual tangent space. -/
def tangentHessian (F : Point 4 → ℝ) (u : Dir 4) : Mat3 :=
  fun i j => fderiv ℝ (fderiv ℝ F) u.val (sphereFrame u.val i) (sphereFrame u.val j)

theorem tangentHessian_symmetric {F : Point 4 → ℝ} {u : Dir 4}
    (hf : ContDiffAt ℝ 2 F u.val) : (tangentHessian F u).IsHermitian := by
  ext i j
  change fderiv ℝ (fderiv ℝ F) u.val (sphereFrame u.val j) (sphereFrame u.val i) = _
  exact hf.isSymmSndFDerivAt (by norm_num) _ _

theorem tangentHessian_linear (f : Point 4 →L[ℝ] ℝ) (u : Dir 4) :
    tangentHessian f u = 0 := by
  ext i j
  have hd : fderiv ℝ (fun x => f x) = fun _ => f := funext fun _ => f.fderiv
  simp [tangentHessian,hd]

/-- The pointwise differential expression in (9) for full-dimensional
four-space. Its self-adjoint realization on a Hilbert space is a separate claim. -/
def sphereOperator (R H F : Point 4 → ℝ) (u : Dir 4) : ℝ :=
  R u.val * disc3 (tangentHessian F u) (tangentHessian R u) (tangentHessian H u) /
    disc3 (tangentHessian R u) (tangentHessian R u) (tangentHessian H u)

theorem sphereOperator_reference {R H : Point 4 → ℝ} {u : Dir 4}
    (hr : (tangentHessian R u).PosDef) (hh : (tangentHessian H u).PosDef) :
    sphereOperator R H R u = R u.val := by
  unfold sphereOperator
  exact mul_div_cancel_right₀ _ (disc3_reference_pos _ _ hr hh).ne'

theorem sphereOperator_linear (R H : Point 4 → ℝ) (f : Point 4 →L[ℝ] ℝ) (u : Dir 4) :
    sphereOperator R H f u = 0 := by
  have zeroDisc (A H : Mat3) : disc3 0 A H = 0 := by simp [disc3]; ring
  simp only [sphereOperator,tangentHessian_linear,zeroDisc,mul_zero,zero_div]

/-- The pointwise inequality (10) for the actual differential expression. -/
theorem sphereOperator_bochner {R H F : Point 4 → ℝ} {u : Dir 4}
    (hf : ContDiffAt ℝ 2 F u.val) (hr : (tangentHessian R u).PosDef)
    (hh : (tangentHessian H u).PosDef) (hR : R u.val ≠ 0) :
    disc3 (tangentHessian F u) (tangentHessian F u) (tangentHessian H u) ≤
      (sphereOperator R H F u / R u.val)^2 *
      disc3 (tangentHessian R u) (tangentHessian R u) (tangentHessian H u) := by
  let D := disc3 (tangentHessian R u) (tangentHessian R u) (tangentHessian H u)
  let A := disc3 (tangentHessian F u) (tangentHessian R u) (tangentHessian H u)
  have hd : 0 < D := disc3_reference_pos _ _ hr hh
  have h := (le_div_iff₀ hd).2 (bochner3 _ _ _ (tangentHessian_symmetric hf) hr hh)
  apply h.trans_eq
  change A^2/D = (R u.val*A/D/R u.val)^2*D
  field_simp [hR,hd.ne']
  ring

end AFEquality
