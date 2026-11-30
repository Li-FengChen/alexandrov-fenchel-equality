import Mathlib.Data.Real.StarOrdered
import AFEquality.EuclideanModel
import AFEquality.SphereIntegrals4

open Matrix MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AFEquality

theorem tangentHessian_linear_combination {F G : Point 4 → ℝ} {u : Dir 4}
    (hf : ContDiffAt ℝ 2 F u.val) (hg : ContDiffAt ℝ 2 G u.val) (a b : ℝ) :
    tangentHessian (fun y => a • F y + b • G y) u = a • tangentHessian F u + b • tangentHessian G u := by
  have eqNear : fderiv ℝ (fun y => a • F y+b • G y) =ᶠ[𝓝 u.val]
      fun y => a • fderiv ℝ F y+b • fderiv ℝ G y := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with x hx hy
    exact (((hx.differentiableAt (by norm_num)).hasFDerivAt.const_smul a).add
      ((hy.differentiableAt (by norm_num)).hasFDerivAt.const_smul b)).fderiv
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hdg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have h := ((hdf.hasFDerivAt.const_smul a).add (hdg.hasFDerivAt.const_smul b)).congr_of_eventuallyEq eqNear
  ext i j
  unfold tangentHessian
  rw [h.fderiv]
  rfl

namespace SmoothPair4

theorem operator_linear_combination (P : SmoothPair4) {F G : Point 4 → ℝ}
    (hf : SphereC2 F) (hg : SphereC2 G) (a b : ℝ) (u : Dir 4) :
    P.operator (fun y => a • F y+b • G y) u = a*P.operator F u+b*P.operator G u := by
  unfold operator sphereOperator
  rw [tangentHessian_linear_combination (hf u) (hg u),disc3_linear_first]
  ring

/-- The principal symbol evaluated in the orthonormal tangent frame. -/
def principalSymbol (P : SmoothPair4) (u : Dir 4) (ξ : Point 3) : ℝ :=
  P.ref u.val * disc3 (vecMulVec ξ ξ) (tangentHessian P.ref u)
    (tangentHessian (ambientSupport P.second) u) / P.density P.ref P.ref u

theorem symbol_positive (P : SmoothPair4) (u : Dir 4) (ξ : Point 3) (hn : ξ ≠ 0) :
    0 < P.principalSymbol u ξ :=
  div_pos (mul_pos (zero_lt_one.trans_le (P.ref_ge_one u))
    (disc3_rankOne_pos _ _ (P.firstCurvature u) (P.secondCurvature u) ξ hn))
    (disc3_reference_pos _ _ (P.firstCurvature u) (P.secondCurvature u))

theorem symbol_scale (P : SmoothPair4) (u : Dir 4) (t : ℝ) (ξ : Point 3) :
    P.principalSymbol u (t • ξ) = t^2*P.principalSymbol u ξ := by
  have he : vecMulVec (t • ξ) (t • ξ) = t^2 • vecMulVec ξ ξ + (0:ℝ) • (0:Mat3) := by
    ext i j
    simp [vecMulVec_apply,smul_eq_mul]; ring
  unfold principalSymbol
  rw [he,disc3_linear_first]
  ring

private theorem symbol_cont (P : SmoothPair4) :
    Continuous (fun p : Dir 4 × Dir 3 => P.principalSymbol p.1 p.2.val) := by
  let T : Dir 4 × Dir 3 → Mat3 := fun p => vecMulVec p.2.val p.2.val
  have ht : Continuous T := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).mul
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
  have hr := (tangentHessian_continuous P.firstC2).comp (continuous_fst (Y := Dir 3))
  have hh := (tangentHessian_continuous P.secondC2).comp (continuous_fst (Y := Dir 3))
  have hd : Continuous (fun p => disc3 (T p) (tangentHessian P.ref p.1)
      (tangentHessian (ambientSupport P.second) p.1)) := by
    unfold disc3
    exact (((((((ht.add hr).add hh).matrix_det.sub (ht.add hr).matrix_det).sub
      (hr.add hh).matrix_det).sub (ht.add hh).matrix_det).add ht.matrix_det).add
      hr.matrix_det |>.add hh.matrix_det).div_const 6
  exact (((supportFn_continuous P.first).comp continuous_fst).mul hd).div
    ((P.density_continuous P.firstC2 P.firstC2).comp continuous_fst)
    (fun p => (disc3_reference_pos _ _ (P.firstCurvature p.1) (P.secondCurvature p.1)).ne')

set_option maxHeartbeats 800000 in
/-- Uniform ellipticity for this fixed smooth pair. The bounds range over
every point of S³ and every unit covector. They may depend on the pair. -/
theorem uniform_ellipticity (P : SmoothPair4) :
    ∃ c C : ℝ, 0 < c ∧ ∀ (u : Dir 4) (ξ : Dir 3),
      c ≤ P.principalSymbol u ξ.val ∧ P.principalSymbol u ξ.val ≤ C := by
  let p₀ : Dir 4 × Dir 3 :=
    (⟨![1,0,0,0],by norm_num [dot,Fin.sum_univ_succ]⟩,
     ⟨![1,0,0],by norm_num [dot,Fin.sum_univ_succ]⟩)
  have inhabitedProduct : (Set.univ : Set (Dir 4 × Dir 3)).Nonempty := ⟨p₀,trivial⟩
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn inhabitedProduct
    P.symbol_cont.continuousOn
  obtain ⟨q,_,hq⟩ := isCompact_univ.exists_isMaxOn inhabitedProduct
    P.symbol_cont.continuousOn
  have hn : p.2.val ≠ 0 := by
    intro he
    have h := p.2.property
    simp [he,dot] at h
  exact ⟨P.principalSymbol p.1 p.2.val, P.principalSymbol q.1 q.2.val,
    P.symbol_positive p.1 p.2.val hn,fun u ξ =>
    ⟨hp (show (u,ξ) ∈ Set.univ from trivial), hq (show (u,ξ) ∈ Set.univ from trivial)⟩⟩

/-- A genuine smooth reference pair and canonical spherical area, with no input data. -/
def balls : SmoothPair4 where
  ball := euclideanBall 4
  first := euclideanBall 4
  second := euclideanBall 4
  unit := euclideanBall_isUnit _
  containsBall := Subset.rfl
  firstC2 := ballSupport_C2 (euclideanBall_isUnit 4)
  secondC2 := ballSupport_C2 (euclideanBall_isUnit 4)
  firstCurvature u := by rw [tangentHessian_unitBall (euclideanBall_isUnit 4)]; exact Matrix.PosDef.one
  secondCurvature u := by rw [tangentHessian_unitBall (euclideanBall_isUnit 4)]; exact Matrix.PosDef.one

theorem canonical_energy (P : SmoothPair4) {F : Point 4 → ℝ} (hf : SphereC2 F) :
    (∫ u, (P.ref u.val-1)/4*P.density F F u ∂sphereArea 4) ≤
      ∫ u, (P.operator F u)^2 ∂P.weightedMeasure (sphereArea 4) :=
  P.replacement_integral _ hf

end SmoothPair4
end AFEquality
