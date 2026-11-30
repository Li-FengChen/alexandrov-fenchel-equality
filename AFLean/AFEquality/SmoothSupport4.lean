import AFEquality.SmoothVolumeForm4
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

open MeasureTheory Set Filter Matrix
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

/-- The linear functional whose coefficient vector is a point in the body. -/
def pointFunctional (p : Point 4) : Point 4 →L[ℝ] ℝ :=
  ∑ i, p i • ContinuousLinearMap.proj i

theorem pointFunctional_apply (p x : Point 4) : pointFunctional p x = dot x p := by
  simp only [pointFunctional,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,dot]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem ambient_support_attained (K : Body 4) (x : Point 4) :
    ∃ p ∈ K, dot x p = ambientSupport K x := by
  obtain ⟨p,hp,hmax⟩ := K.isCompact.exists_isMaxOn K.nonempty (dot_continuous x).continuousOn
  refine ⟨p,hp,le_antisymm ?_ ?_⟩
  · exact le_csSup (K.isCompact.bddAbove_image (dot_continuous x).continuousOn) ⟨p,hp,rfl⟩
  · exact csSup_le (K.nonempty.image _) (fun _ ⟨q,hq,e⟩ => e ▸ hmax hq)

theorem ambient_support_ge (K : Body 4) {p : Point 4} (hp : p ∈ K) (x : Point 4) :
    pointFunctional p x ≤ ambientSupport K x := by
  rw [pointFunctional_apply]
  exact le_csSup (K.isCompact.bddAbove_image (dot_continuous x).continuousOn) ⟨p,hp,rfl⟩

/-- Contact with a supporting affine minorant identifies the actual Fréchet
derivative, including every one of its ambient coordinate components. -/
theorem support_derivative_at_contact {K : Body 4} {x p : Point 4} (hp : p ∈ K)
    (he : dot x p = ambientSupport K x) (hd : DifferentiableAt ℝ (ambientSupport K) x) :
    fderiv ℝ (ambientSupport K) x = pointFunctional p := by
  have hm : IsLocalMin (fun z => ambientSupport K z - pointFunctional p z) x := by
    apply Eventually.of_forall
    intro z
    change ambientSupport K x - pointFunctional p x ≤ ambientSupport K z - pointFunctional p z
    rw [pointFunctional_apply p x,he,sub_self]
    exact sub_nonneg.mpr (ambient_support_ge K hp z)
  exact sub_eq_zero.mp (hm.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub (pointFunctional p).hasFDerivAt))

/-- Euler's identity for the homogeneous support function, obtained without
a separate homogeneity or boundary-parametrization assumption. -/
theorem support_euler {K : Body 4} {x : Point 4} (hd : DifferentiableAt ℝ (ambientSupport K) x) :
    fderiv ℝ (ambientSupport K) x x = ambientSupport K x := by
  obtain ⟨p,hp,he⟩ := ambient_support_attained K x
  rw [support_derivative_at_contact hp he hd,pointFunctional_apply,he]

/-- Hessian in the radial slot vanishes at a C² point of a support function. -/
theorem support_hessian_radial {K : Body 4} {x : Point 4}
    (hc : ContDiffAt ℝ 2 (ambientSupport K) x) (v : Point 4) :
    fderiv ℝ (fderiv ℝ (ambientSupport K)) x v x = 0 := by
  let F := ambientSupport K
  have h₁ := hc.differentiableAt (by norm_num)
  have h₂ := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have near : (fun z => fderiv ℝ F z z) =ᶠ[𝓝 x] F := by
    filter_upwards [hc.eventually (by norm_num)] with z hz
    exact support_euler (hz.differentiableAt (by norm_num))
  have h := ((h₂.hasFDerivAt.clm_apply (hasFDerivAt_id x)).congr_of_eventuallyEq near.symm).unique h₁.hasFDerivAt
  have e := congrArg (fun L : Point 4 →L[ℝ] ℝ => L v) h
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.flip_apply,id_eq] at e
  linarith

/-- Monotonicity of the first derivative along a line follows by comparing
the two exposed points in their respective supporting directions. -/
private theorem directional_mono (K : Body 4) (x w : Point 4) {t : ℝ} (ht : 0 < t)
    (h₀ : DifferentiableAt ℝ (ambientSupport K) x)
    (ht' : DifferentiableAt ℝ (ambientSupport K) (x+t • w)) :
    fderiv ℝ (ambientSupport K) x w ≤ fderiv ℝ (ambientSupport K) (x+t • w) w := by
  obtain ⟨p,hp,ep⟩ := ambient_support_attained K x
  obtain ⟨q,hq,eq⟩ := ambient_support_attained K (x+t • w)
  rw [support_derivative_at_contact hp ep h₀,support_derivative_at_contact hq eq ht']
  have h := ambient_support_ge K hp (x+t • w)
  have k := ambient_support_ge K hq x
  rw [←eq,←pointFunctional_apply,map_add,map_smul,map_add,map_smul] at h
  rw [←ep,←pointFunctional_apply] at k
  apply (mul_le_mul_left ht).mp
  change _ + t * _ ≤ _ + t * _ at h
  linarith

theorem support_hessian_nonneg {K : Body 4} {x : Point 4}
    (hc : ContDiffAt ℝ 2 (ambientSupport K) x) (w : Point 4) :
    0 ≤ fderiv ℝ (fderiv ℝ (ambientSupport K)) x w w := by
  let F := ambientSupport K
  let line := fun t : ℝ => x+t • w
  have hl : HasDerivAt line w 0 := by
    simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add x
  have l0 : line 0 = x := by simp [line]
  have h₂ := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have dg : HasDerivAt (fun t => fderiv ℝ F (line t) w)
      (fderiv ℝ (fderiv ℝ F) x w w) 0 := by
    have ev := h₂.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    have atLine : HasFDerivAt (fun z => fderiv ℝ F z w) _ (line 0) := l0.symm ▸ ev
    simpa [l0,Function.comp_def,F] using atLine.comp_hasDerivAt 0 hl
  have nears : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ 2 F (line t) := by
    apply hl.continuousAt.tendsto.eventually
    rw [l0]
    exact hc.eventually (by norm_num)
  apply ge_of_tendsto dg.tendsto_slope_zero_right
  filter_upwards [nears.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)]
    with t hc' ht
  simp only [zero_add,l0,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (sub_nonneg.mpr
    (directional_mono K x w ht (hc.differentiableAt (by norm_num))
      (hc'.differentiableAt (by norm_num))))

theorem tangentHessian_support_posSemidef {K : Body 4} {u : Dir 4}
    (hc : ContDiffAt ℝ 2 (ambientSupport K) u.val) :
    (tangentHessian (ambientSupport K) u).PosSemidef := by
  refine ⟨tangentHessian_symmetric hc,?_⟩
  intro ξ
  let w := ∑ i, ξ i • sphereFrame u.val i
  have hn := support_hessian_nonneg hc w
  simp [w,map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    tangentHessian,dotProduct,mulVec,Finset.mul_sum,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] at hn ⊢
  refine hn.trans_eq (Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)))
  rw [hc.isSymmSndFDerivAt (by norm_num) (sphereFrame u.val j) (sphereFrame u.val i)]

namespace SmoothPair4

/-- Positivity and finiteness are consequences of the test body's geometry. -/
theorem finite_curvatureMeasure (P : SmoothPair4) (Z : Body 4)
    (hz : SphereC2 (ambientSupport Z)) : IsFiniteMeasure (P.curvatureMeasure Z) := by
  let d := P.density (ambientSupport Z) P.ref
  have hc : Continuous d := P.density_continuous hz P.firstC2
  have hplus (u : Dir 4) : 0 ≤ d u :=
    disc3_nonneg_of_semidefinite _ _ _ (tangentHessian_support_posSemidef (hz u))
      (P.firstCurvature u) (P.secondCurvature u)
  exact isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable
    (Eventually.of_forall hplus)).2 (sphere_integrable (sphereArea 4) hc))

theorem curvature_representation_iff (P : SmoothPair4) (Z : Body 4)
    (hz : SphereC2 (ambientSupport Z)) :
    representsArea P.references Z (P.curvatureMeasure Z) ↔
      ∀ X : Body 4, (∫ u, supportFn X u * P.density (ambientSupport Z) P.ref u ∂sphereArea 4) =
        4 * mixedQ P.references X Z :=
  P.curvatureMeasure_represents_iff Z hz (fun u => tangentHessian_support_posSemidef (hz u))

end SmoothPair4
end AFEquality
