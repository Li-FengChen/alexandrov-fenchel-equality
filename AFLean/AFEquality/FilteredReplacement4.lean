import AFEquality.SpectralWindow
import AFEquality.SignedBochner4
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace AFEquality

private def scaleTestBody (X : C2Body4) (r : ℝ) (hr : 0 ≤ r) : C2Body4 :=
  ⟨r • X.val,fun u => by rw [ambientSupport_scale _ hr]; exact (X.smooth u).const_smul r⟩

private theorem scaleTest_support (X : C2Body4) (r : ℝ) (hr : 0 ≤ r) :
    (scaleTestBody X r hr).h = r • X.h := ambientSupport_scale _ hr

/-- Actual differences of homogeneous support functions of C² convex bodies. -/
def virtualTests4 : Submodule ℝ (Point 4 → ℝ) where
  carrier := {F | ∃ X Y : C2Body4, F = X.h-Y.h}
  zero_mem' := ⟨0,0,(sub_self _).symm⟩
  add_mem' := by
    rintro _ _ ⟨X,Y,rfl⟩ ⟨Z,W,rfl⟩
    refine ⟨X+Z,Y+W,?_⟩
    change _ = ambientSupport (X.val+Z.val)-ambientSupport (Y.val+W.val)
    rw [ambientSupport_add,ambientSupport_add]
    funext u; simp only [Pi.add_apply,Pi.sub_apply]; ring
  smul_mem' := by
    rintro r _ ⟨X,Y,rfl⟩
    rcases le_total 0 r with hr | hr
    · exact ⟨scaleTestBody X r hr,scaleTestBody Y r hr,by rw [scaleTest_support,scaleTest_support,smul_sub]⟩
    · have h := neg_nonneg.mpr hr
      exact ⟨scaleTestBody Y (-r) h,scaleTestBody X (-r) h,by
        rw [scaleTest_support,scaleTest_support,smul_sub,neg_smul,neg_smul]; abel⟩

private theorem virtual_C2 (f : virtualTests4) : SphereC2 f.val := by
  obtain ⟨X,Y,h⟩ := f.property
  rw [h]
  intro u; exact (X.smooth u).sub (Y.smooth u)

namespace SmoothPair4
abbrev hilbert4 (P : SmoothPair4) := Lp ℝ 2 (P.weightedMeasure (sphereArea 4))

private def valueCont : virtualTests4 →ₗ[ℝ] C(Dir 4,ℝ) where
  toFun f := ⟨fun u => f.val u.val,continuous_iff_continuousAt.mpr (fun u =>
    (virtual_C2 f u).continuousAt.comp continuous_subtype_val.continuousAt)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def operatorCont (P : SmoothPair4) : virtualTests4 →ₗ[ℝ] C(Dir 4,ℝ) where
  toFun f := ⟨P.operator f.val,P.operator_continuous (virtual_C2 f)⟩
  map_add' f g := by
    ext u
    simpa only [one_smul,one_mul] using
      P.operator_linear_combination (virtual_C2 f) (virtual_C2 g) 1 1 u
  map_smul' r f := by
    ext u
    simpa only [zero_smul,zero_mul,add_zero,smul_eq_mul] using
      P.operator_linear_combination (virtual_C2 f) (virtual_C2 f) r 0 u

def valueMap (P : SmoothPair4) : virtualTests4 →ₗ[ℝ] P.hilbert4 :=
  (ContinuousMap.toLp 2 (P.weightedMeasure (sphereArea 4)) ℝ).toLinearMap.comp valueCont

def operatorMap (P : SmoothPair4) : virtualTests4 →ₗ[ℝ] P.hilbert4 :=
  (ContinuousMap.toLp 2 (P.weightedMeasure (sphereArea 4)) ℝ).toLinearMap.comp P.operatorCont

theorem actual_test_inner (P : SmoothPair4) (f g : virtualTests4) :
    ⟪P.valueMap f,P.operatorMap g⟫_ℝ = P.smoothQ f.val g.val := by
  unfold valueMap operatorMap
  simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,ContinuousMap.inner_toLp]
  unfold smoothQ
  apply integral_congr_ae (Filter.Eventually.of_forall fun _ => ?_)
  simp [valueCont,operatorCont,mul_comm]

theorem actual_operator_norm (P : SmoothPair4) (g : virtualTests4) :
    ‖P.operatorMap g‖^2 =
      ∫ u, (P.operator g.val u)^2 ∂P.weightedMeasure (sphereArea 4) := by
  rw [← real_inner_self_eq_norm_sq]
  unfold operatorMap
  simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,ContinuousMap.inner_toLp]
  apply integral_congr_ae (Filter.Eventually.of_forall fun _ => ?_)
  simp [operatorCont,pow_two]

def referenceTest (P : SmoothPair4) : virtualTests4 :=
  ⟨P.ref,⟨⟨P.first,P.firstC2⟩,0,by
    change P.ref = P.ref-ambientSupport 0
    rw [ambientSupport_zero,sub_zero]⟩⟩

private theorem op_reference (P : SmoothPair4) :
    P.operatorMap P.referenceTest = P.valueMap P.referenceTest := by
  apply congrArg (ContinuousMap.toLp 2 (P.weightedMeasure (sphereArea 4)) ℝ)
  ext u
  exact sphereOperator_reference (P.firstCurvature u) (P.secondCurvature u)

/-- For the actual mixed-volume differential operator, given its smooth elliptic
eigenbasis, a single test works for all the stated bounds. The new pairing
uses the repeated reference body. No new-pair eigenbasis is needed here. -/
theorem first_filtered_replacement (P : SmoothPair4) {ι : Type*}
    (b : HilbertBasis ι ℝ P.hilbert4) (l : ι → ℝ) (top : ι)
    (axis : b top = (‖P.valueMap P.referenceTest‖)⁻¹ • P.valueMap P.referenceTest)
    (one : l top = 1) (neg : ∀ i, i ≠ top → l i ≤ 0)
    (S : Finset ι) (window : ∀ i, i ∈ S ↔ -1 ≤ l i ∧ l i ≤ 0)
    (v : ι → virtualTests4) (lift : ∀ i ∈ S, P.valueMap (v i) = b i)
    (diag : ∀ z i, ⟪b i,P.operatorMap z⟫_ℝ = l i * ⟪b i,P.valueMap z⟫_ℝ)
    (inside : (P.ball : Set (Point 4)) ⊆ P.second)
    (nested : (P.second : Set (Point 4)) ⊆ P.first)
    (M : ℝ) (hM : 0 < M) (outer : ∀ u : Dir 4, P.ref u.val ≤ M) (f : virtualTests4) :
    let Q := P.withFirst ⟨P.second,P.secondC2⟩ inside P.secondCurvature
    let d := 2*(P.smoothQ f.val P.ref)^2/P.smoothQ P.ref P.ref - P.smoothQ f.val f.val
    ∃ g : virtualTests4, P.smoothQ g.val P.ref = 0 ∧
      ‖P.operatorMap g‖^2 - P.smoothQ g.val g.val ≤ d ∧ P.smoothQ g.val g.val ≤ 0 ∧
      ‖P.valueMap (f-g)‖^2 ≤ d ∧ |P.smoothQ (f-g).val (f-g).val| ≤ d ∧
      ‖P.operatorMap g‖^2/M - Q.smoothQ g.val g.val ≤ d := by
  let r := P.valueMap P.referenceTest
  have pr (z : virtualTests4) : P.smoothQ z.val P.ref = ⟪r,P.valueMap z⟫_ℝ := by
    change P.smoothQ z.val P.referenceTest.val = _
    rw [← P.actual_test_inner,P.op_reference,real_inner_comm]
  have rr : P.smoothQ P.ref P.ref = ‖r‖^2 :=
    (pr P.referenceTest).trans (real_inner_self_eq_norm_sq _)
  have ax (z : virtualTests4) : ⟪b top,P.valueMap z⟫_ℝ = ‖r‖⁻¹ * P.smoothQ z.val P.ref := by
    rw [axis,real_inner_smul_left,pr]
  have nz : ‖r‖ ≠ 0 := by
    intro hh
    have bv : b top = 0 := by simpa only [show ‖P.valueMap P.referenceTest‖ = 0 from hh,
      inv_zero,zero_smul] using axis
    have := b.orthonormal.1 top
    rw [bv,norm_zero] at this
    norm_num at this
  obtain ⟨g,hg,ha,hq,he,hd⟩ := spectral_window_on_tests P.valueMap P.operatorMap b l top
    one neg S window v lift diag f
  have energy : 2*⟪b top,P.valueMap f⟫_ℝ^2-⟪P.valueMap f,P.operatorMap f⟫_ℝ =
      2*(P.smoothQ f.val P.ref)^2/P.smoothQ P.ref P.ref - P.smoothQ f.val f.val := by
    rw [ax,rr,P.actual_test_inner]; field_simp
  rw [energy,P.actual_test_inner] at ha hd
  rw [energy] at he
  rw [P.actual_test_inner] at hq
  rw [ax,mul_eq_zero] at hg
  refine ⟨g,hg.resolve_left (inv_ne_zero nz),ha,hq,he,hd,?_⟩
  obtain ⟨X,Y,eq⟩ := g.property
  have step := P.repeated_signed_bochner X Y inside nested M hM outer
  dsimp only at step
  rw [←eq,←P.actual_operator_norm] at step
  rw [one_div,sub_mul,one_mul] at step
  rw [div_eq_inv_mul]
  linarith only [step,ha]

end SmoothPair4
end AFEquality
