import AFEquality.BallHessian4
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

open Matrix MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace AFEquality

def SphereC2 (F : Point 4 → ℝ) := ∀ u : Dir 4, ContDiffAt ℝ 2 F u.val

private theorem frame_cont (i : Fin 3) : Continuous (fun u : Dir 4 => sphereFrame u.val i) := by
  apply continuous_pi
  intro j
  have hc (k : Fin 4) : Continuous (fun u : Dir 4 => u.val k) := (continuous_apply k).comp continuous_subtype_val
  fin_cases i <;> fin_cases j <;> simp [sphereFrame] <;> first | exact hc _ | exact (hc _).neg

theorem tangentHessian_continuous {F : Point 4 → ℝ} (hf : SphereC2 F) :
    Continuous (tangentHessian F) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hc : Continuous (fun u : Dir 4 => fderiv ℝ (fderiv ℝ F) u.val) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have h := ((hf u).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)
    exact h.continuousAt.comp continuous_subtype_val.continuousAt
  exact (hc.clm_apply (frame_cont i)).clm_apply (frame_cont j)

private theorem disc_cont {F R H : Dir 4 → Mat3}
    (f : Continuous F) (r : Continuous R) (h : Continuous H) :
    Continuous (fun u => disc3 (F u) (R u) (H u)) := by
  unfold disc3
  exact (((((((f.add r).add h).matrix_det.sub (f.add r).matrix_det).sub
    (r.add h).matrix_det).sub (f.add h).matrix_det).add f.matrix_det).add
    r.matrix_det |>.add h.matrix_det).div_const 6

/-- Normalized smooth reference bodies in ambient dimension four. -/
structure SmoothPair4 where
  ball : Body 4
  first : Body 4
  second : Body 4
  unit : isUnitBall ball
  containsBall : (ball : Set (Point 4)) ⊆ first
  firstC2 : SphereC2 (ambientSupport first)
  secondC2 : SphereC2 (ambientSupport second)
  firstCurvature : ∀ u, (tangentHessian (ambientSupport first) u).PosDef
  secondCurvature : ∀ u, (tangentHessian (ambientSupport second) u).PosDef

namespace SmoothPair4
variable (P : SmoothPair4)

def density (F G : Point 4 → ℝ) (u : Dir 4) : ℝ :=
  disc3 (tangentHessian F u) (tangentHessian G u) (tangentHessian (ambientSupport P.second) u)
abbrev ref := ambientSupport P.first
def weight (u : Dir 4) := P.density P.ref P.ref u / (4 * P.ref u.val)
def operator (F : Point 4 → ℝ) := sphereOperator P.ref (ambientSupport P.second) F
def weightedMeasure (ω : Measure (Dir 4)) := ω.withDensity (fun u => ENNReal.ofReal (P.weight u))

theorem ref_ge_one (u : Dir 4) : 1 ≤ P.ref u.val := by
  change 1 ≤ supportFn P.first u
  rw [← unitBall_support P.unit u]
  apply csSup_le (P.ball.nonempty.image _)
  rintro _ ⟨x,hx,rfl⟩
  exact le_csSup (P.first.isCompact.bddAbove_image (dot_continuous u.val).continuousOn)
    ⟨x,P.containsBall hx,rfl⟩

theorem weight_positive (u : Dir 4) : 0 < P.weight u :=
  div_pos (disc3_reference_pos _ _ (P.firstCurvature u) (P.secondCurvature u))
    (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (P.ref_ge_one u)))

theorem density_continuous {F G : Point 4 → ℝ} (hf : SphereC2 F) (hg : SphereC2 G) :
    Continuous (P.density F G) :=
  disc_cont (tangentHessian_continuous hf) (tangentHessian_continuous hg)
    (tangentHessian_continuous P.secondC2)

theorem weight_continuous : Continuous P.weight :=
  (P.density_continuous P.firstC2 P.firstC2).div
    (continuous_const.mul (supportFn_continuous P.first)) (fun u =>
      mul_ne_zero (by norm_num) (lt_of_lt_of_le zero_lt_one (P.ref_ge_one u)).ne')

theorem operator_continuous {F : Point 4 → ℝ} (hf : SphereC2 F) : Continuous (P.operator F) :=
  ((supportFn_continuous P.first).mul (P.density_continuous hf P.firstC2)).div
    (P.density_continuous P.firstC2 P.firstC2) (fun u =>
      (disc3_reference_pos _ _ (P.firstCurvature u) (P.secondCurvature u)).ne')

instance weightedFinite (ω : Measure (Dir 4)) [IsFiniteMeasure ω] :
    IsFiniteMeasure (P.weightedMeasure ω) := by
  apply isFiniteMeasure_withDensity
  exact (lintegral_ofReal_ne_top_iff_integrable P.weight_continuous.aestronglyMeasurable
    (Eventually.of_forall fun u => (P.weight_positive u).le)).2 (sphere_integrable ω P.weight_continuous)

theorem integrate_weighted (ω : Measure (Dir 4)) (f : Dir 4 → ℝ) :
    (∫ u, f u ∂P.weightedMeasure ω) = ∫ u, P.weight u * f u ∂ω := by
  unfold weightedMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (P.weight_continuous.measurable.ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (P.weight_positive _).le,smul_eq_mul]

/-- Pairing identity (9) as an equality of actual Bochner integrals. -/
theorem weighted_pairing (ω : Measure (Dir 4)) (f : Dir 4 → ℝ) (G : Point 4 → ℝ) :
    (∫ u, f u * P.operator G u ∂P.weightedMeasure ω) =
      ∫ u, f u * P.density G P.ref u / 4 ∂ω := by
  rw [P.integrate_weighted]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have hd := (disc3_reference_pos _ _ (P.firstCurvature u) (P.secondCurvature u)).ne'
  have hr := (lt_of_lt_of_le zero_lt_one (P.ref_ge_one u)).ne'
  unfold weight operator sphereOperator density
  field_simp [hr,hd]
  ring

/-- The pointwise differential expression on a smooth test has an L² class. -/
def operatorL2 (ω : Measure (Dir 4)) [IsFiniteMeasure ω] {F : Point 4 → ℝ} (hf : SphereC2 F) :
    Lp ℝ 2 (P.weightedMeasure ω) :=
  ((P.operator_continuous hf).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := P.weightedMeasure ω) (p := 2)).toLp _

/-- The normalized integrated bound (14), with automatic integrability on the sphere. -/
theorem replacement_integral (ω : Measure (Dir 4)) [IsFiniteMeasure ω]
    {F : Point 4 → ℝ} (hf : SphereC2 F) :
    (∫ u, (P.ref u.val-1)/4*P.density F F u ∂ω) ≤
      ∫ u, (P.operator F u)^2 ∂P.weightedMeasure ω := by
  rw [P.integrate_weighted]
  apply integral_mono (sphere_integrable ω
    (((supportFn_continuous P.first).sub continuous_const).div_const 4 |>.mul
      (P.density_continuous hf hf)))
    (sphere_integrable ω (P.weight_continuous.mul ((P.operator_continuous hf).pow 2)))
  intro u
  have hr := P.ref_ge_one u
  have hp : 0 < P.ref u.val := zero_lt_one.trans_le hr
  have hd : 0 < P.density P.ref P.ref u :=
    disc3_reference_pos _ _ (P.firstCurvature u) (P.secondCurvature u)
  have hn : 0 ≤ (P.operator F u / P.ref u.val)^2 * P.density P.ref P.ref u :=
    mul_nonneg (sq_nonneg _) hd.le
  have h : P.density F F u ≤
      (P.operator F u / P.ref u.val)^2 * P.density P.ref P.ref u :=
    sphereOperator_bochner (hf u) (P.firstCurvature u) (P.secondCurvature u) hp.ne'
  calc
    _ ≤ (P.ref u.val-1)/4*((P.operator F u / P.ref u.val)^2*P.density P.ref P.ref u) :=
      mul_le_mul_of_nonneg_left h (by linarith)
    _ ≤ P.ref u.val/4*((P.operator F u / P.ref u.val)^2*P.density P.ref P.ref u) :=
      mul_le_mul_of_nonneg_right (by linarith) hn
    _ = _ := by unfold weight; field_simp [hp.ne']; ring

end SmoothPair4
end AFEquality
