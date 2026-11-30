import AFEquality.FirstVariation4

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AFEquality.SmoothPair4

theorem smooth_density_formula (P : SmoothPair4) (X Z : C2Body4) :
    (∫ u, supportFn X.val u * P.density (ambientSupport Z.val) P.ref u ∂sphereArea 4)
      = 4 * mixedQ P.references X.val Z.val :=
  (C2Body4.actual_mixedQ_curvature X Z ⟨P.first,P.firstC2⟩ ⟨P.second,P.secondC2⟩).symm

/-- The operator pairing for genuine smooth bodies needs no assumed volume
or area representation. -/
theorem actual_smooth_pairing (P : SmoothPair4) (X Z : C2Body4) :
    (∫ u, supportFn X.val u*P.operator (ambientSupport Z.val) u ∂P.weightedMeasure (sphereArea 4)) =
      mixedQ P.references X.val Z.val := by
  rw [P.weighted_pairing]
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const,P.smooth_density_formula]
  ring

/-- For a nonsmooth test the only input here is its Hausdorff approximation
by the indicated C² bodies. The curvature density is fixed. -/
theorem density_formula_of_hausdorff (P : SmoothPair4) (X : Body 4) (Z : C2Body4)
    (Xj : ℕ → C2Body4) (lim : Tendsto (fun j => (Xj j).val) atTop (𝓝 X)) :
    (∫ u, supportFn X u * P.density (ambientSupport Z.val) P.ref u ∂sphereArea 4)
      = 4 * mixedQ P.references X Z.val := by
  let d := P.density (ambientSupport Z.val) P.ref
  let sf (K : Body 4) : C(Dir 4,ℝ) := ⟨supportFn K,supportFn_continuous K⟩
  have uniform : Tendsto (fun j => sf (Xj j).val) atTop (𝓝 (sf X)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [(Metric.tendsto_nhds.mp lim) (ε/4) (by positivity)] with j hj
    rw [ContinuousMap.dist_lt_iff he]
    intro u
    have h := support_dist_bound (Xj j).val X u
    change |supportFn _ u - supportFn _ u| < ε
    norm_num at h
    linarith
  let dc : C(Dir 4,ℝ) := ⟨d,P.density_continuous Z.smooth P.firstC2⟩
  have integ := ((continuous_sphere_integral (sphereArea 4)).tendsto (sf X*dc)).comp
    (uniform.mul (tendsto_const_nhds (x := dc)))
  have mix : Continuous (fun T => mixedQ P.references T Z.val) :=
    mixedQ_continuous (fun _ => continuous_const) continuous_id continuous_const
  have right := (tendsto_const_nhds (x := (4:ℝ))).mul ((mix.tendsto X).comp lim)
  apply tendsto_nhds_unique _ right
  apply integ.congr'
  exact Eventually.of_forall fun j => P.smooth_density_formula (Xj j) Z

theorem curvatureMeasure_of_smooth_dense (P : SmoothPair4) (Z : C2Body4)
    (dense : ∀ X : Body 4, ∃ Xj : ℕ → C2Body4, Tendsto (fun j => (Xj j).val) atTop (𝓝 X)) :
    representsArea P.references Z.val (P.curvatureMeasure Z.val) := by
  apply (P.curvature_representation_iff _ Z.smooth).mpr
  intro X
  obtain ⟨Xj,h⟩ := dense X
  exact P.density_formula_of_hausdorff X Z Xj h

end AFEquality.SmoothPair4
