import AFEquality.SmoothDensity4

open MeasureTheory Set Filter Matrix
open scoped Topology ENNReal
noncomputable section
namespace AFEquality

/-- Positivity of the completely mixed three-matrix density, including any
number of singular positive semidefinite arguments. -/
theorem disc3_nonneg_psd (X Y Z : Mat3) (hx : X.PosSemidef) (hy : Y.PosSemidef) (hz : Z.PosSemidef) :
    0 ≤ disc3 X Y Z := by
  let shift := fun (T : Mat3) (t : ℝ) => T + Matrix.diagonal (fun _ => t)
  have ct (T : Mat3) : Continuous (shift T) := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    by_cases e : i=j <;> simp [shift,Matrix.diagonal,e] <;> fun_prop
  have pd (T : Mat3) (ht : T.PosSemidef) {t : ℝ} (hp : 0 < t) : (shift T t).PosDef :=
    Matrix.PosDef.posSemidef_add ht (Matrix.posDef_diagonal_iff.mpr (fun _ => hp))
  have cont : Continuous (fun t => disc3 X (shift Y t) (shift Z t)) := by unfold disc3; fun_prop
  have pos (t : ℝ) (hp : 0 < t) := disc3_nonneg_of_semidefinite X (shift Y t) (shift Z t) hx
    (pd Y hy hp) (pd Z hz hp)
  have h := le_of_tendsto_of_tendsto (tendsto_const_nhds (x := (0:ℝ)))
    ((cont.tendsto 0).mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    (by filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht using pos t ht)
  simpa [shift] using h

namespace C2Body4

def mixedDensity (Z C D : C2Body4) (u : Dir 4) := disc3 (Z.H u) (C.H u) (D.H u)

theorem mixedDensity_continuous (Z C D : C2Body4) : Continuous (mixedDensity Z C D) := by
  have z := tangentHessian_continuous Z.smooth
  have c := tangentHessian_continuous C.smooth
  have d := tangentHessian_continuous D.smooth
  unfold mixedDensity disc3
  fun_prop

theorem mixedDensity_nonneg (Z C D : C2Body4) (u : Dir 4) : 0 ≤ mixedDensity Z C D u :=
  disc3_nonneg_psd _ _ _ (tangentHessian_support_posSemidef (Z.smooth u))
    (tangentHessian_support_posSemidef (C.smooth u)) (tangentHessian_support_posSemidef (D.smooth u))

def mixedArea (Z C D : C2Body4) : Measure (Dir 4) :=
  (sphereArea 4).withDensity fun u => ENNReal.ofReal (mixedDensity Z C D u)

theorem mixedArea_integral (Z C D : C2Body4) (φ : Dir 4 → ℝ) :
    (∫ u, φ u ∂mixedArea Z C D) = ∫ u, φ u * mixedDensity Z C D u ∂sphereArea 4 := by
  unfold mixedArea
  rw [integral_withDensity_eq_integral_toReal_smul (mixedDensity_continuous Z C D).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (mixedDensity_nonneg _ _ _ _),smul_eq_mul,mul_comm]

/-- A smooth reference triple represents volume on all convex test bodies,
even when the reference curvatures themselves degenerate. -/
theorem mixedArea_represents (Z C D : C2Body4) : representsArea ![C.val,D.val] Z.val (mixedArea Z C D) := by
  let d := mixedDensity Z C D
  have finite : IsFiniteMeasure (mixedArea Z C D) := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable (mixedDensity_continuous Z C D).aestronglyMeasurable
      (Eventually.of_forall (mixedDensity_nonneg Z C D))).2 (sphere_integrable _ (mixedDensity_continuous Z C D)))
  refine ⟨finite,fun X => ?_⟩
  obtain ⟨Xj,lim⟩ := exists_smooth_hausdorff4 X
  let sf (K : Body 4) : C(Dir 4,ℝ) := ⟨supportFn K,supportFn_continuous K⟩
  have uniform : Tendsto (fun j => sf (Xj j).val) atTop (𝓝 (sf X)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [(Metric.tendsto_nhds.mp lim) (ε/4) (by positivity)] with j hj
    rw [ContinuousMap.dist_lt_iff he]
    intro u
    change |supportFn _ u-supportFn _ u| < ε
    have z := support_dist_bound (Xj j).val X u
    norm_num at z
    linarith
  have integ := ((continuous_sphere_integral (mixedArea Z C D)).tendsto (sf X)).comp uniform
  have mix : Continuous (fun T => mixedQ (m := 2) ![C.val,D.val] T Z.val) :=
    mixedQ_continuous (fun _ => continuous_const) continuous_id continuous_const
  change _ = 4 * mixedQ (m := 2) _ _ _
  apply tendsto_nhds_unique _ ((tendsto_const_nhds (x := (4:ℝ))).mul ((mix.tendsto X).comp lim))
  apply integ.congr' (Eventually.of_forall fun j => ?_)
  exact (mixedArea_integral _ _ _ _).trans (actual_mixedQ_curvature (Xj j) Z C D).symm

end C2Body4

/-- Existence and uniqueness of the four-dimensional mixed area measure from
the polarized Lebesgue volume. All three bodies may have empty interior. -/
theorem existsUnique_mixedArea4 (C D Z : Body 4) :
    ∃! μ : Measure (Dir 4), representsArea (m := 2) ![C,D] Z μ := by
  obtain ⟨Cs,hC⟩ := exists_smooth_hausdorff4 C
  obtain ⟨Ds,hD⟩ := exists_smooth_hausdorff4 D
  obtain ⟨Zs,hZ⟩ := exists_smooth_hausdorff4 Z
  apply existsUnique_area_of_hausdorff (euclideanBall_isUnit 4) (fun j => ![(Cs j).val,(Ds j).val])
    (fun j => (Zs j).val) (fun j => C2Body4.mixedArea (Zs j) (Cs j) (Ds j))
    (fun j => C2Body4.mixedArea_represents (Zs j) (Cs j) (Ds j)) _ hZ
  intro i
  fin_cases i <;> first | exact hC | exact hD

end AFEquality
