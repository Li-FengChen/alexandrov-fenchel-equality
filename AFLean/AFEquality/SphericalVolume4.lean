import AFEquality.ConeVolume4

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
noncomputable section
namespace AFEquality

private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev coords := EuclideanSpace.equiv (Fin 4) ℝ

/-- Integrating a degree-zero expression on the punctured four-ball supplies
the exact factor 1/4 in surface area normalization. -/
theorem integrate_rays4 (F : Point 4 → ℝ) (f : Dir 4 → ℝ)
    (along : ∀ u : Dir 4, ∀ r : ℝ, 0 < r → F (r • u.val) = f u) :
    (∫ x in puncturedBall4, F x) = (∫ u, f u ∂sphereArea 4)/4 := by
  let μ := euclideanLebesgue 4
  letI : μ.IsAddHaarMeasure := euclideanLebesgue_isHaar 4
  letI : NoAtoms μ := ⟨fun y => by
    change (Measure.map coords.symm (volume : Measure (Point 4))) {y} = 0
    rw [Measure.map_apply coords.symm.continuous.measurable (measurableSet_singleton _)]
    have pre : coords.symm ⁻¹' {y} = {coords y} := by
      ext x
      exact coords.symm_apply_eq
    rw [pre,measure_singleton]⟩
  let S := sphere (0 : E) 1
  let J := Ioi (0:ℝ)
  let d : J := ⟨1,show (0:ℝ)<1 by norm_num⟩
  let b := Iio d
  let mask : J → ℝ := b.indicator 1
  let W : E → ℝ := fun x => puncturedBall4.indicator F (coords x)
  let φ : S → ℝ := fun u => f (dirHomeomorph 4 u)
  let H : S × J → ℝ := fun p => φ p.1 * mask p.2
  have ray (z : ({0}ᶜ : Set E)) : W z.val = H (homeomorphUnitSphereProd E z) := by
    let p := homeomorphUnitSphereProd E z
    have rad : coords z.val = p.2.val • (dirHomeomorph 4 p.1).val := by
      have e := congrArg (fun x : ({0}ᶜ : Set E) => coords x.val)
        ((homeomorphUnitSphereProd E).symm_apply_apply z)
      exact (e.symm.trans (coords.map_smul _ _))
    have hb : coords z.val ∈ puncturedBall4 ↔ p.2 ∈ b := by
      change coords.symm (coords z.val) ∈ ball 0 1 \ {0} ↔ ‖z.val‖ < 1
      have hz : z.val ≠ 0 := z.property
      simp [mem_ball_zero_iff,hz]
    change puncturedBall4.indicator F (coords z.val) = φ p.1 * b.indicator (1 : J → ℝ) p.2
    by_cases hy : p.2 ∈ b
    · rw [indicator_of_mem (hb.mpr hy),indicator_of_mem hy,rad,along _ _ p.2.property]
      simp [φ]
    · rw [indicator_of_not_mem (fun hx => hy (hb.mp hx)),indicator_of_not_mem hy,mul_zero]
  have transport : (∫ x in puncturedBall4, F x) = ∫ x, W x ∂μ := by
    rw [←integral_indicator puncturedBall4_measurable]
    change _ = ∫ x, W x ∂Measure.map coords.symm (volume : Measure (Point 4))
    have hm : MeasurableEmbedding coords.symm := coords.symm.toHomeomorph.measurableEmbedding
    rw [hm.integral_map]
    simp [W]
  have mass : (∫ r : J, mask r ∂Measure.volumeIoiPow 3) = (1:ℝ)/4 := by
    rw [show mask = b.indicator (1 : J → ℝ) from rfl,integral_indicator_one measurableSet_Iio]
    change ((Measure.volumeIoiPow 3) (Iio d)).toReal = _
    rw [Measure.volumeIoiPow_apply_Iio]
    norm_num [d]
  calc
    _ = ∫ x, W x ∂μ := transport
    _ = ∫ z : ({0}ᶜ : Set E), W z.val ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl W,restrict_compl_singleton]
    _ = ∫ z : ({0}ᶜ : Set E), H (homeomorphUnitSphereProd E z) ∂μ.comap Subtype.val :=
      integral_congr_ae (Eventually.of_forall ray)
    _ = ∫ p, H p ∂μ.toSphere.prod (Measure.volumeIoiPow 3) := by
      simpa [E] using μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
        (homeomorphUnitSphereProd E).measurableEmbedding H
    _ = (∫ u : S, φ u ∂μ.toSphere) * ((1:ℝ)/4) := (integral_prod_mul φ mask).trans (by rw [mass])
    _ = _ := by
      rw [sphereArea,(dirHomeomorph 4).measurableEmbedding.integral_map]
      ring

/-- The ordinary volume formula follows from injectivity of this concrete
cone map. The cone image, derivative, polar measure and radial factor are proved. -/
theorem realVolume_support_det_of_inj {K : Body 4} (h₀ : (K : Set (Point 4)) ∈ 𝓝 0)
    (hc : SphereC2 (ambientSupport K)) (hi : InjOn (supportCone K) puncturedBall4) :
    4 * realVolume K = ∫ u, supportFn K u * (tangentHessian (ambientSupport K) u).det ∂sphereArea 4 := by
  have hz : (0 : Point 4) ∈ K := mem_of_mem_nhds h₀
  have pos (u : Dir 4) : 0 ≤ supportFn K u := by
    simpa [dot] using point_le_support K 0 hz u
  have detpos (u : Dir 4) : 0 ≤ (tangentHessian (ambientSupport K) u).det := by
    have hp := tangentHessian_support_posSemidef (hc u)
    rw [← hp.sqrt_mul_self,Matrix.det_mul]
    exact mul_self_nonneg _
  have along (u : Dir 4) (r : ℝ) (hr : 0 < r) :
      |LinearMap.det (fderiv ℝ (supportCone K) (r • u.val)).toLinearMap| =
        supportFn K u * (tangentHessian (ambientSupport K) u).det := by
    rw [supportCone_jacobian_ray (hc u) hr,abs_of_nonneg (mul_nonneg (pos u)
      (detpos u))]
  rw [realVolume_cone_integral h₀ hc hi,integrate_rays4 _ _ along]
  ring

end AFEquality
