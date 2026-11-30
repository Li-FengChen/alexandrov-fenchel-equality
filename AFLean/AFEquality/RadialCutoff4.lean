import AFEquality.VolumeVariation4

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
noncomputable section
namespace AFEquality

private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev coords := EuclideanSpace.equiv (Fin 4) ℝ
private abbrev J := Ioi (0:ℝ)

private theorem radial_slice (a : J) (c : ℝ) :
    (∫ r : J, (Iio a).indicator (fun _ => c) r ∂Measure.volumeIoiPow 3) =
      a.val^4/4*c := by
  rw [integral_indicator measurableSet_Iio,setIntegral_const,measureReal_def,Measure.volumeIoiPow_apply_Iio]
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat]
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ a.val^4/4),smul_eq_mul]

/-- Polar integration with an angularly varying radial cutoff. No smoothness
of the radial profile or positivity of the angular weight is required. -/
theorem integrate_radial_cutoff4 (F : Point 4 → ℝ) (f ρ : Dir 4 → ℝ)
    (hf : Continuous f) (hρ : Continuous ρ) (positive : ∀ u, 0 < ρ u)
    (along : ∀ u : Dir 4, ∀ r : ℝ, 0 < r →
      F (r • u.val) = if r < ρ u then f u else 0) :
    (∫ x, F x) = (∫ u, ρ u^4 * f u ∂sphereArea 4)/4 := by
  let μ := euclideanLebesgue 4
  letI : μ.IsAddHaarMeasure := euclideanLebesgue_isHaar 4
  letI : NoAtoms μ := ⟨fun y => by
    change (Measure.map coords.symm (volume : Measure (Point 4))) {y} = 0
    rw [Measure.map_apply coords.symm.continuous.measurable (measurableSet_singleton _)]
    have pre : coords.symm ⁻¹' {y} = {coords y} := by ext x; exact coords.symm_apply_eq
    rw [pre,measure_singleton]⟩
  let S := sphere (0:E) 1
  let φ := fun u : S => f (dirHomeomorph 4 u)
  let a := fun u : S => (⟨ρ (dirHomeomorph 4 u),positive _⟩ : J)
  let H := fun p : S × J => (Iio (a p.1)).indicator (fun _ => φ p.1) p.2
  have ca : Continuous a := (hρ.comp (dirHomeomorph 4).continuous).subtype_mk _
  have cf : Continuous φ := hf.comp (dirHomeomorph 4).continuous
  have hm : Measurable H := by
    change Measurable ((fun p : S × J => if p.2 ∈ Iio (a p.1) then φ p.1 else 0))
    exact Measurable.ite (measurableSet_lt continuous_snd.measurable (ca.comp continuous_fst).measurable)
      (cf.comp continuous_fst).measurable measurable_const
  have intH : Integrable H (μ.toSphere.prod (Measure.volumeIoiPow 3)) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · apply Eventually.of_forall
      intro u
      have fin : Measure.volumeIoiPow 3 (Iio (a u)) < ⊤ := by
        rw [Measure.volumeIoiPow_apply_Iio]; exact ENNReal.ofReal_lt_top
      have hconst : IntegrableOn (fun _ : J => φ u) (Iio (a u)) (Measure.volumeIoiPow 3) :=
        integrableOn_const.mpr (Or.inr fin)
      exact (integrable_indicator_iff measurableSet_Iio).mpr hconst
    · have eq (u : S) : (∫ r, ‖H (u,r)‖ ∂Measure.volumeIoiPow 3) = (a u).val^4/4*‖φ u‖ := by
        rw [←radial_slice]
        apply integral_congr_ae (Eventually.of_forall fun r => ?_)
        by_cases h : r ∈ Iio (a u) <;> simp [H,h]
      simp_rw [eq]
      exact (((continuous_subtype_val.comp ca).pow 4).div_const 4 |>.mul cf.norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  let W := fun x : E => F (coords x)
  have ray (z : ({0}ᶜ : Set E)) : W z.val = H (homeomorphUnitSphereProd E z) := by
    let p := homeomorphUnitSphereProd E z
    have rad : coords z.val = p.2.val • (dirHomeomorph 4 p.1).val := by
      have e := congrArg (fun x : ({0}ᶜ : Set E) => coords x.val)
        ((homeomorphUnitSphereProd E).symm_apply_apply z)
      exact e.symm.trans (coords.map_smul _ _)
    change F (coords z.val) = H p
    rw [rad,along _ _ p.2.property]
    rfl
  calc
    _ = ∫ x, W x ∂μ := by
      change _ = ∫ x, W x ∂Measure.map coords.symm volume
      have emb : MeasurableEmbedding coords.symm := coords.symm.toHomeomorph.measurableEmbedding
      rw [emb.integral_map]
      simp [W]
    _ = ∫ z : ({0}ᶜ : Set E), W z.val ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl W,restrict_compl_singleton]
    _ = ∫ z : ({0}ᶜ : Set E), H (homeomorphUnitSphereProd E z) ∂μ.comap Subtype.val :=
      integral_congr_ae (Eventually.of_forall ray)
    _ = ∫ p, H p ∂μ.toSphere.prod (Measure.volumeIoiPow 3) := by
      simpa [E] using μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
        (homeomorphUnitSphereProd E).measurableEmbedding H
    _ = ∫ u, (a u).val^4/4 * φ u ∂μ.toSphere := by
      rw [integral_prod _ intH]
      exact integral_congr_ae (Eventually.of_forall fun u => radial_slice (a u) (φ u))
    _ = _ := by
      rw [sphereArea,(dirHomeomorph 4).measurableEmbedding.integral_map,←integral_div]
      exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp [a,φ]; ring)

end AFEquality
