import AFEquality.LoritzCriterion4

open MeasureTheory Metric Set Filter
open scoped Topology Pointwise
noncomputable section
namespace AFEquality

/-- Every nonempty relatively open set on the coordinate unit sphere has
positive spherical area, by the open cone it cuts from the unit ball. -/
theorem sphereArea_open_pos4 : (sphereArea 4).IsOpenPosMeasure := by
  let E := EuclideanSpace ℝ (Fin 4)
  let μ := euclideanLebesgue 4
  haveI : μ.IsAddHaarMeasure := euclideanLebesgue_isHaar 4
  let S := sphere (0 : E) 1
  let r : Ioi (0:ℝ) := ⟨1,show (0:ℝ)<1 by norm_num⟩
  haveI : μ.toSphere.IsOpenPosMeasure := by
    constructor
    intro U hu hne
    rw [μ.toSphere_apply' hu.measurableSet, ←μ.toSphere_apply_aux U r]
    apply mul_ne_zero
    · norm_num [E,finrank_euclideanSpace_fin]
    · let f := homeomorphUnitSphereProd E
      have os := ((hu.prod (isOpen_Iio (a := r))).preimage f.continuous)
      have om := (isClosed_singleton (X := E) (x := 0)).isOpen_compl.isOpenMap_subtype_val
      apply (om _ os).measure_ne_zero μ
      obtain ⟨z,hz⟩ := hne
      let t : Ioi (0:ℝ) := ⟨1/2,by norm_num⟩
      have ht : t < r := by change (1/2:ℝ) < 1; norm_num
      exact ⟨_,f.symm (z,t),by simpa [f] using (show (z,t) ∈ U ×ˢ Iio r from ⟨hz,ht⟩),rfl⟩
  exact (dirHomeomorph 4).continuous.isOpenPosMeasure_map (dirHomeomorph 4).surjective

def translationMoment4 (v : Point 4) := ∫ u : Dir 4, |dot v u.val| ∂sphereArea 4

theorem translationMoment4_continuous : Continuous translationMoment4 := by
  let F : C(Point 4 × Dir 4,ℝ) := ⟨fun p => |dot p.1 p.2.val|,by
    unfold dot
    exact (continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).mul
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))).abs⟩
  exact (continuous_sphere_integral (sphereArea 4)).comp F.curry.continuous

private def coordinateDir (i : Fin 4) : Dir 4 :=
  ⟨Pi.single i 1,by
    classical
    simp [dot, Pi.single_apply]⟩

theorem translationMoment4_pos {v : Point 4} (hv : v ≠ 0) : 0 < translationMoment4 v := by
  letI := sphereArea_open_pos4
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hc := ((dot_continuous v).comp (continuous_subtype_val (p := fun x : Point 4 => dot x x=1))).abs
  have z := integral_nonneg (μ := sphereArea 4) (fun u : Dir 4 => abs_nonneg (dot v u.val))
  apply lt_of_le_of_ne z
  intro h
  have ae := (integral_eq_zero_iff_of_nonneg (fun u : Dir 4 => abs_nonneg (dot v u.val))
    (sphere_integrable _ hc)).mp h.symm
  have eq := Measure.eq_of_ae_eq ae hc continuous_const
  have ei := congrFun eq (coordinateDir i)
  simp [coordinateDir,dot,Pi.single_apply,mul_ite,hi] at ei

theorem translationMoment4_smul (r : ℝ) (v : Point 4) :
    translationMoment4 (r • v) = |r| * translationMoment4 v := by
  unfold translationMoment4
  rw [←integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall fun u => ?_)
  have e : dot (r • v) u.val = r*dot v u.val := by
    simp [dot,Finset.mul_sum,mul_assoc]
  rw [e,abs_mul]

/-- A single strictly positive constant works for every translation vector. -/
theorem sphere_uniform_translation4 :
    ∃ k : ℝ, 0 < k ∧ ∀ v : Point 4, k*‖v‖ ≤ translationMoment4 v := by
  let S := sphere (0 : Point 4) 1
  have ne : S.Nonempty := by
    exact (NormedSpace.sphere_nonempty (E := Point 4)).mpr (by norm_num)
  obtain ⟨w,hw,hm⟩ := (isCompact_sphere (0 : Point 4) 1).exists_isMinOn ne
    translationMoment4_continuous.continuousOn
  have wn : ‖w‖=1 := by simpa [S,mem_sphere] using hw
  refine ⟨translationMoment4 w,translationMoment4_pos (fun e => by simp [e] at wn),?_⟩
  intro v
  by_cases h : v=0
  · subst v
    simpa only [norm_zero,mul_zero] using (integral_nonneg (μ := sphereArea 4)
      (fun u : Dir 4 => abs_nonneg (dot (0:Point 4) u.val)))
  · have p := norm_pos_iff.mpr h
    have hn : ‖v‖⁻¹ • v ∈ S := by
      simp [S,mem_sphere,norm_smul,abs_of_pos p, p.ne']
    have e : translationMoment4 w ≤ translationMoment4 (‖v‖⁻¹ • v) := hm hn
    rw [translationMoment4_smul,abs_inv,abs_of_pos p] at e
    calc
      _ ≤ (‖v‖⁻¹ * translationMoment4 v)*‖v‖ := mul_le_mul_of_nonneg_right e p.le
      _ = _ := by field_simp

end AFEquality
