import AFEquality.JointFacetMoments

open MeasureTheory Set Filter
open scoped BigOperators Topology CompactlySupported ENNReal
noncomputable section
namespace AFEquality

open private AFEquality.positive_support_of_interior from AFEquality.TupleRadical in
/-- An area representation in dimension m+2 gives the positive finite
polytope area representation in dimension m+3. The limiting measure is
chosen once for all tests using compactness and the Riesz representation theorem. -/
theorem finite_area_next {m : ℕ} (area : ∀ C : Fin m → Body (m+2), areaFamily C) :
    FiniteAreaRepresentation (m+1) := by
  classical
  intro C Z fc fz
  let I := {X : Body (m+3) // FiniteHull X}
  obtain ⟨_,V,origin,_,_⟩ := coordinate_simplex_in (n := m+2) (U := univ) univ_mem
  let T : I := ⟨fanVertexHull V.vertex,range V.vertex,finite_range _,rfl⟩
  haveI : Nonempty (Dir (m+3)) := ⟨simplexDirections (m+2) 0⟩
  obtain ⟨u,_,least⟩ := isCompact_univ.exists_isMinOn univ_nonempty (supportFn_continuous T.val).continuousOn
  let a := supportFn T.val u
  have pa : 0<a := AFEquality.positive_support_of_interior T.val (mem_interior_iff_mem_nhds.mp origin) u
  choose μ fin exactJ using fun J : Finset I => joint_polytope_area_moments area C Z fc fz (insert T J)
  letI (J : Finset I) : IsFiniteMeasure (μ J) := fin J
  let M := (((m+3:ℕ):ℝ)*mixedQ C T.val Z)/a
  have mass (J : Finset I) : (μ J).real univ ≤ M := by
    apply (le_div_iff₀ pa).mpr
    have le : (∫ _ : Dir (m+3),a ∂μ J)≤∫ z,supportFn T.val z ∂μ J :=
      integral_mono (integrable_const _) (sphere_integrable _ (supportFn_continuous _)) (fun z => least (mem_univ z))
    rw [integral_const,smul_eq_mul,exactJ J T (Finset.mem_insert_self _ _)] at le
    exact le
  let U := Ultrafilter.of (atTop : Filter (Finset I))
  let E (f : C_c(Dir (m+3),ℝ)) (J : Finset I) := ∫ u,f u ∂μ J
  have existsLim (f : C_c(Dir (m+3),ℝ)) : ∃ l,Tendsto (E f) U (𝓝 l) := by
    let d := ‖f.toContinuousMap‖*M
    have bound (J : Finset I) : E f J ∈ Metric.closedBall 0 d := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (norm_integral_le_of_norm_le_const (μ := μ J)
        (Eventually.of_forall fun z => f.toContinuousMap.norm_coe_le_norm z)).trans
        (mul_le_mul_of_nonneg_left (mass J) (norm_nonneg _))
    obtain ⟨l,_,lim⟩ := (isCompact_closedBall (0:ℝ) d).ultrafilter_le_nhds' (U.map (E f))
      (show ∀ᶠ J in (U : Filter (Finset I)), E f J ∈ Metric.closedBall 0 d from Eventually.of_forall bound)
    exact ⟨l,lim⟩
  choose ev lim using existsLim
  let L : C_c(Dir (m+3),ℝ) →ₗ[ℝ] ℝ := {
    toFun := ev
    map_add' := by
      intro f g
      apply tendsto_nhds_unique (lim (f+g))
      apply ((lim f).add (lim g)).congr'
      exact Eventually.of_forall fun J => (integral_add (sphere_integrable _ f.continuous) (sphere_integrable _ g.continuous)).symm
    map_smul' := by
      intro c f
      apply tendsto_nhds_unique (lim (c • f))
      apply (tendsto_const_nhds.mul (lim f)).congr'
      exact Eventually.of_forall fun J => (integral_const_mul c _).symm }
  have positive (f : C_c(Dir (m+3),ℝ)) (hf : 0≤f) : 0≤L f :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (lim f) (fun J => integral_nonneg hf)
  let ν := RealRMK.rieszMeasure positive
  have hν : IsFiniteMeasure ν := by dsimp [ν,RealRMK.rieszMeasure]; infer_instance
  refine ⟨ν,hν,?_⟩
  intro X fx
  let D : I := ⟨X,fx⟩
  let f : C_c(Dir (m+3),ℝ) := ⟨⟨supportFn X,supportFn_continuous X⟩,HasCompactSupport.of_compactSpace _⟩
  change (∫ z,f z ∂ν)=_
  rw [RealRMK.integral_rieszMeasure positive f]
  apply tendsto_nhds_unique (lim f)
  apply tendsto_const_nhds.congr'
  have eventuallyD : ∀ᶠ J : Finset I in atTop,D ∈ J :=
    (eventually_ge_atTop ({D} : Finset I)).mono (fun _ h => h (Finset.mem_singleton_self D))
  filter_upwards [eventuallyD.filter_mono (Ultrafilter.of_le (atTop : Filter (Finset I)))] with J hj
  exact (exactJ J D (Finset.mem_insert_of_mem hj)).symm

/-- The Euclidean mixed area exists in every dimension involved in AF.
All bodies may have empty interior. -/
theorem all_euclidean_area_families (m : ℕ) (C : Fin m → Body (m+2)) : areaFamily C := by
  induction m with
  | zero => exact planar_area_unconditional C
  | succ m ih => exact area_of_finite_area (finite_area_next ih) C

/-- Closed positive-mixed-volume equality theorem with full-dimensional
references, in all ambient dimensions n>=2. -/
theorem paper_unconditional : PaperTheorem :=
  paper_of_finite_area_from_five (fun k => finite_area_next (all_euclidean_area_families (k+2)))

end AFEquality
