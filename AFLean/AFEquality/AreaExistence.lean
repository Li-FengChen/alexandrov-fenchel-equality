import AFEquality.AreaContinuity
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

open MeasureTheory Set Filter
open scoped Topology CompactlySupported ENNReal
noncomputable section
namespace AFEquality

/-- Representability by a finite positive mixed area measure is closed under
joint Hausdorff limits. The approximants need not be nested or have a common
curvature bound. No measure or subsequential measure limit at the target is supplied. -/
theorem existsUnique_area_of_hausdorff {m : ℕ} {B Z : Body (m+2)} (hB : isUnitBall B)
    {C : Fin m → Body (m+2)} (Cj : ℕ → Fin m → Body (m+2)) (Zj : ℕ → Body (m+2))
    (μj : ℕ → Measure (Dir (m+2))) (rep : ∀ j, representsArea (Cj j) (Zj j) (μj j))
    (hC : ∀ i, Tendsto (fun j => Cj j i) atTop (𝓝 (C i)))
    (hZ : Tendsto Zj atTop (𝓝 Z)) : ∃! μ, representsArea C Z μ := by
  classical
  letI (j : ℕ) : IsFiniteMeasure (μj j) := (rep j).1
  have moments (X : Body (m+2)) :
      Tendsto (fun j => ∫ u, supportFn X u ∂μj j) atTop
        (𝓝 (((m+2 : ℕ) : ℝ)*mixedQ C X Z)) := by
    simp_rw [(rep _).2 X]
    exact tendsto_const_nhds.mul (mixedQ_tendsto_tuple X Cj Zj hC hZ)
  have massLim := moments B
  simp only [unitBall_support hB, integral_const, smul_eq_mul, mul_one] at massLim
  obtain ⟨M,hM⟩ := (Metric.isBounded_range_of_tendsto _ massLim).bddAbove
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let I (f : C_c(Dir (m+2),ℝ)) (j : ℕ) := ∫ u, f u ∂μj j
  have existsLim (f : C_c(Dir (m+2),ℝ)) : ∃ l, Tendsto (I f) U (𝓝 l) := by
    let d := ‖f.toContinuousMap‖ * M
    have hbound (j : ℕ) : I f j ∈ Metric.closedBall 0 d := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (norm_integral_le_of_norm_le_const (μ := μj j)
        (Eventually.of_forall fun u => f.toContinuousMap.norm_coe_le_norm u)).trans
        (mul_le_mul_of_nonneg_left (hM (mem_range_self j)) (norm_nonneg _))
    obtain ⟨l,_,hl⟩ := (isCompact_closedBall (0:ℝ) d).ultrafilter_le_nhds'
      (U.map (I f)) (show ∀ᶠ j in (U : Filter ℕ), I f j ∈ Metric.closedBall 0 d
        from Eventually.of_forall hbound)
    exact ⟨l,hl⟩
  choose evaluation evLimit using existsLim
  let Λ : C_c(Dir (m+2),ℝ) →ₗ[ℝ] ℝ := {
    toFun := evaluation
    map_add' := by
      intro f g
      apply tendsto_nhds_unique (evLimit (f+g))
      have h := (evLimit f).add (evLimit g)
      apply h.congr'
      exact Eventually.of_forall fun j => (integral_add (sphere_integrable _ f.continuous)
        (sphere_integrable _ g.continuous)).symm
    map_smul' := by
      intro c f
      apply tendsto_nhds_unique (evLimit (c • f))
      apply (tendsto_const_nhds.mul (evLimit f)).congr'
      exact Eventually.of_forall fun j => (integral_const_mul c _).symm }
  have positive (f : C_c(Dir (m+2),ℝ)) (hf : 0 ≤ f) : 0 ≤ Λ f :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (evLimit f) (fun j => integral_nonneg hf)
  let μ := RealRMK.rieszMeasure positive
  have hfin : IsFiniteMeasure μ := by
    dsimp [μ,RealRMK.rieszMeasure]
    infer_instance
  have hr : representsArea C Z μ := by
    refine ⟨hfin, fun X => ?_⟩
    let f : C_c(Dir (m+2),ℝ) :=
      ⟨⟨supportFn X,supportFn_continuous X⟩, HasCompactSupport.of_compactSpace _⟩
    calc
      (∫ u, supportFn X u ∂μ) = Λ f := RealRMK.integral_rieszMeasure positive f
      _ = _ := tendsto_nhds_unique (evLimit f)
        ((moments X).mono_left (Ultrafilter.of_le _))
  exact ⟨μ,hr,fun ν hν => representsArea_unique hB hν hr⟩

/-- Build the nonsmooth test measure with its support condition directly from
smooth summands. Its existence, its representation and its concentration on
the reference support are all conclusions. -/
theorem testMeasure_of_approximating_summands {m : ℕ} {B Z : Body (m+2)} (hB : isUnitBall B)
    {C : Fin m → Body (m+2)} {μ : Measure (Dir (m+2))}
    (Zj : ℕ → Body (m+2)) (νj τj : ℕ → Measure (Dir (m+2))) (b : ℕ → ℝ≥0∞)
    (rep : ∀ j, representsArea C (Zj j) (νj j)) (balance : ∀ j, νj j + τj j = b j • μ)
    (lim : Tendsto Zj atTop (𝓝 Z)) : Nonempty (TestMeasure C μ Z) := by
  obtain ⟨ν,hr,_⟩ := existsUnique_area_of_hausdorff hB (fun _ => C) Zj νj rep
    (fun _ => tendsto_const_nhds) lim
  exact ⟨TestMeasure.from_represented_summands hB hr Zj νj τj b rep balance lim⟩

end AFEquality
