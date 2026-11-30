import AFEquality.AreaDomination4

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AFEquality

private theorem dominated_smooth_test (C D : Body 4) (Z : C2Body4) (μ ν : Measure (Dir 4))
    (hμ : representsArea (m := 2) ![C,D] standardBall4.val μ)
    (hν : representsArea (m := 2) ![C,D] Z.val ν) :
    ∃ b : ℝ, ∀ (φ : Dir 4 → ℝ), Continuous φ → (∀ u, 0 ≤ φ u) →
      (∫ u, φ u ∂ν) ≤ b * ∫ u, φ u ∂μ := by
  obtain ⟨b,_,bound⟩ := Z.density_dominated
  obtain ⟨Cs,hC⟩ := exists_smooth_hausdorff4 C
  obtain ⟨Ds,hD⟩ := exists_smooth_hausdorff4 D
  let refs := fun j => ![(Cs j).val,(Ds j).val]
  have limC (i : Fin 2) : Tendsto (fun j => refs j i) atTop (𝓝 (![C,D] i)) := by
    fin_cases i <;> first | exact hC | exact hD
  have limit (Y : C2Body4) (τ : Measure (Dir 4)) (rep : representsArea (m := 2) ![C,D] Y.val τ) :=
    mixedArea_weak_of_hausdorff (euclideanBall_isUnit 4) rep refs (fun _ => Y.val)
      (fun j => Y.mixedArea (Cs j) (Ds j)) (fun j => Y.mixedArea_represents (Cs j) (Ds j))
      limC tendsto_const_nhds
  refine ⟨b,fun φ hc pos => ?_⟩
  apply le_of_tendsto_of_tendsto' (limit Z ν hν φ hc)
    ((tendsto_const_nhds (x := b)).mul (limit standardBall4 μ hμ φ hc))
  intro j
  change (∫ u : Dir 4, φ u ∂Z.mixedArea (Cs j) (Ds j)) ≤
    b*(∫ u : Dir 4, φ u ∂standardBall4.mixedArea (Cs j) (Ds j))
  rw [C2Body4.mixedArea_integral,C2Body4.mixedArea_integral]
  rw [←integral_const_mul]
  apply integral_mono (sphere_integrable _ (hc.mul (Z.mixedDensity_continuous _ _)))
    (sphere_integrable _ (continuous_const.mul (hc.mul (standardBall4.mixedDensity_continuous _ _))))
  intro u
  simpa only [mul_left_comm (φ u) b] using mul_le_mul_of_nonneg_left (bound (Cs j) (Ds j) u) (pos u)

/-- For arbitrary references the represented mixed area of Z is concentrated
on the ball-reference support. The approximation constant may depend on Zj. -/
theorem mixedArea_on_ball_support4 (C D Z : Body 4) (μ ν : Measure (Dir 4))
    (hμ : representsArea (m := 2) ![C,D] standardBall4.val μ)
    (hν : representsArea (m := 2) ![C,D] Z ν) : ∀ᵐ u ∂ν, u ∈ measureSupport μ := by
  classical
  letI := hν.1
  obtain ⟨Zs,hZ⟩ := exists_smooth_hausdorff4 Z
  choose νj rep _ using fun j => existsUnique_mixedArea4 C D (Zs j).val
  apply closedSupport_of_weak (support_closed μ) νj _ (mixedArea_weak_of_hausdorff
    (euclideanBall_isUnit 4) hν (fun _ => ![C,D]) (fun j => (Zs j).val) νj rep
    (fun _ => tendsto_const_nhds) hZ)
  intro j
  letI := (rep j).1
  let S := measureSupport μ
  have closed : IsClosed S := support_closed μ
  obtain ⟨φ,hc,hn,hφ⟩ : ∃ φ : Dir 4 → ℝ, Continuous φ ∧ (∀ u, 0 ≤ φ u) ∧
      ∀ u, u ∈ S ↔ φ u = 0 := by
    by_cases hs : S.Nonempty
    · exact ⟨fun u => Metric.infDist u S,Metric.continuous_infDist_pt S,
        fun _ => Metric.infDist_nonneg,fun _ => closed.mem_iff_infDist_zero hs⟩
    · exact ⟨fun _ => 1,continuous_const,fun _ => zero_le_one,by simp [Set.not_nonempty_iff_eq_empty.mp hs]⟩
  have zero : (∫ u, φ u ∂μ) = 0 := integral_eq_zero_of_ae ((ae_on_support μ).mono fun u hu => (hφ u).mp hu)
  obtain ⟨b,bd⟩ := dominated_smooth_test C D (Zs j) μ (νj j) hμ (rep j)
  have upper := bd φ hc hn
  rw [zero,mul_zero] at upper
  have e := (integral_eq_zero_iff_of_nonneg hn (sphere_integrable (νj j) hc)).mp
    (upper.antisymm (integral_nonneg hn))
  exact e.mono fun u hu => (hφ u).mpr hu

/-- The sufficient direction of Loritz A for all four-dimensional ambient
reference pairs; neither reference needs to have interior for this direction. -/
theorem loritz_sufficiency4 (C D K L : Body 4) (μ : Measure (Dir 4))
    (rep : representsArea (m := 2) ![C,D] standardBall4.val μ) (a : ℝ) (v : Point 4)
    (fit : fits K L μ a v) :
    mixedQ (m := 2) ![C,D] K L ^ 2 = mixedQ ![C,D] K K * mixedQ ![C,D] L L := by
  have identity (Z : Body 4) : mixedQ (m := 2) ![C,D] K Z = a*mixedQ ![C,D] L Z := by
    obtain ⟨ν,hν,_⟩ := existsUnique_mixedArea4 C D Z
    exact pairFromFit fit ⟨ν,mixedArea_on_ball_support4 C D Z μ ν rep hν,hν⟩
  have k := identity K
  rw [mixedQ_comm _ L K] at k
  rw [k]
  linear_combination (mixedQ (m := 2) ![C,D] K L) * identity L

end AFEquality
