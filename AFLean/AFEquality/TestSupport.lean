import AFEquality.Reduction

open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section

namespace AFEquality

private theorem compl_support_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) : (measureSupport μ)ᶜ = ⋃₀ {U : Set X | IsOpen U ∧ μ U = 0} := by
  ext x
  simp only [Set.mem_compl_iff, measureSupport, Set.mem_setOf_eq, Set.mem_sUnion]
  constructor
  · intro h
    push_neg at h
    obtain ⟨U, ho, hx, hz⟩ := h
    exact ⟨U, ⟨ho, hz⟩, hx⟩
  · rintro ⟨U, ⟨ho, hz⟩, hx⟩ hs
    exact hs U ho hx hz

theorem support_closed {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) : IsClosed (measureSupport μ) := by
  apply isOpen_compl_iff.mp
  rw [compl_support_eq]
  exact isOpen_sUnion (fun _ h => h.1)

theorem ae_on_support {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) : ∀ᵐ x ∂μ, x ∈ measureSupport μ := by
  rw [ae_iff]
  change μ (measureSupport μ)ᶜ = 0
  rw [compl_support_eq]
  obtain ⟨T, count, sub, cov⟩ :=
    TopologicalSpace.isOpen_sUnion_countable {U : Set X | IsOpen U ∧ μ U = 0} (fun _ h => h.1)
  rw [← cov]
  exact (measure_sUnion_null_iff count).2 (fun U hU => (sub hU).2)

/-- Concentration of the weak limit on a fixed closed set on the sphere.
The closed set may be empty and the measures need not be probability measures. -/
theorem closedSupport_of_weak {n : ℕ} {S : Set (Dir n)} (hS : IsClosed S)
    {ν : Measure (Dir n)} [IsFiniteMeasure ν] (νj : ℕ → Measure (Dir n))
    (inside : ∀ j, ∀ᵐ u ∂(νj j), u ∈ S)
    (weak : ∀ φ : Dir n → ℝ, Continuous φ →
      Tendsto (fun j => ∫ u, φ u ∂(νj j)) atTop (𝓝 (∫ u, φ u ∂ν))) :
    ∀ᵐ u ∂ν, u ∈ S := by
  classical
  obtain ⟨φ, hc, hn, hφ⟩ : ∃ φ : Dir n → ℝ,
      Continuous φ ∧ (∀ u, 0 ≤ φ u) ∧ ∀ u, u ∈ S ↔ φ u = 0 := by
    by_cases hs : S.Nonempty
    · exact ⟨fun u => Metric.infDist u S, Metric.continuous_infDist_pt S,
        fun _ => Metric.infDist_nonneg, fun _ => hS.mem_iff_infDist_zero hs⟩
    · refine ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, ?_⟩
      simp [Set.not_nonempty_iff_eq_empty.mp hs]
  have hz (j : ℕ) : (∫ u, φ u ∂(νj j)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [inside j] with u hu
    exact (hφ u).1 hu
  have lim := weak φ hc
  simp only [hz] at lim
  have hi : (∫ u, φ u ∂ν) = 0 := (tendsto_nhds_unique tendsto_const_nhds lim).symm
  have hae := (integral_eq_zero_iff_of_nonneg hn (sphere_integrable ν hc)).1 hi
  filter_upwards [hae] with u hu
  exact (hφ u).2 hu

/-- Build the test measure used in the reverse implication from measures
of smooth summands. The domination factor may grow with the approximant. -/
def TestMeasure.of_weakly_dominated {m : ℕ} {C : Fin m → Body (m+2)}
    {μ ν : Measure (Dir (m+2))} {Z : Body (m+2)} (hr : representsArea C Z ν)
    (νj : ℕ → Measure (Dir (m+2)))
    (dom : ∀ j, ∃ b : ℝ≥0∞, νj j ≤ b • μ)
    (weak : ∀ φ : Dir (m+2) → ℝ, Continuous φ →
      Tendsto (fun j => ∫ u, φ u ∂(νj j)) atTop (𝓝 (∫ u, φ u ∂ν))) :
    TestMeasure C μ Z := by
  letI := hr.1
  refine ⟨ν, closedSupport_of_weak (support_closed μ) νj ?_ weak, hr⟩
  intro j
  obtain ⟨b, hb⟩ := dom j
  exact (Measure.absolutelyContinuous_of_le_smul hb).ae_le (ae_on_support μ)


/-- Reconstruct both fields of the nonsmooth test measure from smooth bodies.
The balance equation is the area-measure identity for a summand of a dilate
of the ball; weak convergence and volume continuity concern ordinary tests. -/
def TestMeasure.of_smooth_summands {m : ℕ} {C : Fin m → Body (m+2)}
    {μ ν : Measure (Dir (m+2))} [IsFiniteMeasure ν] {Z : Body (m+2)}
    (Zj : ℕ → Body (m+2)) (νj τj : ℕ → Measure (Dir (m+2))) (b : ℕ → ℝ≥0∞)
    (rep : ∀ j, representsArea C (Zj j) (νj j))
    (balance : ∀ j, νj j + τj j = b j • μ)
    (weak : ∀ φ : Dir (m+2) → ℝ, Continuous φ →
      Tendsto (fun j => ∫ u, φ u ∂(νj j)) atTop (𝓝 (∫ u, φ u ∂ν)))
    (volumes : ∀ X : Body (m+2),
      Tendsto (fun j => mixedQ C X (Zj j)) atTop (𝓝 (mixedQ C X Z))) :
    TestMeasure C μ Z := by
  apply TestMeasure.of_weakly_dominated (ν := ν) _ νj _ weak
  · refine ⟨inferInstance, ?_⟩
    intro X
    have lim := weak (supportFn X) (supportFn_continuous X)
    simp only [(rep _).2 X] at lim
    exact tendsto_nhds_unique lim (tendsto_const_nhds.mul (volumes X))
  · intro j
    refine ⟨b j, ?_⟩
    rw [← balance]
    exact Measure.le_add_right le_rfl

end AFEquality
