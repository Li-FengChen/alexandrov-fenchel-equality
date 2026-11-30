import AFEquality.Passage

open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace AFEquality

/-- Local-to-integral part of (14). After division by the positive density,
D is the signed curvature density and H is its pointwise Bochner majorant. -/
theorem integratedBochner {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (r D H : X → ℝ) (hr : ∀ᵐ x ∂μ, 1 ≤ r x) (hH : ∀ᵐ x ∂μ, 0 ≤ H x)
    (hpt : ∀ᵐ x ∂μ, D x ≤ H x)
    (hi : Integrable (fun x => (r x-1)*D x) μ) (hj : Integrable (fun x => r x*H x) μ) :
    (∫ x, (r x-1)*D x ∂μ) ≤ ∫ x, r x*H x ∂μ := by
  apply integral_mono_ae hi hj
  filter_upwards [hr,hH,hpt] with x hx hy hz
  calc
    _ ≤ (r x-1)*H x := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hx)
    _ ≤ _ := by linarith

/-- Dirichlet-form identity underlying (7), after the Sobolev chain rule
has identified the gradient of the absolute value a.e. The zero level is
included in the hypothesis, as is justified by zero gradient there a.e. -/
theorem absDirichletEnergy {X V : Type*} [MeasurableSpace X] [AddCommGroup V] [Module ℝ V]
    (μ : Measure X) (f c : X → ℝ) (grad gradAbs : X → V)
    (P : X → V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (chain : ∀ᵐ x ∂μ, gradAbs x = if f x < 0 then -grad x else grad x) :
    (∫ x, c x*|f x|^2 - P x (gradAbs x) (gradAbs x) ∂μ) =
      ∫ x, c x*(f x)^2 - P x (grad x) (grad x) ∂μ := by
  apply integral_congr_ae
  filter_upwards [chain] with x hx
  by_cases ht : f x < 0 <;> simp [hx, ht, sq_abs]

/-- Uniform perturbation of the integrands and convergence tested on the
fixed limiting integrand imply convergence of the moving integrals. -/
theorem movingIntegral {X : Type*} [MeasurableSpace X] (μ : ℕ → Measure X)
    [∀ j, IsFiniteMeasure (μ j)] (f : X → ℝ) (g : ℕ → X → ℝ)
    (δ : ℕ → ℝ) (M I : ℝ) (hδ : ∀ j, 0 ≤ δ j) (hδlim : Tendsto δ atTop (𝓝 0))
    (hM : ∀ j, (μ j).real univ ≤ M)
    (hclose : ∀ j x, |g j x-f x| ≤ δ j)
    (hf : ∀ j, Integrable f (μ j)) (hg : ∀ j, Integrable (g j) (μ j))
    (weak : Tendsto (fun j => ∫ x, f x ∂μ j) atTop (𝓝 I)) :
    Tendsto (fun j => ∫ x, g j x ∂μ j) atTop (𝓝 I) := by
  have he j : |(∫ x, g j x ∂μ j) - (∫ x, f x ∂μ j)| ≤ M*δ j := by
    rw [← integral_sub (hg j) (hf j)]
    calc
      _ ≤ ∫ x, |g j x-f x| ∂μ j := abs_integral_le_integral_abs
      _ ≤ ∫ _ : X, δ j ∂μ j := integral_mono ((hg j).sub (hf j)).abs (integrable_const _) (hclose j)
      _ ≤ _ := by
        simpa [integral_const, smul_eq_mul, Measure.real] using
          mul_le_mul_of_nonneg_right (hM j) (hδ j)
  have ht : Tendsto (fun j => (∫ x, g j x ∂μ j) - (∫ x, f x ∂μ j)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun j => by simpa [Real.norm_eq_abs] using he j)
    simpa using (tendsto_const_nhds (x := M)).mul hδlim
  simpa using ht.add weak

end AFEquality
