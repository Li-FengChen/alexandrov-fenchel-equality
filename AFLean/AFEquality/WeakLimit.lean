import AFEquality.MeasureGeometry
import AFEquality.Analysis

open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
namespace AFEquality

theorem dot_sub_bound {n : ℕ} (v w : Point n) (u : Dir n) :
    |dot v u.val - dot w u.val| ≤ (n : ℝ) * ‖v-w‖ := by
  have hcoord (i : Fin n) : |u.val i| ≤ 1 := by
    have hh : u.val i*u.val i ≤ 1 := calc
      _ ≤ ∑ j, u.val j*u.val j := Finset.single_le_sum
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      _ = 1 := u.property
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u.val i + 1)],
      by nlinarith [sq_nonneg (u.val i - 1)]⟩
  unfold dot
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |v i*u.val i - w i*u.val i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖v-w‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_mul, abs_mul]
      calc
        _ ≤ |v i-w i| * 1 := mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg _)
        _ ≤ _ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v-w) i
    _ = _ := by simp

/-- Inputs are ordinary weak convergence against fixed continuous functions
and a uniform approximation to the support-function difference. -/
structure WeakData {n : ℕ} (μ : Measure (Dir n)) (f : Dir n → ℝ) where
  ν : ℕ → Measure (Dir n)
  finite : ∀ j, IsFiniteMeasure (ν j)
  g : ℕ → Dir n → ℝ
  continuous_g : ∀ j, Continuous (g j)
  δ : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ δ j
  tends : Tendsto δ atTop (𝓝 0)
  close : ∀ j u, |g j u - f u| ≤ δ j
  weak : ∀ φ : Dir n → ℝ, Continuous φ →
    Tendsto (fun j => ∫ u, φ u ∂ν j) atTop (𝓝 (∫ u, φ u ∂μ))

/-- The measure masses are bounded even though the measures vary. -/
theorem WeakData.massBound {n : ℕ} {μ : Measure (Dir n)} {f : Dir n → ℝ}
    (W : WeakData μ f) : ∃ M, ∀ j, (W.ν j).real univ ≤ M := by
  obtain ⟨M,hM⟩ := (Metric.isBounded_range_of_tendsto _
    (W.weak (fun _ => 1) continuous_const)).bddAbove
  exact ⟨M,fun j => by simpa [integral_const, Measure.real] using hM (Set.mem_range_self j)⟩

/-- The limit of the actual residual integrals along any convergent subsequence
of translation vectors. The varying-test convergence is a conclusion. -/
theorem WeakData.translatedLimit {n : ℕ} {μ : Measure (Dir n)} {f : Dir n → ℝ}
    (W : WeakData μ f) (hf : Continuous f) (v : ℕ → Point n) (σ : ℕ → ℕ) (w : Point n)
    (hσ : StrictMono σ) (hv : Tendsto (v ∘ σ) atTop (𝓝 w)) :
    Tendsto (fun j => ∫ u, |W.g (σ j) u - dot (v (σ j)) u.val| ∂W.ν (σ j))
      atTop (𝓝 (∫ u, |f u - dot w u.val| ∂μ)) := by
  letI (j : ℕ) : IsFiniteMeasure (W.ν (σ j)) := W.finite _
  obtain ⟨M,hM⟩ := W.massBound
  have hfix := (hf.sub ((dot_continuous w).comp continuous_subtype_val)).abs
  have hd := (hv.sub (tendsto_const_nhds (x := w))).norm
  have hzero : Tendsto (fun j => ‖v (σ j)-w‖) atTop (𝓝 0) := by simpa [Function.comp_def] using hd
  apply movingIntegral (fun j => W.ν (σ j)) (fun u => |f u - dot w u.val|) _
    (fun j => W.δ (σ j) + n*‖v (σ j)-w‖) M _
  · intro j; exact add_nonneg (W.nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  · simpa using (W.tends.comp hσ.tendsto_atTop).add ((tendsto_const_nhds (x := (n : ℝ))).mul hzero)
  · exact fun j => hM (σ j)
  · intro j u
    apply (abs_abs_sub_abs_le_abs_sub _ _).trans
    rw [show W.g (σ j) u - dot (v (σ j)) u.val - (f u-dot w u.val) =
      (W.g (σ j) u-f u)-(dot (v (σ j)) u.val-dot w u.val) by ring]
    exact (abs_sub _ _).trans (add_le_add (W.close _ _) (dot_sub_bound _ _ _))
  · exact fun _ => sphere_integrable _ hfix
  · exact fun j => sphere_integrable _ (((W.continuous_g _).sub
      ((dot_continuous (v (σ j))).comp continuous_subtype_val)).abs)
  · exact (W.weak _ hfix).comp hσ.tendsto_atTop

end AFEquality
