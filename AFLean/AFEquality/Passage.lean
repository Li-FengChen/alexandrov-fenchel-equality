import AFEquality.Estimates
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

open Filter MeasureTheory Set
open scoped Topology

namespace AFEquality

/-- The usual topological support, given by its neighborhood characterization.
This definition also works in the pinned version of mathlib. -/
def measureSupport {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (μ : Measure X) : Set X :=
  {x | ∀ U : Set X, IsOpen U → x ∈ U → μ U ≠ 0}

theorem zeroOnSupport {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (μ : Measure X) (f : X → ℝ) (hc : Continuous f)
    (hi : Integrable (fun x => |f x|) μ) (hz : (∫ x, |f x| ∂μ) = 0) :
    ∀ x ∈ measureSupport μ, f x = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (f x)) hi).1 hz
  have hf : ∀ᵐ x ∂μ, f x = 0 := by
    filter_upwards [hae] with x hx
    exact abs_eq_zero.mp hx
  intro x hx
  by_contra hn
  exact hx {y | f y ≠ 0} (isOpen_ne.preimage hc) hn (ae_iff.mp hf)

/-- All constants are uniform in the approximant j. The inputs 'step' and
'terminal' concern smooth forms only. 'transfer' is the moving-measure limit.
The compactness of the translation vectors is proved, not supplied. -/
theorem liftSmoothChain {V : Type*} [NormedAddCommGroup V] [ProperSpace V]
    (m : ℕ) (energy : ℕ → ℕ → ℝ) (mass : ℕ → ℕ → V → ℝ) (limitMass : V → ℝ)
    (C A k b : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hk : 0 < k)
    (forward : ∀ j i, i < m → energy j (i+1) ≤ C*energy j i)
    (reverse : ∀ j i, i < m → ∀ v, mass j i v ≤ C*(energy j i+mass j (i+1) v))
    (terminal : ∀ j, ∃ v, mass j m v ≤ A*energy j m)
    (coercive : ∀ j v, k*‖v‖ ≤ mass j 0 v+b)
    (transfer : ∀ (v : ℕ → V) (σ : ℕ → ℕ) (v₀ : V), StrictMono σ →
      Tendsto (v ∘ σ) atTop (𝓝 v₀) →
      Tendsto (fun j => mass (σ j) 0 (v (σ j))) atTop (𝓝 (limitMass v₀)))
    (E : ℝ) (initial : Tendsto (fun j => energy j 0) atTop (𝓝 E)) :
    ∃ v, limitMass v ≤ ((fun x : ℝ => C*(1+x*C))^[m] A)*E := by
  choose v hv using terminal
  let D := (fun x : ℝ => C*(1+x*C))^[m] A
  have hb (j : ℕ) : 0 ≤ D ∧ mass j 0 (v j) ≤ D*energy j 0 := by
    obtain ⟨d,hd,h,deq⟩ := commonFit m (energy j) (mass j) C hC (forward j) (reverse j)
      (v j) A hA (hv j)
    change d = D at deq
    exact deq ▸ And.intro hd h
  obtain ⟨U,hU⟩ := (Metric.isBounded_range_of_tendsto _ initial).bddAbove
  have hmem (j : ℕ) : v j ∈ Metric.closedBall (0 : V) ((D*U+b)/k) := by
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hk]
    calc
      ‖v j‖ * k = k * ‖v j‖ := mul_comm _ _
      _ ≤ mass j 0 (v j)+b := coercive j (v j)
      _ ≤ D*U+b := add_le_add_right ((hb j).2.trans
        (mul_le_mul_of_nonneg_left (hU ⟨j,rfl⟩) (hb j).1)) _
  obtain ⟨v₀, _, σ, hσ, hlim⟩ := (isCompact_closedBall (0 : V) _).tendsto_subseq hmem
  refine ⟨v₀, le_of_tendsto_of_tendsto' (transfer v σ v₀ hσ hlim) ?_ (fun j => (hb (σ j)).2)⟩
  exact (tendsto_const_nhds.mul initial).comp hσ.tendsto_atTop

end AFEquality
