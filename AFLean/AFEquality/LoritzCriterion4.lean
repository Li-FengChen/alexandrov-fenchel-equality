import AFEquality.LoritzSufficiency4

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AFEquality

/-- The mixed area measure is selected from the proved existence and uniqueness theorem. -/
def actualMixedArea4 (C D Z : Body 4) : Measure (Dir 4) :=
  Classical.choose (existsUnique_mixedArea4 C D Z)

theorem actualMixedArea4_represents (C D Z : Body 4) :
    representsArea (m := 2) ![C,D] Z (actualMixedArea4 C D Z) :=
  (Classical.choose_spec (existsUnique_mixedArea4 C D Z)).1

/-- Sufficiency stated directly on the canonical measure, with only the fit hypothesis. -/
theorem equality_of_fit4 (C D K L : Body 4) (a : ℝ) (v : Point 4)
    (fit : fits K L (actualMixedArea4 C D standardBall4.val) a v) :
    mixedQ (m := 2) ![C,D] K L ^ 2 = mixedQ ![C,D] K K * mixedQ ![C,D] L L :=
  loritz_sufficiency4 C D K L _ (actualMixedArea4_represents ..) a v fit

/-- Instantiates both concrete test measures in the general reduction.
Only the analytic construction of the approximations remains as an input. -/
theorem loritz4_of_approximation (C D K L : Body 4)
    (pos : 0 < mixedQ (m := 2) ![C,D] K L)
    (smooth : ∀ a : ℝ, 0 < a → mixedQ (m := 2) ![C,D] K L-a*mixedQ ![C,D] L L=0 →
      mixedQ ![C,D] K K-2*a*mixedQ ![C,D] K L+a^2*mixedQ ![C,D] L L=0 →
      ∃ S : Approximation K L (actualMixedArea4 C D standardBall4.val) a 2,
        Tendsto (fun j => S.energy j 0) atTop (𝓝 0)) :
    (mixedQ (m := 2) ![C,D] K L^2 = mixedQ ![C,D] K K*mixedQ ![C,D] L L ↔
      ∃ (a : ℝ) (v : Point 4), 0 < a ∧ fits K L (actualMixedArea4 C D standardBall4.val) a v) := by
  let μ := actualMixedArea4 C D standardBall4.val
  have hμ := actualMixedArea4_represents C D standardBall4.val
  letI := hμ.1
  have test (Z : Body 4) : TestMeasure (m := 2) ![C,D] μ Z :=
    ⟨actualMixedArea4 C D Z, mixedArea_on_ball_support4 C D Z _ _ hμ
      (actualMixedArea4_represents C D Z), actualMixedArea4_represents C D Z⟩
  exact conditionalEquality ![C,D] K L μ pos (test K) (test L) smooth

end AFEquality
