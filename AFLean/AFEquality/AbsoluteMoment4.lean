import AFEquality.RoundedEnergy4
import AFEquality.SmoothAbsolute

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AFEquality.SmoothPair4

/-- The actual curvature operator pairing, also defined for continuous first slots. -/
def smoothQ (P : SmoothPair4) (F G : Point 4 → ℝ) : ℝ :=
  ∫ u : Dir 4, F u.val * P.operator G u ∂P.weightedMeasure (sphereArea 4)

/-- The absolute moment against the actual mixed area measure. -/
def absMoment (P : SmoothPair4) (F : Point 4 → ℝ) (T : C2Body4) : ℝ :=
  (∫ u : Dir 4, |F u.val| ∂actualMixedArea4 P.first P.second T.val)/4

private theorem smooth_test_pair (P : SmoothPair4) (F : Point 4 → ℝ) (T : C2Body4) :
    P.smoothQ F (ambientSupport T.val) =
    (∫ u : Dir 4, F u.val ∂actualMixedArea4 P.first P.second T.val)/4 := by
  let C : C2Body4 := ⟨_,P.firstC2⟩
  let D : C2Body4 := ⟨_,P.secondC2⟩
  have eq : T.mixedArea C D = actualMixedArea4 P.first P.second T.val :=
    representsArea_unique (euclideanBall_isUnit 4) (T.mixedArea_represents C D)
      (actualMixedArea4_represents P.first P.second T.val)
  rw [smoothQ,P.weighted_pairing,←eq,T.mixedArea_integral,←integral_div]
  rfl

theorem rounded_pair_limit (P : SmoothPair4) {F : Point 4 → ℝ} (hf : SphereC2 F)
    (T : C2Body4) {ε : ℕ → ℝ} (he : ∀ j, 0 < ε j) (lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun j => P.smoothQ (roundedAbs4 F (ε j)) (ambientSupport T.val)) atTop
      (𝓝 (P.absMoment F T)) := by
  let μ := actualMixedArea4 P.first P.second T.val
  letI := (actualMixedArea4_represents P.first P.second T.val).1
  simp_rw [P.smooth_test_pair]
  exact (roundedAbs4_test_limit hf μ he lim).div_const 4

/-- The limiting argument uses Schwarz only for the indicated regularizations. -/
theorem absolute_moment_from_rounded (P : SmoothPair4) {F : Point 4 → ℝ} (hf : SphereC2 F)
    (T U : C2Body4) (k : ℝ) (hk : 0 ≤ k)
    (schwarz : ∀ ε : ℝ, 0 < ε →
      let L := roundedAbs4 F ε
      (P.smoothQ L (ambientSupport U.val))^2 ≤
      (2*(P.smoothQ L (ambientSupport T.val))^2 /
        (P.smoothQ (ambientSupport T.val) (ambientSupport T.val))-P.smoothQ L L)*k) :
    (P.absMoment F U)^2 ≤
      (2*(P.absMoment F T)^2 /
        (P.smoothQ (ambientSupport T.val) (ambientSupport T.val))-P.smoothQ F F)*k := by
  let ε := fun j : ℕ => (1:ℝ)/((j:ℝ)+1)
  have pos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have t := P.rounded_pair_limit hf T pos lim
  have u := P.rounded_pair_limit hf U pos lim
  apply le_of_tendsto_of_tendsto' (u.pow 2)
    (((((tendsto_const_nhds (x := (2:ℝ))).mul (t.pow 2)).div_const _).sub_const _).mul_const _)
  intro j
  exact (schwarz (ε j) (pos j)).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (P.rounded_abs_energy hf (pos j)) _) hk)

/-- Positive one-homogeneity for an ambient representative of a spherical test. -/
def homogeneousTest (F : Point 4 → ℝ) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ x, F (r • x) = r * F x

theorem rounded_homogeneous {F : Point 4 → ℝ} (h : homogeneousTest F) (ε : ℝ) :
    homogeneousTest (roundedAbs4 F ε) := by
  intro r hr x
  change Real.sqrt (F (r • x)*F (r • x)+ε^2*(ambientSupport (euclideanBall 4) (r • x)*
    ambientSupport (euclideanBall 4) (r • x))) = r*Real.sqrt (F x*F x+ε^2*(
    ambientSupport (euclideanBall 4) x*ambientSupport (euclideanBall 4) x))
  rw [h _ hr, support_positive_homogeneous _ _ hr]
  simp only [smul_eq_mul]
  rw [show r*F x*(r*F x)+ε^2*(r*ambientSupport (euclideanBall 4) x*
      (r*ambientSupport (euclideanBall 4) x)) =
    r^2*(F x*F x+ε^2*(ambientSupport (euclideanBall 4) x*
      ambientSupport (euclideanBall 4) x)) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]

/-- Geometric version of (E1). Smoothness and positive one-homogeneity are
both required on the tests for the mixed-volume Schwarz inequality. -/
theorem absolute_moment_from_homogeneous (P : SmoothPair4) {F : Point 4 → ℝ}
    (hf : SphereC2 F) (hom : homogeneousTest F) (T U : C2Body4) (k : ℝ) (hk : 0 ≤ k)
    (schwarz : ∀ L : Point 4 → ℝ, SphereC2 L → homogeneousTest L →
      (P.smoothQ L U.h)^2 ≤ (2*(P.smoothQ L T.h)^2/P.smoothQ T.h T.h-P.smoothQ L L)*k) :
    (P.absMoment F U)^2 ≤ (2*(P.absMoment F T)^2/P.smoothQ T.h T.h-P.smoothQ F F)*k :=
  P.absolute_moment_from_rounded hf T U k hk (fun ε he =>
    schwarz _ (roundedAbs4_smooth hf he) (rounded_homogeneous hom ε))

/-- Compatibility with the older, stronger premise on all ambient smooth tests.
For the sphere application use absolute_moment_from_homogeneous. -/
theorem absolute_moment_from_smooth (P : SmoothPair4) {F : Point 4 → ℝ} (hf : SphereC2 F)
    (T U : C2Body4) (k : ℝ) (hk : 0 ≤ k)
    (schwarz : ∀ L : Point 4 → ℝ, SphereC2 L →
      (P.smoothQ L (ambientSupport U.val))^2 ≤
      (2*(P.smoothQ L (ambientSupport T.val))^2 /
        (P.smoothQ (ambientSupport T.val) (ambientSupport T.val))-P.smoothQ L L)*k) :
    (P.absMoment F U)^2 ≤
      (2*(P.absMoment F T)^2 /
        (P.smoothQ (ambientSupport T.val) (ambientSupport T.val))-P.smoothQ F F)*k := by
  exact P.absolute_moment_from_rounded hf T U k hk (fun ε he =>
    schwarz _ (roundedAbs4_smooth hf he))

end AFEquality.SmoothPair4
