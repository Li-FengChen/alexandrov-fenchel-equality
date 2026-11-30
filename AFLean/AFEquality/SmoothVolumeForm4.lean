import AFEquality.BallOperator4
import AFEquality.BodyApproximation

open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace AFEquality.SmoothPair4

/-- The order is fixed here for the concrete four-dimensional mixedQ. -/
def references (P : SmoothPair4) : Fin 2 → Body 4 := ![P.first,P.second]

/-- Candidate for S_{Z,R,H} given by the smooth curvature density on the
canonical sphere. The next equivalence isolates the volume identity needed
to identify this measure with the Lebesgue-volume polarization. -/
def curvatureMeasure (P : SmoothPair4) (Z : Body 4) : Measure (Dir 4) :=
  (sphereArea 4).withDensity (fun u => ENNReal.ofReal (P.density (ambientSupport Z) P.ref u))

private theorem candidate_nonneg (P : SmoothPair4) (Z : Body 4)
    (hz : ∀ u, (tangentHessian (ambientSupport Z) u).PosSemidef) (u : Dir 4) :
    0 ≤ P.density (ambientSupport Z) P.ref u :=
  disc3_nonneg_of_semidefinite _ _ _ (hz u) (P.firstCurvature u) (P.secondCurvature u)

theorem curvatureMeasure_represents_iff (P : SmoothPair4) (Z : Body 4)
    (hz : SphereC2 (ambientSupport Z)) (hpos : ∀ u, (tangentHessian (ambientSupport Z) u).PosSemidef) :
    representsArea P.references Z (P.curvatureMeasure Z) ↔
      ∀ X : Body 4, (∫ u, supportFn X u * P.density (ambientSupport Z) P.ref u ∂sphereArea 4) =
        4*mixedQ P.references X Z := by
  let d := P.density (ambientSupport Z) P.ref
  have hc : Continuous d := P.density_continuous hz P.firstC2
  have hn (u : Dir 4) : 0 ≤ d u := P.candidate_nonneg Z hpos u
  have hi : IsFiniteMeasure (P.curvatureMeasure Z) :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable
      (Eventually.of_forall hn)).2 (sphere_integrable (sphereArea 4) hc))
  have rule (X : Body 4) : (∫ u, supportFn X u ∂P.curvatureMeasure Z) =
      ∫ u, supportFn X u * d u ∂sphereArea 4 := by
    change (∫ u, supportFn X u ∂(sphereArea 4).withDensity (fun u => ENNReal.ofReal (d u))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, mul_comm]
  constructor
  · intro h X
    change (∫ u, supportFn X u*d u ∂sphereArea 4) = _
    rw [← rule]
    simpa using h.2 X
  · intro h
    refine ⟨hi,fun X => ?_⟩
    rw [rule]
    simpa only [Nat.cast_ofNat,d] using h X

/-- Once the geometric mixed-volume density formula holds for Z, the weighted
operator pairs with every actual test support function to give mixedQ. -/
theorem pairing_eq_mixedQ (P : SmoothPair4) (Z : Body 4)
    (volumeIdentity : ∀ X : Body 4,
      (∫ u, supportFn X u * P.density (ambientSupport Z) P.ref u ∂sphereArea 4) =
        4*mixedQ P.references X Z) (X : Body 4) :
    (∫ u, supportFn X u*P.operator (ambientSupport Z) u ∂P.weightedMeasure (sphereArea 4)) =
      mixedQ P.references X Z := by
  rw [P.weighted_pairing]
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const,volumeIdentity X]
  ring

end AFEquality.SmoothPair4
