import AFEquality.MeasureGeometry
import AFEquality.WeakLimit

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AFEquality

/-- Minimal integral data for the easy implication. The equality conclusion
is not among the data. A witness ν is the mixed area measure S_{Z,C}. -/
structure TestMeasure {m : ℕ} (C : Fin m → Body (m+2)) (μ : Measure (Dir (m+2)))
    (Z : Body (m+2)) where
  ν : Measure (Dir (m+2))
  onSupport : ∀ᵐ u ∂ν, u ∈ measureSupport μ
  represents : representsArea C Z ν

namespace TestMeasure

variable {m : ℕ} {C : Fin m → Body (m+2)} {μ : Measure (Dir (m+2))} {Z : Body (m+2)}

theorem integrableSupport (T : TestMeasure C μ Z) (X : Body (m+2)) :
    Integrable (supportFn X) T.ν := by
  letI := T.represents.1
  exact sphere_integrable _ (supportFn_continuous X)

theorem integrableLinear (T : TestMeasure C μ Z) (v : Point (m+2)) :
    Integrable (fun u => dot v u.val) T.ν := by
  letI := T.represents.1
  exact sphere_integrable _ ((dot_continuous v).comp continuous_subtype_val)

theorem centroid (T : TestMeasure C μ Z) (v : Point (m+2)) :
    (∫ u, dot v u.val ∂T.ν) = 0 := centroid_of_representation T.represents v

end TestMeasure

theorem pairFromFit {m : ℕ} {C : Fin m → Body (m+2)} {K L Z : Body (m+2)}
    {μ : Measure (Dir (m+2))} {a : ℝ} {v : Point (m+2)}
    (h : fits K L μ a v) (T : TestMeasure C μ Z) :
    mixedQ C K Z = a*mixedQ C L Z := by
  have he : supportFn K =ᵐ[T.ν] fun u => a*supportFn L u + dot v u.val := by
    filter_upwards [T.onSupport] with u hu
    have hh := h u hu
    dsimp [residual] at hh
    linarith
  have hint := integral_congr_ae he
  rw [integral_add ((T.integrableSupport L).const_mul a) (T.integrableLinear v),
    integral_const_mul, T.centroid, add_zero,T.represents.2,T.represents.2] at hint
  have dimpos : (0 : ℝ) < ((m+2 : ℕ) : ℝ) := by positivity
  apply (mul_right_inj' (ne_of_gt dimpos)).mp
  calc
    _ = a*(((m+2 : ℕ) : ℝ)*mixedQ C L Z) := hint
    _ = _ := by ring

theorem diagonalNonneg {m : ℕ} {C : Fin m → Body (m+2)} {μ : Measure (Dir (m+2))}
    {L : Body (m+2)} (T : TestMeasure C μ L) : 0 ≤ mixedQ C L L := by
  obtain ⟨x,hx⟩ := L.nonempty
  have h := integral_mono (T.integrableLinear x) (T.integrableSupport L) (point_le_support L x hx)
  rw [T.centroid,T.represents.2] at h
  exact nonneg_of_mul_nonneg_right h (by positivity : (0 : ℝ) < ((m+2 : ℕ) : ℝ))

/-- One row of analytic input for the smooth replacement chain. These are
the scalar identities/inequalities *before* the forward and reverse estimates.
All reals in the row must be supplied from the same smooth forms in an
end-to-end application. -/
structure StepData (C d newN mass nextMass : ℝ) where
  oldQ : ℝ
  newQ : ℝ
  ag : ℝ
  mix : ℝ
  pNorm : ℝ
  pR : ℝ
  oldBound : -d^2 ≤ oldQ
  spectral : ag ≤ d^2
  bochner : oldQ-newQ ≤ ag
  pairing : |mix| ≤ C*d
  changeAxis : newN ≤ C*Real.sqrt (2*mix^2-newQ)
  nextNonneg : 0 ≤ nextMass
  absIdentityBound : pNorm ≤ Real.sqrt (2*nextMass^2-newQ)
  testBound : pR ≤ C*pNorm
  triangle : mass ≤ C*d+pR

/-- Data for a normalized nonsmooth tuple. An instantiation must construct
the approximants, the smooth operators, the spectral projectors and (16).
Nothing in this project postulates a witness of this structure. -/
structure Approximation {n : ℕ} (K L : Body n) (μ : Measure (Dir n)) (a : ℝ) (m : ℕ) where
  C : ℝ
  A : ℝ
  k : ℝ
  b : ℝ
  large : 1 ≤ C
  terminalConstant : 0 ≤ A
  coerciveConstant : 0 < k
  energy : ℕ → ℕ → ℝ
  mass : ℕ → ℕ → Point n → ℝ
  nonneg : ∀ j i, 0 ≤ energy j i
  steps : ∀ j i, i < m → ∀ v, StepData C (energy j i) (energy j (i+1)) (mass j i v) (mass j (i+1) v)
  terminal : ∀ j, ∃ v, mass j m v ≤ A*energy j m
  coercive : ∀ j v, k*‖v‖ ≤ mass j 0 v+b
  measures : WeakData μ (fun u => supportFn K u - a*supportFn L u)
  initialMass : ∀ j v, mass j 0 v =
    ∫ u, |measures.g j u - dot v u.val| ∂measures.ν j

/-- The norm in StepData may be any uniformly equivalent normalization of
the primitive norm. Constants used by all rows are made explicit. -/
theorem estimateFromApproximation {n m : ℕ} {K L : Body n} {μ : Measure (Dir n)} {a : ℝ}
    (S : Approximation K L μ a m) (E : ℝ) (initial : Tendsto (fun j => S.energy j 0) atTop (𝓝 E)) :
    let D := 2*S.C*(S.C+1)+3*S.C
    ∃ v, (∫ u, |residual K L a v u| ∂μ) ≤ ((fun x : ℝ => D*(1+x*D))^[m] S.A)*E := by
  let D := 2*S.C*(S.C+1)+3*S.C
  have hC : 0 ≤ S.C := by linarith [S.large]
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have bounds (j i : ℕ) (hi : i < m) (v : Point n) := by
    let r := S.steps j i hi v
    exact replacementEstimates S.C (S.energy j i) r.oldQ r.newQ r.ag r.mix (S.energy j (i+1))
      (S.mass j i v) (S.mass j (i+1) v) r.pNorm r.pR S.large (S.nonneg j i)
      r.oldBound r.spectral r.bochner r.pairing r.changeAxis r.nextNonneg r.absIdentityBound
      r.testBound r.triangle
  have hf j i (hi : i < m) : S.energy j (i+1) ≤ D*S.energy j i := by
    apply (bounds j i hi 0).2.1.trans
    apply mul_le_mul_of_nonneg_right _ (S.nonneg j i)
    dsimp [D]; linarith
  have hr j i (hi : i < m) v : S.mass j i v ≤ D*(S.energy j i+S.mass j (i+1) v) := by
    have h := (bounds j i hi v).2.2
    rw [add_comm (S.mass j (i+1) v) (S.energy j i)] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (add_nonneg (S.nonneg j i) (S.steps j i hi v).nextNonneg)
    dsimp [D]; nlinarith [sq_nonneg S.C]
  apply liftSmoothChain m S.energy S.mass
    (fun v => ∫ u, |residual K L a v u| ∂μ) D S.A S.k S.b hd S.terminalConstant
    S.coerciveConstant hf hr S.terminal S.coercive _ E initial
  intro v σ w hσ hv
  simpa only [S.initialMass, residual] using S.measures.translatedLimit
    ((supportFn_continuous K).sub (continuous_const.mul (supportFn_continuous L))) v σ w hσ hv

theorem fitFromApproximation {n m : ℕ} {K L : Body n} {μ : Measure (Dir n)} {a : ℝ}
    [IsFiniteMeasure μ] (S : Approximation K L μ a m) (initial : Tendsto (fun j => S.energy j 0) atTop (𝓝 0)) :
    ∃ v, fits K L μ a v := by
  obtain ⟨v,hv⟩ := estimateFromApproximation S 0 initial
  rw [mul_zero] at hv
  exact ⟨v, fit_of_zero_integral K L μ a v (sphere_integrable μ (residual_continuous K L a v).abs)
    (le_antisymm hv (integral_nonneg (fun u => abs_nonneg _)))⟩

/-- Concrete conditional equality criterion. The geometric instances on the right
of the manuscript (existence of S and the test measures) remain to be supplied.
The initial energy tends to 0 precisely in the normalized radical case used here. -/
theorem conditionalEquality {m : ℕ} (C : Fin m → Body (m+2)) (K L : Body (m+2))
    (μ : Measure (Dir (m+2))) [IsFiniteMeasure μ] (pos : 0 < mixedQ C K L)
    (TK : TestMeasure C μ K) (TL : TestMeasure C μ L)
    (smooth : ∀ a : ℝ, 0 < a → mixedQ C K L-a*mixedQ C L L=0 →
      mixedQ C K K-2*a*mixedQ C K L+a^2*mixedQ C L L=0 →
      ∃ S : Approximation K L μ a m, Tendsto (fun j => S.energy j 0) atTop (𝓝 0)) :
    (mixedQ C K L^2 = mixedQ C K K*mixedQ C L L ↔
      ∃ (a : ℝ) (v : Point (m+2)), 0 < a ∧ fits K L μ a v) := by
  constructor
  · intro e
    have hll : 0 < mixedQ C L L := by
      rcases eq_or_lt_of_le (diagonalNonneg TL) with h | h
      · rw [← h, mul_zero] at e
        nlinarith [sq_pos_of_pos pos]
      · exact h
    obtain ⟨ha,h1,h2⟩ := normalizeEquality _ _ _ pos hll e
    obtain ⟨S,hS⟩ := smooth _ ha h1 h2
    obtain ⟨v,hv⟩ := fitFromApproximation S hS
    exact ⟨_,v,ha,hv⟩
  · rintro ⟨a,v,_,hv⟩
    have h1 := pairFromFit hv TK
    have h2 := pairFromFit hv TL
    rw [mixedQ_comm C L K] at h1
    rw [h1]
    calc
      _ = mixedQ C K L*(a*mixedQ C L L) := by rw [← h2]; ring
      _ = _ := by ring


/-- Precisely the geometric construction still required for a universal result.
This is a type of data, and no inhabitant is declared. -/
structure GeometricInputs {m : ℕ} (C : Fin m → Body (m+2)) (K L : Body (m+2))
    (μ : Measure (Dir (m+2))) where
  testK : TestMeasure C μ K
  testL : TestMeasure C μ L
  realize : ∀ a : ℝ, 0 < a → mixedQ C K L-a*mixedQ C L L=0 →
    mixedQ C K K-2*a*mixedQ C K L+a^2*mixedQ C L L=0 →
    ∃ S : Approximation K L μ a m, Tendsto (fun j => S.energy j 0) atTop (𝓝 0)

theorem paper_of_realization
    (realize : ∀ (m : ℕ) (C : Fin m → Body (m+2)) (B K L : Body (m+2))
      (μ : Measure (Dir (m+2))),
      (∀ i, (interior (C i : Set (Point (m+2)))).Nonempty) →
      isUnitBall B → representsArea C B μ → 0 < mixedQ C K L →
      Nonempty (GeometricInputs C K L μ)) : PaperTheorem := by
  intro m C B K L μ hfull hB hμ hpos
  obtain ⟨G⟩ := realize m C B K L μ hfull hB hμ hpos
  letI := hμ.1
  exact conditionalEquality C K L μ hpos G.testK G.testL G.realize

end AFEquality
