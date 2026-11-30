import AFEquality.SupportDensity
import AFEquality.VolumeContinuity
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace AFEquality

private theorem integral_distance {n : ℕ} (μ : Measure (Dir n)) [IsFiniteMeasure μ]
    (f g : C(Dir n,ℝ)) :
    dist (∫ u, f u ∂μ) (∫ u, g u ∂μ) ≤ dist f g * μ.real univ := by
  rw [dist_eq_norm, ← integral_sub (sphere_integrable μ f.continuous)
    (sphere_integrable μ g.continuous)]
  apply norm_integral_le_of_norm_le_const
  exact Eventually.of_forall fun u => by
    simpa only [← dist_eq_norm] using (ContinuousMap.dist_apply_le_dist (f := f) (g := g) u)

theorem continuous_sphere_integral {n : ℕ} (μ : Measure (Dir n)) [IsFiniteMeasure μ] :
    Continuous (fun f : C(Dir n,ℝ) => ∫ u, f u ∂μ) := by
  let k : NNReal := ⟨μ.real univ,measureReal_nonneg⟩
  apply LipschitzWith.continuous (K := k)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  exact (integral_distance μ f g).trans_eq (mul_comm _ _)

/-- Convergence on support functions alone implies weak convergence on the
sphere. Testing the ball first bounds the masses, and uniform density then
allows every fixed continuous function. -/
theorem weak_of_support_integrals {n : ℕ} {B : Body n} (hB : isUnitBall B)
    (μj : ℕ → Measure (Dir n)) (μ : Measure (Dir n)) [IsFiniteMeasure μ]
    (fin : ∀ j, IsFiniteMeasure (μj j))
    (hm : ∀ X : Body n, Tendsto (fun j => ∫ u, supportFn X u ∂μj j) atTop
      (𝓝 (∫ u, supportFn X u ∂μ))) (φ : Dir n → ℝ) (hc : Continuous φ) :
    Tendsto (fun j => ∫ u, φ u ∂μj j) atTop (𝓝 (∫ u, φ u ∂μ)) := by
  letI (j : ℕ) : IsFiniteMeasure (μj j) := fin j
  have masses : Tendsto (fun j => (μj j).real univ) atTop (𝓝 (μ.real univ)) := by
    simpa [unitBall_support hB, integral_const, Measure.real] using hm B
  obtain ⟨b,hb⟩ := (Metric.isBounded_range_of_tendsto _ masses).bddAbove
  let M := max b (μ.real univ) + 1
  have hμ : μ.real univ ≤ M := by dsimp [M]; linarith [le_max_right b (μ.real univ)]
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right b (μ.real univ),measureReal_nonneg (μ := μ) (s := univ)]
  let f : C(Dir n,ℝ) := ⟨φ,hc⟩
  have hcl : f ∈ closure (virtualSupports n) := by rw [virtualSupports_dense hB]; trivial
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,⟨K,L,hg⟩,hfg⟩ := Metric.mem_closure_iff.mp hcl (ε/(4*M)) (by positivity)
  have small : dist f g * M < ε/4 := by
    have := (lt_div_iff₀ (by positivity : 0 < 4*M)).mp hfg
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<4)).2
    convert this using 1
    ring
  have intg (ν : Measure (Dir n)) [IsFiniteMeasure ν] :
      (∫ u, g u ∂ν) = (∫ u, supportFn K u ∂ν) - ∫ u, supportFn L u ∂ν := by
    simp_rw [hg]
    exact integral_sub (sphere_integrable ν (supportFn_continuous K))
      (sphere_integrable ν (supportFn_continuous L))
  have gl : Tendsto (fun j => ∫ u, g u ∂μj j) atTop (𝓝 (∫ u, g u ∂μ)) := by
    simpa only [intg] using (hm K).sub (hm L)
  filter_upwards [Metric.tendsto_nhds.mp gl (ε/2) (half_pos hε)] with j hj
  have h1 := (integral_distance (μj j) f g).trans (mul_le_mul_of_nonneg_left
    (show (μj j).real univ ≤ M by
      dsimp [M]; linarith [hb (mem_range_self j), le_max_left b (μ.real univ)]) dist_nonneg)
  have h2 := (integral_distance μ f g).trans (mul_le_mul_of_nonneg_left hμ dist_nonneg)
  change dist (∫ u, f u ∂μj j) (∫ u, f u ∂μ) < ε
  calc
    _ ≤ dist (∫ u, f u ∂μj j) (∫ u, g u ∂μj j) +
        (dist (∫ u, g u ∂μj j) (∫ u, g u ∂μ) + dist (∫ u, g u ∂μ) (∫ u, f u ∂μ)) :=
      (dist_triangle _ (∫ u, g u ∂μj j) _).trans (add_le_add_left (dist_triangle _ (∫ u, g u ∂μ) _) _)
    _ < _ := by rw [dist_comm (∫ u, g u ∂μ) (∫ u, f u ∂μ)]
                exact (add_lt_add (h1.trans_lt small) (add_lt_add hj (h2.trans_lt small))).trans_eq (by ring)

/-- Every representing mixed area measure is unique. -/
theorem representsArea_unique {m : ℕ} {B Z : Body (m+2)} (hB : isUnitBall B)
    {C : Fin m → Body (m+2)} {μ ν : Measure (Dir (m+2))}
    (hμ : representsArea C Z μ) (hν : representsArea C Z ν) : μ = ν := by
  letI := hμ.1
  letI := hν.1
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  apply tendsto_nhds_unique (tendsto_const_nhds (f := atTop (α := ℕ)))
  apply weak_of_support_integrals hB (fun _ => μ) ν (fun _ => hμ.1) _ φ φ.continuous
  intro X
  rw [hν.2 X]
  simpa only [hμ.2 X] using (tendsto_const_nhds (f := atTop (α := ℕ))
    (x := ((m+2 : ℕ) : ℝ)*mixedQ C X Z))

/-- Hausdorff convergence in all body slots implies ordinary weak convergence
of their representing measures. No smoothness or interior assumption. -/
theorem mixedArea_weak_of_hausdorff {m : ℕ} {B Z : Body (m+2)} (hB : isUnitBall B)
    {C : Fin m → Body (m+2)} {μ : Measure (Dir (m+2))} (hμ : representsArea C Z μ)
    (Cj : ℕ → Fin m → Body (m+2)) (Zj : ℕ → Body (m+2)) (μj : ℕ → Measure (Dir (m+2)))
    (rep : ∀ j, representsArea (Cj j) (Zj j) (μj j))
    (hC : ∀ i, Tendsto (fun j => Cj j i) atTop (𝓝 (C i)))
    (hZ : Tendsto Zj atTop (𝓝 Z)) (φ : Dir (m+2) → ℝ) (hc : Continuous φ) :
    Tendsto (fun j => ∫ u, φ u ∂μj j) atTop (𝓝 (∫ u, φ u ∂μ)) := by
  letI := hμ.1
  apply weak_of_support_integrals hB μj μ (fun j => (rep j).1) _ φ hc
  intro X
  simp_rw [(rep _).2 X,hμ.2 X]
  exact tendsto_const_nhds.mul (mixedQ_tendsto_tuple X Cj Zj hC hZ)

/-- Construct the support-concentrated test measure from Hausdorff approximation
and positive summand balances, with both convergence obligations discharged. -/
def TestMeasure.from_represented_summands {m : ℕ} {B Z : Body (m+2)} (hB : isUnitBall B)
    {C : Fin m → Body (m+2)} {μ ν : Measure (Dir (m+2))} (hν : representsArea C Z ν)
    (Zj : ℕ → Body (m+2)) (νj τj : ℕ → Measure (Dir (m+2))) (b : ℕ → ℝ≥0∞)
    (rep : ∀ j, representsArea C (Zj j) (νj j)) (balance : ∀ j, νj j + τj j = b j • μ)
    (lim : Tendsto Zj atTop (𝓝 Z)) : TestMeasure C μ Z := by
  letI := hν.1
  exact TestMeasure.of_hausdorff_summands Zj νj τj b rep balance
    (mixedArea_weak_of_hausdorff hB hν (fun _ => C) Zj νj rep (fun _ => tendsto_const_nhds) lim) lim

end AFEquality
