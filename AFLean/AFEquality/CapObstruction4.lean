import AFEquality.CapSeparation4
import AFEquality.SmoothCriterion4

open Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

/-- A putative counterexample gives a finite quantitative obstruction on
every scale. Its lower bound survives every Hausdorff approximation,
although the mixed-volume defect tends to zero. -/
theorem proportional_obstruction4 (C D K L : Body 4)
    (hc : (interior (C : Set (Point 4))).Nonempty)
    (hd : (interior (D : Set (Point 4))).Nonempty) (a : ℝ) (ha : 0 ≤ a)
    (prop : actualMixedArea4 C D K = ENNReal.ofReal a • actualMixedArea4 C D L)
    (noFit : ¬ ∃ w, fits K L (actualMixedArea4 C D standardBall4.val) a w)
    (ρ : ℝ) (hρ : 0 < ρ) :
    let μ := actualMixedArea4 C D standardBall4.val
    let f := fun u => supportFn K u-a*supportFn L u
    ∃ (k : ℕ) (_ : k ≤ 5) (t : Fin k → CapIndex4 μ ρ) (b : Fin k → ℝ),
      (∑ i, b i • capNormal4 (t i))=0 ∧ (∑ i, b i*capValue4 f (t i))=1 ∧
      ∀ T : ℕ → BodyTuple4, Tendsto T atTop (𝓝 (C,D,K,L)) →
        Tendsto (fun j => radicalDefect4 a (T j)) atTop (𝓝 0) ∧
        ∀ᶠ j in atTop, ∀ v, (2*(∑ i, |b i| * (t i).2.val))⁻¹ ≤
          fitError4 (T j).1 (T j).2.1 (T j).2.2.1 (T j).2.2.2 a v := by
  obtain ⟨k,size,t,b,bal,gap⟩ := (no_fit_iff_five_caps4 C D K L a ρ hρ).mp noFit
  refine ⟨k,size,t,b,bal,gap,?_⟩
  intro T lim
  have z := radicalDefect4_eq_zero C D K L a (radical_of_proportional_measures4 C D K L a ha prop)
  refine ⟨by simpa only [←z] using ((radicalDefect4_continuous a).tendsto _).comp lim,?_⟩
  let H := ∑ i, |b i| * (t i).2.val
  have cert (v : Point 4) : 1 ≤ H*fitError4 C D K L a v := five_caps_error_bound4 C D K L a ρ t b bal gap v
  have hp : 0 < H := by
    by_contra! nonpos
    linarith only [cert 0,mul_nonpos_of_nonpos_of_nonneg nonpos (fitError4_nonneg C D K L a 0)]
  apply fitError_floor4 hc hd lim.fst_nhds lim.snd_nhds.fst_nhds lim.snd_nhds.snd_nhds.fst_nhds lim.snd_nhds.snd_nhds.snd_nhds a
  intro v
  have hz : 0 < 2*H := by positivity
  change (2*H)⁻¹ < fitError4 C D K L a v
  rw [inv_lt_iff_one_lt_mul₀ hz]
  linarith only [cert v]

/-- For fixed scale factor the fitted translation is unique. -/
theorem fit_unique4 {C D K L : Body 4} {a : ℝ} {v w : Point 4}
    (hc : (interior (C : Set (Point 4))).Nonempty)
    (hd : (interior (D : Set (Point 4))).Nonempty)
    (hv : fits K L (actualMixedArea4 C D standardBall4.val) a v)
    (hw : fits K L (actualMixedArea4 C D standardBall4.val) a w) : v=w := by
  obtain ⟨k,hk,bd⟩ := uniform_reference_translations4 C D hc hd
  have eq := (bd C D Subset.rfl Subset.rfl (v-w)).trans (fitError4_gap C D K L a v w)
  rw [(fitError4_eq_zero_iff ..).mpr hv,(fitError4_eq_zero_iff ..).mpr hw,add_zero] at eq
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right eq hk))

end AFEquality
