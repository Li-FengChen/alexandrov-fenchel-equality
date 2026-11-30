import AFEquality.StableReference4
import AFEquality.BodyApproximation

open MeasureTheory Set Filter Metric
open scoped Topology
noncomputable section
namespace AFEquality

private abbrev B := standardBall4.val

/-- Integrated residual for the actual four-dimensional mixed area. -/
def fitError4 (C D K L : Body 4) (a : ℝ) (v : Point 4) : ℝ :=
  ∫ u : Dir 4, |residual K L a v u| ∂actualMixedArea4 C D B

theorem fitError4_nonneg (C D K L : Body 4) (a : ℝ) (v : Point 4) :
    0 ≤ fitError4 C D K L a v := integral_nonneg (fun _ => abs_nonneg _)

theorem fitError4_eq_zero_iff (C D K L : Body 4) (a : ℝ) (v : Point 4) :
    fitError4 C D K L a v = 0 ↔ fits K L (actualMixedArea4 C D B) a v := by
  let μ := actualMixedArea4 C D B
  letI := (actualMixedArea4_represents C D B).1
  refine ⟨fit_of_zero_integral K L μ a v (sphere_integrable μ (residual_continuous K L a v).abs),?_⟩
  intro h
  exact integral_eq_zero_of_ae ((ae_on_support μ).mono fun u hu => by simp [h u hu])

theorem fitError4_tendsto {C D K L : Body 4} {Cj Dj Kj Lj : ℕ → Body 4}
    (c : Tendsto Cj atTop (𝓝 C)) (d : Tendsto Dj atTop (𝓝 D))
    (x : Tendsto Kj atTop (𝓝 K)) (y : Tendsto Lj atTop (𝓝 L))
    (a : ℝ) {v : ℕ → Point 4} {w : Point 4} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun j => fitError4 (Cj j) (Dj j) (Kj j) (Lj j) a (v j))
      atTop (𝓝 (fitError4 C D K L a w)) := by
  let R := fun j => ![Cj j,Dj j]
  have lim (i : Fin 2) : Tendsto (fun j => R j i) atTop (𝓝 (![C,D] i)) := by
    fin_cases i <;> first | exact c | exact d
  let W := WeakData.of_hausdorff_bodies (euclideanBall_isUnit 4)
    (actualMixedArea4_represents C D B) R (fun _ => B) Kj Lj
    (fun j => actualMixedArea4 (Cj j) (Dj j) B)
    (fun j => actualMixedArea4_represents (Cj j) (Dj j) B) lim tendsto_const_nhds x y a
  exact W.translatedLimit ((supportFn_continuous K).sub (continuous_const.mul (supportFn_continuous L)))
    v id w strictMono_id hv

/-- The linear moment of the relative translation is controlled by the
two residuals, with no regularity or equality assumption. -/
theorem fitError4_gap (C D K L : Body 4) (a : ℝ) (v w : Point 4) :
    (∫ u : Dir 4, |dot (v-w) u.val| ∂actualMixedArea4 C D B) ≤
      fitError4 C D K L a v + fitError4 C D K L a w := by
  let μ := actualMixedArea4 C D B
  letI := (actualMixedArea4_represents C D B).1
  unfold fitError4
  rw [←integral_add (sphere_integrable μ (residual_continuous K L a v).abs)
    (sphere_integrable μ (residual_continuous K L a w).abs)]
  apply integral_mono (sphere_integrable μ ((dot_continuous (v-w)).comp continuous_subtype_val).abs)
    (sphere_integrable μ ((residual_continuous K L a v).abs.add (residual_continuous K L a w).abs))
  intro u
  have e : dot (v-w) u.val = residual K L a w u-residual K L a v u := by
    simp only [residual,dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    ring
  change |dot (v-w) u.val| ≤ |residual K L a v u|+|residual K L a w u|
  rw [e,add_comm]
  exact abs_sub _ _

/-- Under arbitrary Hausdorff approximation, vanishing residuals give one
translation on the limiting support, and the entire translation sequence
converges to it. Neither outerness nor smoothness is required. -/
theorem common_fit_limit4 {C D K L : Body 4} {Cj Dj Kj Lj : ℕ → Body 4}
    (hc : (interior (C : Set (Point 4))).Nonempty)
    (hd : (interior (D : Set (Point 4))).Nonempty)
    (c : Tendsto Cj atTop (𝓝 C)) (d : Tendsto Dj atTop (𝓝 D))
    (x : Tendsto Kj atTop (𝓝 K)) (y : Tendsto Lj atTop (𝓝 L))
    (a : ℝ) (v : ℕ → Point 4)
    (small : Tendsto (fun j => fitError4 (Cj j) (Dj j) (Kj j) (Lj j) a (v j)) atTop (𝓝 0)) :
    ∃ w, fits K L (actualMixedArea4 C D B) a w ∧ Tendsto v atTop (𝓝 w) := by
  obtain ⟨k,hk,bound⟩ := nearby_translation_bound4 C D hc hd
  have eb := (c.prodMk_nhds d).eventually bound
  let e := fun j => fitError4 (Cj j) (Dj j) (Kj j) (Lj j) a
  have coerc (w : Point 4) : ∀ᶠ j in atTop, k*‖v j-w‖ ≤ e j (v j)+e j w :=
    eb.mono fun j h => (h (v j-w)).trans (fitError4_gap ..)
  have lim0 := fitError4_tendsto c d x y a (tendsto_const_nhds (x := (0 : Point 4)))
  obtain ⟨M,bM⟩ := (Metric.isBounded_range_of_tendsto _ (small.add lim0)).bddAbove
  have bounded : ∀ᶠ j in atTop, v j ∈ closedBall 0 (M/k) := by
    filter_upwards [coerc 0] with j hj
    rw [mem_closedBall,dist_zero_right,le_div_iff₀ hk,mul_comm]
    exact (by simpa using hj : k*‖v j‖ ≤ e j (v j)+e j 0).trans (bM ⟨j,rfl⟩)
  obtain ⟨w,_,σ,hσ,hw⟩ := (isCompact_closedBall (0 : Point 4) _).isSeqCompact.subseq_of_frequently_in bounded.frequently
  have hs := hσ.tendsto_atTop
  have e0 : fitError4 C D K L a w = 0 := tendsto_nhds_unique
    (fitError4_tendsto (c.comp hs) (d.comp hs) (x.comp hs) (y.comp hs) a hw) (small.comp hs)
  refine ⟨w,(fitError4_eq_zero_iff ..).mp e0,?_⟩
  have fixed := fitError4_tendsto c d x y a (tendsto_const_nhds (x := w))
  rw [e0] at fixed
  have total : Tendsto (fun j => (e j (v j)+e j w)/k) atTop (𝓝 0) := by
    simpa using (small.add fixed).div_const k
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ total
  filter_upwards [coerc w] with j hj
  rwa [dist_eq_norm,le_div_iff₀ hk,mul_comm]

theorem common_fit_iff_approx4 {C D K L : Body 4} {Cj Dj Kj Lj : ℕ → Body 4}
    (hc : (interior (C : Set (Point 4))).Nonempty)
    (hd : (interior (D : Set (Point 4))).Nonempty)
    (c : Tendsto Cj atTop (𝓝 C)) (d : Tendsto Dj atTop (𝓝 D))
    (x : Tendsto Kj atTop (𝓝 K)) (y : Tendsto Lj atTop (𝓝 L)) (a : ℝ) :
    (∃ w, fits K L (actualMixedArea4 C D B) a w) ↔ ∃ v : ℕ → Point 4,
      Tendsto (fun j => fitError4 (Cj j) (Dj j) (Kj j) (Lj j) a (v j)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨fun _ => w,?_⟩
    simpa only [(fitError4_eq_zero_iff ..).mpr hw] using
      fitError4_tendsto c d x y a (tendsto_const_nhds (x := w))
  · rintro ⟨v,small⟩
    obtain ⟨w,fit,_⟩ := common_fit_limit4 hc hd c d x y a v small
    exact ⟨w,fit⟩

end AFEquality
