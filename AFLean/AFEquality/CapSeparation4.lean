import AFEquality.CapTests4

open Set MeasureTheory Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

private abbrev B := standardBall4.val

/-- Every strict lower bound on the best residual persists under arbitrary
Hausdorff approximation of a tuple with full-dimensional references. -/
theorem fitError_floor4 {C D K L : Body 4} {Cj Dj Kj Lj : ℕ → Body 4}
    (hc : (interior (C : Set (Point 4))).Nonempty)
    (hd : (interior (D : Set (Point 4))).Nonempty)
    (c : Tendsto Cj atTop (𝓝 C)) (d : Tendsto Dj atTop (𝓝 D))
    (x : Tendsto Kj atTop (𝓝 K)) (y : Tendsto Lj atTop (𝓝 L)) (a η : ℝ)
    (floor : ∀ w, η < fitError4 C D K L a w) :
    ∀ᶠ j in atTop, ∀ w, η ≤ fitError4 (Cj j) (Dj j) (Kj j) (Lj j) a w := by
  by_contra h
  have frequent : ∃ᶠ j in atTop, ∃ w, fitError4 (Cj j) (Dj j) (Kj j) (Lj j) a w < η := by
    simpa only [Filter.Frequently,not_exists,not_lt] using h
  obtain ⟨σ,hσ,bad⟩ := extraction_of_frequently_atTop frequent
  choose v small using bad
  have t := hσ.tendsto_atTop
  obtain ⟨k,hk,near⟩ := nearby_translation_bound4 C D hc hd
  have eb := ((c.comp t).prodMk_nhds (d.comp t)).eventually near
  have l0 := fitError4_tendsto (c.comp t) (d.comp t) (x.comp t) (y.comp t) a
    (tendsto_const_nhds (x := (0:Point 4)))
  obtain ⟨M,hm⟩ := (Metric.isBounded_range_of_tendsto _ l0).bddAbove
  have bdd : ∀ᶠ j in atTop, v j ∈ closedBall 0 ((η+M)/k) := by
    filter_upwards [eb] with j bj
    have g := (bj (v j-0)).trans (fitError4_gap (Cj (σ j)) (Dj (σ j)) (Kj (σ j))
      (Lj (σ j)) a (v j) 0)
    rw [mem_closedBall,dist_zero_right,le_div_iff₀ hk,mul_comm]
    rw [sub_zero] at g
    exact g.trans (add_le_add (small j).le (hm ⟨j,rfl⟩))
  obtain ⟨w,_,τ,hτ,tw⟩ := (isCompact_closedBall (0:Point 4) _).isSeqCompact.subseq_of_frequently_in bdd.frequently
  have t' := t.comp hτ.tendsto_atTop
  have limit := fitError4_tendsto (c.comp t') (d.comp t') (x.comp t') (y.comp t') a tw
  exact (not_le_of_gt (floor w)) (le_of_tendsto' limit (fun j => (small (τ j)).le))

/-- A normalized relation on cap averages supplies an explicit lower bound
on the integrated discrepancy for every translation. No interior assumption. -/
theorem five_caps_error_bound4 (C D K L : Body 4) (a ρ : ℝ)
    {k : ℕ} (t : Fin k → CapIndex4 (actualMixedArea4 C D B) ρ) (c : Fin k → ℝ)
    (balance : (∑ i, c i • capNormal4 (t i))=0)
    (gap : (∑ i, c i*capValue4 (fun u => supportFn K u-a*supportFn L u) (t i))=1)
    (v : Point 4) :
    1 ≤ (∑ i, |c i| *(t i).2.val)*fitError4 C D K L a v := by
  let μ := actualMixedArea4 C D B
  letI := (actualMixedArea4_represents C D B).1
  let f := fun u => supportFn K u-a*supportFn L u
  have hf : Continuous f := (supportFn_continuous K).sub (continuous_const.mul (supportFn_continuous L))
  have hv : Continuous (fun u : Dir 4 => dot v u.val) := (dot_continuous v).comp continuous_subtype_val
  let e := residual K L a v
  have ce := residual_continuous K L a v
  have iden (i : Fin k) : capValue4 e (t i)=capValue4 f (t i)-dot v (capNormal4 (t i)) := by
    rw [←capValue4_linear]
    let w := capWeight4 (t i).1.val (t i).2.val
    change (∫ u, w u*(f u-dot v u.val) ∂μ)=(∫ u, w u*f u ∂μ)-(∫ u, w u*dot v u.val ∂μ)
    simp_rw [mul_sub]
    exact integral_sub (sphere_integrable μ ((capWeight4_continuous ..).mul hf))
      (sphere_integrable μ ((capWeight4_continuous ..).mul hv))
  have zero : (∑ i, c i*dot v (capNormal4 (t i)))=0 := by
    have idot : dot v (∑ i, c i • capNormal4 (t i))=∑ i, c i*dot v (capNormal4 (t i)) := by
      simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [←idot,balance]
    simp [dot]
  have obs : (∑ i, c i*capValue4 e (t i))=1 := by
    simp_rw [iden,mul_sub]
    rw [Finset.sum_sub_distrib,zero,sub_zero]
    exact gap
  have bound (i : Fin k) : |capValue4 e (t i)| ≤ (t i).2.val*fitError4 C D K L a v := by
    let w := capWeight4 (t i).1.val (t i).2.val
    have cw : Continuous w := capWeight4_continuous ..
    change |∫ u, w u*e u ∂μ| ≤ (t i).2.val*∫ u, |e u| ∂μ
    rw [←integral_const_mul]
    apply (abs_integral_le_integral_abs).trans
    apply integral_mono (sphere_integrable μ (cw.mul ce).abs)
      (sphere_integrable μ (continuous_const.mul ce.abs))
    intro u
    change |w u*e u| ≤ (t i).2.val* |e u|
    rw [abs_mul,abs_of_nonneg (show 0 ≤ w u from le_max_left ..)]
    exact mul_le_mul_of_nonneg_right (max_le (t i).2.property.1.le (sub_le_self _ dist_nonneg)) (abs_nonneg _)
  calc
    1 = |∑ i, c i*capValue4 e (t i)| := by rw [obs,abs_one]
    _ ≤ ∑ i, |c i*capValue4 e (t i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (|c i| *(t i).2.val)*fitError4 C D K L a v := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

end AFEquality
