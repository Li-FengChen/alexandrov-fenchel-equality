import AFEquality.WeakLimit

open MeasureTheory Filter Set
open scoped BigOperators Topology
noncomputable section

namespace AFEquality

def symmetricSegment {n : ℕ} (v : Point n) : Body n := by
  refine ⟨segment ℝ (-v) v, convex_segment _ _, ?_, ⟨v, right_mem_segment ℝ _ _⟩⟩
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

private theorem dot_swap {n : ℕ} (v w : Point n) : dot v w = dot w v :=
  Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem segment_support {n : ℕ} (v : Point n) (u : Dir n) :
    supportFn (symmetricSegment v) u = |dot v u.val| := by
  apply le_antisymm
  · apply csSup_le ((symmetricSegment v).nonempty.image _)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    change dot u.val (a • -v+b • v) ≤ |dot v u.val|
    rw [dot_swap u.val]
    have calcDot : dot (a • -v + b • v) u.val = (b-a)*dot v u.val := by
      unfold dot
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    rw [calcDot]
    calc
      _ ≤ |(b-a)*dot v u.val| := le_abs_self _
      _ = |b-a| * |dot v u.val| := abs_mul _ _
      _ ≤ 1 * |dot v u.val| := mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
      _ = _ := one_mul _
  · have hi := point_le_support (symmetricSegment v) v (right_mem_segment ℝ (-v) v) u
    have lo := point_le_support (symmetricSegment v) (-v) (left_mem_segment ℝ (-v) v) u
    have hneg : dot (-v) u.val = -dot v u.val := by
      simp [dot, Finset.sum_neg_distrib]
    rw [hneg] at lo
    exact abs_le.mpr ⟨by linarith, hi⟩

theorem integral_abs_dot {m : ℕ} {C : Fin m → Body (m+2)} {B : Body (m+2)}
    {μ : Measure (Dir (m+2))} (hμ : representsArea C B μ) (v : Point (m+2)) :
    (∫ u, |dot v u.val| ∂μ) = ((m+2 : ℕ) : ℝ)*mixedQ C (symmetricSegment v) B := by
  simpa only [segment_support] using hμ.2 (symmetricSegment v)

/-- Only the segment mixed-volume lower bound is needed from convex geometry
for the coercivity step. The uniform additive constant is obtained by weak convergence. -/
theorem WeakData.coercive_of_segment_lower {m : ℕ} {μ : Measure (Dir (m+2))}
    {f : Dir (m+2) → ℝ} (W : WeakData μ f) (hf : Continuous f)
    (Cj : ℕ → Fin m → Body (m+2)) (B : Body (m+2))
    (rep : ∀ j, representsArea (Cj j) B (W.ν j)) (k : ℝ)
    (lower : ∀ j (v : Point (m+2)), k*‖v‖ ≤
      ((m+2 : ℕ) : ℝ)*mixedQ (Cj j) (symmetricSegment v) B) :
    ∃ b : ℝ, ∀ j (v : Point (m+2)),
      k*‖v‖ ≤ (∫ u, |W.g j u-dot v u.val| ∂W.ν j) + b := by
  have lim := W.translatedLimit hf (fun _ => 0) id 0 strictMono_id tendsto_const_nhds
  simp only [id_eq, dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at lim
  obtain ⟨b, hb⟩ := (Metric.isBounded_range_of_tendsto _ lim).bddAbove
  refine ⟨b, ?_⟩
  intro j v
  letI := W.finite j
  have hdot : Continuous (fun u : Dir (m+2) => dot v u.val) := (dot_continuous v).comp (continuous_subtype_val (p := fun x => dot x x = 1))
  have hres := ((W.continuous_g j).sub hdot).abs
  calc
    k*‖v‖ ≤ _ := lower j v
    _ = (∫ u, |dot v u.val| ∂W.ν j) := (integral_abs_dot (rep j) v).symm
    _ ≤ ∫ u, |W.g j u-dot v u.val| + |W.g j u| ∂W.ν j := by
      apply integral_mono (sphere_integrable _ hdot.abs)
        (sphere_integrable _ (hres.add (W.continuous_g j).abs))
      intro u
      calc
        |dot v u.val| = |(dot v u.val-W.g j u) + W.g j u| := by rw [sub_add_cancel]
        _ ≤ _ := (abs_add_le _ _).trans_eq (by rw [abs_sub_comm (dot v u.val) (W.g j u)])
    _ ≤ _ := by
      rw [integral_add (sphere_integrable _ hres) (sphere_integrable _ (W.continuous_g j).abs)]
      exact add_le_add_left (hb (mem_range_self j)) _

end AFEquality
