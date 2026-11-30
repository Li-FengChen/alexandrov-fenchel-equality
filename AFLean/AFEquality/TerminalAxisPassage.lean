import AFEquality.FacetAbsoluteMoment
import AFEquality.BodyApproximation
import AFEquality.SegmentBound

open Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace AFEquality
open supportDifferences

/-- Zero signed diagonal and zero absolute moment at one positive test axis
propagate to every test body at the limit, for the very same translation. -/
theorem areaFamily.zero_at_all_axes {m : ℕ} (C : Fin m → Body (m+2)) (rep : areaFamily C)
    (af : ∀ X Y, mixedQ C X X*mixedQ C Y Y ≤ (mixedQ C X Y)^2)
    (T : Body (m+2)) (pos : 0 < mixedQ C T T) (f : supportDifferences (m+2))
    (diag : areaFamily.form C rep f f = 0) (v : Point (m+2))
    (zero : areaFamily.moment C rep T (absVal (f-ofBody (pointBody v))) = 0)
    (Z : Body (m+2)) : areaFamily.moment C rep Z (absVal (f-ofBody (pointBody v))) = 0 := by
  have h := areaFamily.absolute_moment_of_AF C rep af T Z pos (f-ofBody (pointBody v))
  rw [zero,areaFamily.diagonal_sub_point,diag] at h
  apply (sq_nonpos_iff _).mp
  simpa using h

/-- All-dimensional alternative to changing the axis along the approximating
sequence. Compactness is needed only on the fixed T-test; the ball test (and
every other test) is recovered after taking a single subsequence. -/
theorem fixed_terminal_all_supports {m : ℕ} (C : Fin m → Body (m+2)) (rep : areaFamily C)
    (B T K L : Body (m+2)) (ball : isUnitBall B)
    (af : ∀ X Y, mixedQ C X X*mixedQ C Y Y ≤ (mixedQ C X Y)^2)
    (pos : 0 < mixedQ C T T) (a : ℝ)
    (diag : areaFamily.form C rep (ofBody K-a • ofBody L) (ofBody K-a • ofBody L) = 0)
    (Cj : ℕ → Fin m → Body (m+2)) (Kj Lj : ℕ → Body (m+2))
    (rj : ∀ j, areaFamily (Cj j))
    (refs : ∀ i, Tendsto (fun j => Cj j i) atTop (𝓝 (C i)))
    (hk : Tendsto Kj atTop (𝓝 K)) (hl : Tendsto Lj atTop (𝓝 L))
    (k : ℝ) (pk : 0 < k)
    (seg : ∀ j w, k*‖w‖ ≤ ((m+2:ℕ):ℝ)*mixedQ (Cj j) (symmetricSegment w) T)
    (v : ℕ → Point (m+2))
    (small : Tendsto (fun j => areaFamily.moment (Cj j) (rj j) T
      (absVal ((ofBody (Kj j)-a • ofBody (Lj j))-ofBody (pointBody (v j))))) atTop (𝓝 0)) :
    ∃ w : Point (m+2), ∀ Z : Body (m+2), fits K L (rep Z).choose a w := by
  let f := ofBody K-a • ofBody L
  let d : ℝ := ((m+2:ℕ):ℝ)
  have pd : 0 < d := by dsimp [d]; positivity
  let W := WeakData.of_hausdorff_bodies ball (rep T).choose_spec Cj (fun _ => T) Kj Lj
    (fun j => (rj j T).choose) (fun j => (rj j T).choose_spec) refs tendsto_const_nhds hk hl a
  have con : Continuous (fun u => supportFn K u-a*supportFn L u) :=
    (supportFn_continuous K).sub (continuous_const.mul (supportFn_continuous L))
  let error := fun j => ∫ u, |W.g j u - dot (v j) u.val| ∂W.ν j
  have integralSmall : Tendsto error atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x := d)).mul small using 1
    · ext j
      change (∫ u, |supportFn (Kj j) u-a*supportFn (Lj j) u-dot (v j) u.val| ∂(rj j T).choose) =
        d*((∫ u, |supportFn (Kj j) u-a*supportFn (Lj j) u-supportFn (pointBody (v j)) u|
          ∂(rj j T).choose)/d)
      simp only [point_support]; field_simp
    · simp
  obtain ⟨b,bound⟩ := W.coercive_of_segment_lower con Cj T (fun j => (rj j T).choose_spec) k seg
  obtain ⟨M,hM⟩ := (Metric.isBounded_range_of_tendsto _ integralSmall).bddAbove
  have mem (j) : v j ∈ closedBall (0 : Point (m+2)) ((M+b)/k) := by
    rw [mem_closedBall,dist_zero_right,le_div_iff₀ pk,mul_comm]
    exact (bound j (v j)).trans (add_le_add_right (hM (mem_range_self j)) _)
  obtain ⟨w,_,σ,mono,lim⟩ := (isCompact_closedBall (0 : Point (m+2)) _).tendsto_subseq mem
  have zero := tendsto_nhds_unique (W.translatedLimit con v σ w mono lim)
    (integralSmall.comp mono.tendsto_atTop)
  have reprInt (Z : Body (m+2)) : areaFamily.moment C rep Z (absVal (f-ofBody (pointBody w))) =
      (∫ u, |residual K L a w u| ∂(rep Z).choose)/d := by
    change (∫ u, |supportFn K u-a*supportFn L u-supportFn (pointBody w) u| ∂(rep Z).choose)/d = _
    simp only [point_support]; rfl
  have first : areaFamily.moment C rep T (absVal (f-ofBody (pointBody w))) = 0 := by
    rw [reprInt,show (∫ u, |residual K L a w u| ∂(rep T).choose) = 0 from zero,zero_div]
  refine ⟨w,fun Z => ?_⟩
  letI := (rep Z).choose_spec.1
  have all' := areaFamily.zero_at_all_axes C rep af T pos f diag w first Z
  rw [reprInt,div_eq_zero_iff] at all'
  exact fit_of_zero_integral K L _ a w (sphere_integrable _ (residual_continuous K L a w).abs)
    (all'.resolve_right pd.ne')

end AFEquality
