import AFEquality.ProportionalAreas

open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace AFEquality.Manuscript

private theorem ordinary (m : ℕ) : ∀ C : Fin m → Body (m+2), OrdinaryAF C := by
  match m with
  | 0 => exact PlanarSlices.ordinary_planar_AF
  | 1 => exact SpatialCubic.spatial_ordinary_AF
  | k+2 =>
    induction k with
    | zero => exact FanBochnerFour.four_ordinary_AF
    | succ k ih =>
      exact InductiveAF.ordinary_next (m := k+1)
        ⟨all_euclidean_area_families _,all_euclidean_area_families _,ih⟩
        (all_euclidean_area_families _)

private theorem inclusion {m : ℕ} (C : Fin m → Body (m+2)) (Z : Body (m+2)) :
    measureSupport (euclideanMixedArea C Z) ⊆
      measureSupport (euclideanMixedArea C (euclideanBall (m+2))) :=
  area_support_subset_ball C (all_euclidean_area_families m C) (ordinary m C)
    (euclideanBall _) (euclideanBall_isUnit _) Z

/-- (1) iff (2) of Theorem 1.1. The existential quantifiers precede every test body. -/
theorem equality_iff_all_tests {m : ℕ} (C : Fin m → Body (m+2)) (K L : Body (m+2))
    (full : ∀ i,(interior (C i : Set (Point (m+2)))).Nonempty) (pos : 0<mixedQ C K L) :
    (mixedQ C K L)^2=mixedQ C K K*mixedQ C L L ↔
      ∃ (a : ℝ) (v : Point (m+2)),0<a ∧ ∀ Z : Body (m+2),
        ∀ u ∈ measureSupport (euclideanMixedArea C Z),
          supportFn K u=a*supportFn L u+dot v u.val := by
  rw [loritz_positive_actual C K L full pos]
  constructor
  · rintro ⟨a,v,ha,h⟩
    exact ⟨a,v,ha,fun Z u hu => h u (inclusion C Z hu)⟩
  · rintro ⟨a,v,ha,h⟩
    exact ⟨a,v,ha,h (euclideanBall _)⟩

/-- The last assertion of Theorem 1.1, for each admissible ball-test fit. -/
theorem scale_unique {m : ℕ} (C : Fin m → Body (m+2)) (K L : Body (m+2))
    {a : ℝ} {v : Point (m+2)} (ha : 0<a) (pos : 0<mixedQ C K L)
    (h : ∀ u ∈ measureSupport (euclideanMixedArea C (euclideanBall (m+2))),
      supportFn K u=a*supportFn L u+dot v u.val) :
    0<mixedQ C L L ∧ a=mixedQ C K L / mixedQ C L L := by
  have fit : fits K L (euclideanMixedArea C (euclideanBall (m+2))) a v := by
    intro u hu
    unfold residual
    linarith only [h u hu]
  have test : TestMeasure C (euclideanMixedArea C (euclideanBall (m+2))) L :=
    ⟨euclideanMixedArea C L, (ae_on_support _).mono (fun _ hu => inclusion C L hu),
      euclideanMixedArea_spec C L⟩
  have pairing := pairFromFit fit test
  have positive : 0<mixedQ C L L := pos_of_mul_pos_right (pairing ▸ pos) ha.le
  exact ⟨positive,(eq_div_iff positive.ne').mpr pairing.symm⟩

/-- The prescribed nonnegative scale in the corollary, simultaneously for all tests. -/
theorem proportional_all_tests {m : ℕ} (C : Fin m → Body (m+2)) (K L : Body (m+2))
    (full : ∀ i,(interior (C i : Set (Point (m+2)))).Nonempty)
    (a : ℝ≥0) (equal : euclideanMixedArea C K=a • euclideanMixedArea C L) :
    ∃ v : Point (m+2),∀ Z : Body (m+2),∀ u ∈ measureSupport (euclideanMixedArea C Z),
      supportFn K u=(a:ℝ)*supportFn L u+dot v u.val := by
  obtain ⟨v,h⟩ := proportional_areas_common_translation C K L full a equal
  exact ⟨v,fun Z u hu => h u (inclusion C Z hu)⟩

#print axioms equality_iff_all_tests
#print axioms scale_unique
#print axioms proportional_all_tests
end AFEquality.Manuscript
