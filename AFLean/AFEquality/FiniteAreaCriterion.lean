import AFEquality.PlanarSlices

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AFEquality

/-- Every body in this input, including the test body, is a finite hull. -/
def FiniteAreaRepresentation (m : ℕ) : Prop :=
  ∀ (C : Fin m → Body (m+2)) (Z : Body (m+2)), (∀ i, FiniteHull (C i)) → FiniteHull Z →
    ∃ μ : Measure (Dir (m+2)), IsFiniteMeasure μ ∧ ∀ X : Body (m+2), FiniteHull X →
      (∫ u, supportFn X u ∂μ)=((m+2 : ℕ):ℝ)*mixedQ C X Z

theorem area_of_finite_area {m : ℕ} (finite : FiniteAreaRepresentation m)
    (C : Fin m → Body (m+2)) : areaFamily C := by
  have extend (G : Fin m → Body (m+2)) (Z : Body (m+2)) (fg : ∀ i, FiniteHull (G i)) (fz : FiniteHull Z) :
      ∃ μ, representsArea G Z μ := by
    obtain ⟨μ,fin,rep⟩ := finite G Z fg fz
    letI := fin
    refine ⟨μ,fin,fun X => ?_⟩
    obtain ⟨Xj,fx,lim⟩ := finiteHull_sequence X
    let sf (K : Body (m+2)) : C(Dir (m+2),ℝ) := ⟨supportFn K,supportFn_continuous K⟩
    have uniform : Tendsto (fun j => sf (Xj j)) atTop (𝓝 (sf X)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε he
      have bound : Tendsto (fun j => ((m+2:ℕ):ℝ)*dist (Xj j) X) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := ((m+2:ℕ):ℝ))).mul (tendsto_iff_dist_tendsto_zero.mp lim)
      filter_upwards [bound.eventually_lt_const he] with j hj
      rw [ContinuousMap.dist_lt_iff he]
      exact fun u => (support_dist_bound (Xj j) X u).trans_lt hj
    have integ := ((continuous_sphere_integral μ).tendsto (sf X)).comp uniform
    have mix : Continuous (fun T => mixedQ G T Z) :=
      mixedQ_continuous (fun _ => continuous_const) continuous_id continuous_const
    apply tendsto_nhds_unique _ ((tendsto_const_nhds (x := ((m+2:ℕ):ℝ))).mul ((mix.tendsto X).comp lim))
    exact integ.congr' (Eventually.of_forall (fun j => rep (Xj j) (fx j)))
  intro Z
  choose Gj fG limG using fun i => finiteHull_sequence (C i)
  obtain ⟨Zj,fZ,limZ⟩ := finiteHull_sequence Z
  choose μ rep using fun j => extend (fun i => Gj i j) (Zj j) (fun i => fG i j) (fZ j)
  exact (existsUnique_area_of_hausdorff (euclideanBall_isUnit _) (fun j i => Gj i j) Zj μ rep limG limZ).exists

/-- In ambient dimension three, the remaining classical input is numerical
AF on finite hulls in dimension three alone. -/
theorem loritz_three_of_finite_AF
    (polyAF : ∀ (G : Fin 1 → Body 3) (X Y : Body 3),
      (∀ i, FiniteHull (G i)) → FiniteHull X → FiniteHull Y →
      mixedQ G X X*mixedQ G Y Y ≤ (mixedQ G X Y)^2)
    (C : Fin 1 → Body 3) (B K L : Body 3) (μ : Measure (Dir 3))
    (full : ∀ i, (interior (C i : Set (Point 3))).Nonempty)
    (ball : isUnitBall B) (rep : representsArea C B μ) (pos : 0 < mixedQ C K L) :
    (mixedQ C K L)^2=mixedQ C K K*mixedQ C L L ↔
    ∃ (a : ℝ) (v : Point 3), 0 < a ∧ fits K L μ a v := by
  let af := ordinaryAF_of_finite_hulls polyAF
  have high := positive_diagonal_of_mixed spatial_area_unconditional C K L pos
  have low := positive_diagonal_of_upper_facet planar_area_unconditional
    (fan_face_sum_of_polytopes polytopeFaceSum_three_unconditional) high
  exact loritz_of_classical_formulas C K L B μ ball rep full spatial_area_unconditional af planar_area_unconditional
    PlanarSlices.ordinary_planar_AF polytopeFaceSum_three_unconditional high low
    (area_support_subset_ball C (spatial_area_unconditional C) (af C) B ball) pos

/-- No face formula is supplied. Area representation is needed only for finite
hulls in dimensions at least five. Numerical AF is needed only on finite
hulls in dimensions at least three. -/
theorem paper_of_finite_AF_and_high_area
    (highArea : ∀ m, FiniteAreaRepresentation (m+3))
    (polyAF : ∀ m (G : Fin (m+1) → Body (m+3)) (X Y : Body (m+3)),
      (∀ i, FiniteHull (G i)) → FiniteHull X → FiniteHull Y →
      mixedQ G X X*mixedQ G Y Y ≤ (mixedQ G X Y)^2) : PaperTheorem := by
  have area (m) : ∀ G : Fin m → Body (m+2), areaFamily G := by
    rcases m with _|(_|(_|m))
    · exact planar_area_unconditional
    · exact spatial_area_unconditional
    · intro G
      have rows : G=![G 0,G 1] := by funext i; fin_cases i <;> rfl
      rw [rows]
      exact fun Z => ⟨_,actualMixedArea4_represents _ _ Z⟩
    · exact area_of_finite_area (highArea m)
  have af (m) : ∀ G : Fin m → Body (m+2), OrdinaryAF G := by
    cases m with
    | zero => exact PlanarSlices.ordinary_planar_AF
    | succ k => exact ordinaryAF_of_finite_hulls (polyAF k)
  exact paper_of_AF_and_area_formulas area af (fun m => polytopeFaceSum_of_ambient_area (area (m+1)))
    (polygonNormals_of_area (area 0)) (fun m G B b => area_support_subset_ball G (area m G) (af m G) B b)

end AFEquality
