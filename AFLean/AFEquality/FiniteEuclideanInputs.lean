import AFEquality.PlanarLifting

open MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

/-- Classical polytope face identity with finite hulls also in the test slot. -/
def FinitePolytopeFaceSum (m : ℕ) : Prop :=
  ∀ (H : Fin m → Body (m+3)) (X Y Z : Body (m+3)),
    (∀ j, FiniteHull (H j)) → FiniteHull X → FiniteHull Y → FiniteHull Z →
    ∀ (d : ℕ) (u : Fin d → Dir (m+3)), Function.Injective u →
    (∀ w, (interior (chartBody (euclideanFacetFrame w).projection
      (exposedFaceBody w ((∑ j,H j)+(Y+Z))) : Set (Point (m+2)))).Nonempty → w ∈ range u) →
    mixedQ (Fin.cons Z H) X Y = ∑ i, supportFn X (u i) *
      (mixedQ (fun j => chartBody (euclideanFacetFrame (u i)).projection (exposedFaceBody (u i) (H j)))
        (chartBody (euclideanFacetFrame (u i)).projection (exposedFaceBody (u i) Y))
        (chartBody (euclideanFacetFrame (u i)).projection (exposedFaceBody (u i) Z))/(m+3:ℝ))

theorem faces_extend_test {m : ℕ} (faces : FinitePolytopeFaceSum m) : PolytopeFaceSum m := by
  intro H X Y Z fh fy fz d u inj covers
  obtain ⟨Xj,finite,lim⟩ := finiteHull_sequence X
  have sc (i) : Tendsto (fun j => supportFn (Xj j) (u i)) atTop (𝓝 (supportFn X (u i))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have close : Tendsto (fun j => ((m+3:ℕ):ℝ)*dist (Xj j) X) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ((m+3:ℕ):ℝ))).mul (tendsto_iff_dist_tendsto_zero.mp lim)
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => by
      rw [Real.dist_eq]; exact support_dist_bound _ _ _) close
  let G : Fin (m+1) → Body (m+3) := Fin.cons Z H
  have left : Tendsto (fun j => mixedQ G (Xj j) Y) atTop (𝓝 (mixedQ G X Y)) := by
    simp only [mixedQ_comm G _ Y]
    exact mixedQ_tendsto_tuple Y (fun _ => G) Xj (fun _ => tendsto_const_nhds) lim
  apply tendsto_nhds_unique left
  apply Tendsto.congr' (Eventually.of_forall (fun j => (faces H (Xj j) Y Z fh (finite j) fy fz d u inj covers).symm))
  exact tendsto_finset_sum _ (fun i _ => (sc i).mul tendsto_const_nhds)

/-- Positive finite representing measures in every dimension follow from
the polytope face formula beginning in dimension three. -/
theorem all_area_of_polytope_faces (faces : ∀ m, PolytopeFaceSum m) :
    ∀ m (C : Fin m → Body (m+2)), areaFamily C := by
  intro m
  cases m with
  | zero => exact planar_area_of_spatial (higher_area_of_facets faces 0 _)
  | succ k => exact higher_area_of_facets faces k

/-- Ordinary AF in dimension three implies ordinary planar AF by testing on
flat bodies and the perpendicular unit segment. -/
theorem planar_AF_of_spatial (spatial : OrdinaryAF (m := 1) (fun _ => planarCylinder 1 0))
    (C : Fin 0 → Body 2) : OrdinaryAF C := by
  intro X Y
  rw [←vertical_segment_mixed C X X,←vertical_segment_mixed C Y Y,←vertical_segment_mixed C X Y]
  nlinarith only [spatial (planarCylinder 0 X) (planarCylinder 0 Y)]

/-- Only two classical statements on finite polytopes in ambient dimensions
at least three remain. Both use the original polarization of Lebesgue volume. -/
theorem paper_of_finite_AF_and_faces
    (faces : ∀ m, FinitePolytopeFaceSum m)
    (polytopeAF : ∀ m (C : Fin (m+1) → Body (m+3)) (X Y : Body (m+3)),
      (∀ i, FiniteHull (C i)) → FiniteHull X → FiniteHull Y →
      mixedQ C X X*mixedQ C Y Y ≤ (mixedQ C X Y)^2) : PaperTheorem := by
  let face := fun m => faces_extend_test (faces m)
  let area := all_area_of_polytope_faces face
  have af (m : ℕ) (C : Fin m → Body (m+2)) : OrdinaryAF C := by
    cases m with
    | zero => exact planar_AF_of_spatial (ordinaryAF_of_finite_hulls (polytopeAF 0) _) C
    | succ k => exact ordinaryAF_of_finite_hulls (polytopeAF k) C
  exact paper_of_AF_and_area_formulas area af face (polygonNormals_of_area (area 0))
    (fun m C B h Z => area_support_subset_ball C (area m C) (af m C) B h Z)

end AFEquality
