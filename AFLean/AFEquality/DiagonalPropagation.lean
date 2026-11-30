import AFEquality.ClassicalReduction

open Set Filter
open scoped Topology BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

/-- A nonzero mixed volume in dimension d forces strict self-volume of
every full body. No volume polynomial or diagonal formula is an input. -/
theorem positive_diagonal_of_mixed {m : ℕ}
    (area : ∀ G : Fin m → Body (m+2), areaFamily G)
    (C : Fin m → Body (m+2)) (X Y : Body (m+2)) (seed : 0 < mixedQ C X Y) : PositiveDiagonal m := by
  classical
  intro T full
  have axis (G : Fin m → Body (m+2)) (U W : Body (m+2)) (pos : 0 < mixedQ G U W) : 0 < mixedQ G T T := by
    rcases (areaFamily.nonneg_body G (area G) T T).eq_or_lt with z | p
    · have bad := areaFamily.zero_of_full_axis G (area G) T full z.symm (ofBody U) (ofBody W)
      rw [areaFamily.form_body_body] at bad
      exact (pos.ne' bad).elim
    · exact p
  let H (s : Finset (Fin m)) (i : Fin m) := if i ∈ s then T else C i
  have go (s : Finset (Fin m)) : 0 < mixedQ (H s) T T := by
    induction s using Finset.induction_on with
    | empty => simpa [H] using axis C X Y seed
    | @insert i s hi ih =>
      have upd : H (insert i s)=Function.update (H s) i T := by
        funext j
        by_cases e : j=i
        · subst j; rw [Function.update_self]; simp [H]
        · simp [Function.update_of_ne e,H,e]
      apply axis _ (H s i) T
      rw [upd,←mixedQ_swap_slot]
      exact ih
  simpa [H] using go Finset.univ

/-- A single upper-dimensional positive mixed volume and the polytope face
formula give a lower-dimensional positive mixed volume on some simplex
facet, hence strict positivity for EVERY full body in that dimension. -/
theorem positive_diagonal_of_upper_facet {m : ℕ}
    (areaL : ∀ G : Fin m → Body (m+2), areaFamily G)
    (face : FanFaceSum m) (upper : PositiveDiagonal (m+1)) : PositiveDiagonal m := by
  classical
  let u := simplexDirections (m+2)
  obtain ⟨k,V,orig,_,_⟩ := coordinate_simplex_in (n := m+2) (U := univ) univ_mem
  let T := fanVertexHull V.vertex
  have ok : bodyOnFan u V.vertex k T := ⟨V.vertex,k,rfl,V.feasible,fun _ _ h => h⟩
  let A i := chartBody (euclideanFacetFrame (u i)).projection (exposedFaceBody (u i) T)
  have rows : Fin.cons (α := fun _ : Fin (m+1) => Body (m+3)) T (fun _ => T)=fun _ => T :=
    funext (Fin.cases rfl (fun _ => rfl))
  have ft := face u k V (fun _ => T) (fun _ => ok) T T T ok ok
  rw [rows] at ft
  have somePos : ∃ i, 0 < mixedQ (m := m) (fun _ => A i) (A i) (A i) := by
    by_contra! no
    have allZero (i) : mixedQ (m := m) (fun _ => A i) (A i) (A i)=0 :=
      (no i).antisymm (areaFamily.nonneg_body _ (areaL _) _ _)
    have z : mixedQ (m := m+1) (fun _ => T) T T=0 := by
      rw [ft]
      apply Finset.sum_eq_zero
      intro i _
      change _*(mixedQ (m := m) (fun _ => A i) (A i) (A i)/_)=0
      rw [allZero,zero_div,mul_zero]
    exact (upper T ⟨0,orig⟩).ne' z
  obtain ⟨i,pos⟩ := somePos
  exact positive_diagonal_of_mixed areaL _ (A i) (A i) pos

/-- Positive equality forces one translation on every test support for any
full-dimensional reference tuple in n≥3. The only external statements are
ordinary AF and area representation in the adjacent dimensions and the
standard n-dimensional face formula on polytopes. -/
theorem loritz_necessity_of_AF_area_facets {m : ℕ} (C : Fin (m+1) → Body (m+3)) (K L : Body (m+3))
    (full : ∀ i, (interior (C i : Set (Point (m+3)))).Nonempty)
    (area : ∀ G : Fin (m+1) → Body (m+3), areaFamily G) (af : ∀ G : Fin (m+1) → Body (m+3), OrdinaryAF G)
    (areaL : ∀ G : Fin m → Body (m+2), areaFamily G) (afL : ∀ G : Fin m → Body (m+2), OrdinaryAF G)
    (facet : PolytopeFaceSum m) (pos : 0 < mixedQ C K L)
    (eq : mixedQ C K L^2=mixedQ C K K*mixedQ C L L) :
    ∃ (a : ℝ) (v : Point (m+3)), 0 < a ∧ ∀ Z, fits K L (area C Z).choose a v := by
  have face : FanFaceSum m := fan_face_sum_of_polytopes facet
  have upper := positive_diagonal_of_mixed area C K L pos
  have lower := positive_diagonal_of_upper_facet areaL face upper
  exact (loritz_all_test_supports C K L (euclideanBall _) (euclideanBall_isUnit _) full area af areaL afL
    face upper lower pos).mp eq

/-- Only the usual area representation, ordinary AF, and classical facts
about area-measure supports and polytope facets are externally supplied.
Positivity of the self-mixed volumes is derived at the input tuple. -/
theorem paper_of_AF_and_area_formulas
    (area : ∀ m (C : Fin m → Body (m+2)), areaFamily C)
    (af : ∀ m (C : Fin m → Body (m+2)), OrdinaryAF C)
    (facet : ∀ m, PolytopeFaceSum m) (polygon : PolygonNormals (area 0))
    (dom : ∀ m (C : Fin m → Body (m+2)) (B : Body (m+2)), isUnitBall B →
      ∀ Z, measureSupport (area m C Z).choose ⊆ measureSupport (area m C B).choose) : PaperTheorem := by
  intro m
  cases m with
  | zero =>
    intro C B K L μ _ ball rep pos
    exact planar_loritz_of_polygon_normals C K L B μ ball rep (area 0) (af 0 C)
      (positive_diagonal_of_mixed (area 0) C K L pos) polygon (dom 0 C B ball) pos
  | succ k =>
    intro C B K L μ full ball rep pos
    have upper := positive_diagonal_of_mixed (area _) C K L pos
    have lower := positive_diagonal_of_upper_facet (area k) (fan_face_sum_of_polytopes (facet k)) upper
    exact loritz_of_classical_formulas C K L B μ ball rep full (area _) (af _) (area _) (af _)
      (facet k) upper lower (dom _ C B ball) pos

end AFEquality
