import AFEquality.CoordinateSimplex

open MeasureTheory Set Filter
open scoped Topology BigOperators NNReal ENNReal
noncomputable section
namespace AFEquality

/-- Positivity of the self-mixed volume of a body with an interior point.
Its usual proof is the diagonal volume identity. -/
def PositiveDiagonal (m : ℕ) : Prop :=
  ∀ T : Body (m+2), (interior (T : Set (Point (m+2)))).Nonempty →
    0 < mixedQ (m := m) (fun _ => T) T T

theorem support_of_finite_face_formula {m : ℕ} {ι : Type*} [Fintype ι] (C : Fin m → Body (m+2))
    (Z : Body (m+2)) (rep : areaFamily C) (u : ι → Dir (m+2)) (w : ι → ℝ≥0)
    (face : ∀ X, ((m+2:ℕ):ℝ)*mixedQ C X Z=∑ i,(w i:ℝ)*supportFn X (u i)) :
    measureSupport (rep Z).choose ⊆ range u := by
  classical
  let ν := fun i => (w i) • Measure.dirac (u i)
  have hr : representsArea C Z (∑ i,ν i) := by
    refine ⟨inferInstance,fun X => ?_⟩
    have int (i : ι) : Integrable (supportFn X) (ν i) := sphere_integrable _ (supportFn_continuous X)
    rw [integral_finset_sum_measure (fun i _ => int i),face]
    apply Finset.sum_congr rfl
    intro i _
    change (∫ x, supportFn X x ∂((w i : ℝ≥0∞) • Measure.dirac (u i))) = _
    rw [integral_smul_measure,integral_dirac]
    rfl
  rw [representsArea_unique (euclideanBall_isUnit _) (rep Z).choose_spec hr]
  intro x hx
  by_contra hn
  apply hx (range u)ᶜ (finite_range u).isClosed.isOpen_compl hn
  rw [Measure.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have out : u i ∉ (range u)ᶜ := fun h => h (mem_range_self i)
  simp [ν,Measure.smul_apply,Measure.dirac_apply' _ (finite_range u).isClosed.isOpen_compl.measurableSet,
    Set.indicator_of_not_mem out]

theorem simplex_axis_in_every_neighborhood {m : ℕ}
    (area : ∀ G : Fin (m+1) → Body (m+3), areaFamily G)
    (face : FanFaceSum m) (vol : PositiveDiagonal (m+1)) (volL : PositiveDiagonal m)
    {U : Set (Point (m+3))} (around : U ∈ 𝓝 0) :
    ∃ T : Body (m+3), (T : Set (Point (m+3))) ⊆ U ∧ Nonempty (SimplexAxis T area) := by
  let u := simplexDirections (m+2)
  obtain ⟨k,V,orig,sub,full⟩ := coordinate_simplex_in around
  let T := fanVertexHull V.vertex
  have ok : bodyOnFan u V.vertex k T := ⟨V.vertex,k,rfl,V.feasible,fun _ _ h => h⟩
  let A i := chartBody (euclideanFacetFrame (u i)).projection (exposedFaceBody (u i) T)
  let w (i) : ℝ≥0 := ⟨mixedQ (m := m) (fun _ => A i) (A i) (A i),(volL _ (full i)).le⟩
  have rows : Fin.cons (α := fun _ : Fin (m+1) => Body (m+3)) T (fun _ => T)=fun _ => T :=
    funext (Fin.cases rfl (fun _ => rfl))
  have formula (X : Body (m+3)) : ((m+3:ℕ):ℝ)*mixedQ (m := m+1) (fun _ => T) X T =
      ∑ i,(w i:ℝ)*supportFn X (u i) := by
    rw [←rows,face u k V (fun _ => T) (fun _ => ok) X T T ok ok,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have ne : (m:ℝ)+3 ≠ 0 := by positivity
    change ((m+3:ℕ):ℝ)*(supportFn X (u i)*((w i:ℝ)/((m:ℝ)+3)))=(w i:ℝ)*supportFn X (u i)
    push_cast
    field_simp
    ring
  have carried := support_of_finite_face_formula (m := m+1) (fun _ => T) T (area _) u w formula
  refine ⟨T,sub,⟨{
    finite := ⟨range V.vertex,finite_range _,rfl⟩
    origin := orig
    positive := vol T ⟨0,orig⟩
    rays := axisRay
    extraRay := minusDiagonal (m+2)
    basis := Pi.basisFun ℝ (Fin (m+3))
    normal := fun i => Pi.basisFun_apply _ _ i
    support := ?_
    weights := fun i => (w i.succ:ℝ)
    extra := w 0
    posWeights := fun i => volL _ (full i.succ)
    nonnegExtra := (w 0).property
    formula := ?_ }⟩⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := carried hz
    exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j,rfl⟩) i
  · intro X
    rw [formula,Fin.sum_univ_succ,add_comm]
    rfl

/-- Ordinary AF, its two-dimensionality-adjacent area representations,
positive self-volume and the ordinary common-fan face sum imply the
positive equality characterization on all tests in dimension m+3. -/
theorem loritz_all_test_supports {m : ℕ} (C : Fin (m+1) → Body (m+3)) (K L B : Body (m+3))
    (ball : isUnitBall B) (full : ∀ i, (interior (C i : Set (Point (m+3)))).Nonempty)
    (area : ∀ G : Fin (m+1) → Body (m+3), areaFamily G) (af : ∀ G : Fin (m+1) → Body (m+3), OrdinaryAF G)
    (areaL : ∀ G : Fin m → Body (m+2), areaFamily G) (afL : ∀ G : Fin m → Body (m+2), OrdinaryAF G)
    (face : FanFaceSum m) (vol : PositiveDiagonal (m+1)) (volL : PositiveDiagonal m)
    (pos : 0 < mixedQ C K L) :
    mixedQ C K L^2=mixedQ C K K*mixedQ C L L ↔
    ∃ (a : ℝ) (v : Point (m+3)), 0 < a ∧ ∀ Z, fits K L (area C Z).choose a v :=
  positive_equality_of_small_simplices C K L B ball full area af areaL afL face
    (fun _ h => simplex_axis_in_every_neighborhood area face vol volL h) pos

/-- The ball-test version of Conjecture A. The final support inclusion
is the classical support lemma for mixed area measures (Shenfeld--van Handel,
Lemma 2.4); the forward implication above does not use that lemma. -/
theorem loritz_ball_support {m : ℕ} (C : Fin (m+1) → Body (m+3)) (K L B : Body (m+3))
    (ball : isUnitBall B) (full : ∀ i, (interior (C i : Set (Point (m+3)))).Nonempty)
    (area : ∀ G : Fin (m+1) → Body (m+3), areaFamily G) (af : ∀ G : Fin (m+1) → Body (m+3), OrdinaryAF G)
    (areaL : ∀ G : Fin m → Body (m+2), areaFamily G) (afL : ∀ G : Fin m → Body (m+2), OrdinaryAF G)
    (face : FanFaceSum m) (vol : PositiveDiagonal (m+1)) (volL : PositiveDiagonal m)
    (dom : ∀ Z, measureSupport (area C Z).choose ⊆ measureSupport (area C B).choose)
    (pos : 0 < mixedQ C K L) :
    mixedQ C K L^2=mixedQ C K K*mixedQ C L L ↔
    ∃ (a : ℝ) (v : Point (m+3)), 0 < a ∧ fits K L (area C B).choose a v := by
  rw [loritz_all_test_supports C K L B ball full area af areaL afL face vol volL pos]
  constructor
  · rintro ⟨a,v,p,fit⟩
    exact ⟨a,v,p,fit B⟩
  · rintro ⟨a,v,p,fit⟩
    exact ⟨a,v,p,fun Z u hu => fit u (dom Z hu)⟩

end AFEquality
