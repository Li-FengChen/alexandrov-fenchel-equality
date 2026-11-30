import AFEquality.MixedRidgeInduction

open Set Filter
open scoped Topology BigOperators Pointwise
noncomputable section
namespace AFEquality.InductiveAF

variable {m : ℕ}

/-- Strictly thicken all reference bodies by the defining simple polytope.
Only the lower numerical inequality and the area representations in the
three consecutive dimensions enter this computation. -/
private theorem thick_AF (step : Step (m+1)) (ridgeArea : ∀ G : Fin m → Body (m+2), areaFamily G)
    {d : ℕ} (u : Fin d → Dir (m+4)) (k : Fin d → ℝ) (V : HalfspaceVertexData u k)
    (pk : ∀ i, 0 < k i)
    (oneFace : ∀ i, ∃ p : Point (m+4), dot (u i).val p=k i ∧ ∀ l, l≠i → dot (u l).val p<k l)
    (C : Fin (m+2) → Body (m+4)) (X Y : Body (m+4)) (center : (0 : Point (m+4)) ∈ C 0)
    (gc : ∀ j, bodyOnFan u V.vertex k (C j))
    (gx : bodyOnFan u V.vertex k X) (gy : bodyOnFan u V.vertex k Y) (t : ℝ) (pt : 0<t) :
    let P := fanVertexHull V.vertex
    let G := fun j => C j+t • P
    mixedQ G X X*mixedQ G Y Y ≤ (mixedQ G X Y)^2 := by
  intro P G
  let R := G 0
  let H (j : Fin (m+1)) := G j.succ
  have gs (j) : bodyOnFan u V.vertex k (G j) := (thickened_reference_on_fan V (gc j) pt).1
  have finite (j) : FiniteHull (G j) := by
    obtain ⟨p,_,e,_,_⟩ := gs j
    exact ⟨range p,finite_range _,congrArg SetLike.coe e⟩
  have full (i j) : (interior (face (u i) (G j) : Set (Point (m+3)))).Nonempty := by
    let F := euclideanFacetFrame (u i)
    exact thickened_facet_interior V i F.projection F.lift F.rightInv F.tangent (oneFace i) (C j) pt
  have refs : G=Fin.cons R H := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  rw [refs]
  apply ordinary_of_ridge_support step u k V R H (gs 0) (fun j => gs j.succ) _ _ _ X Y gx gy
  · intro i
    have nn : 0 ≤ supportFn (C 0) (u i) := by simpa [dot] using point_le_support _ 0 center (u i)
    change 0 < supportFn (C 0+t • fanVertexHull V.vertex) (u i)
    rw [support_add_body,support_scale_body _ _ pt.le,reference_fan_heights]
    exact add_pos_of_nonneg_of_pos nn (mul_pos pt (pk i))
  · intro i
    exact positive_full_mixed step.facet _ _ _ (fun j => full i j.succ) (full i 0) (full i 0)
  · intro v i j _ hi hj z c pos eq
    have model := model_ridge_interior V v i j hi hj z c pos eq
    exact positive_ridge step ridgeArea _ _ R H (finite 0) (fun l => finite l.succ)
      (thick_ridge _ _ (C 0) P pt model) (fun l => thick_ridge _ _ (C l.succ) P pt model)

open private AFEquality.finite_sum_hull from AFEquality.TupleFanApproximation in
private theorem centered_AF (step : Step (m+1)) (ridgeArea : ∀ G : Fin m → Body (m+2), areaFamily G)
    (C : Fin (m+2) → Body (m+4)) (X Y : Body (m+4)) (fc : ∀ j, FiniteHull (C j))
    (fx : FiniteHull X) (fy : FiniteHull Y) (origin : (0 : Point (m+4)) ∈ C 0) :
    mixedQ C X X*mixedQ C Y Y ≤ (mixedQ C X Y)^2 := by
  classical
  obtain ⟨_,simplex,inside,_,_⟩ := coordinate_simplex_in (n := m+3) (U := univ) univ_mem
  let T := fanVertexHull simplex.vertex
  let B := ∑ i,C i
  let S := B+X+Y
  obtain ⟨p,hp⟩ := S.nonempty
  let Q := pointBody (-p)
  let W := Q+S+T
  have fs : FiniteHull S := (((AFEquality.finite_sum_hull C fc).add fx).add fy)
  have ft : FiniteHull T := ⟨range simplex.vertex,finite_range _,rfl⟩
  have fw : FiniteHull W := ((finiteHull_point (-p)).add fs).add ft
  have sub : (T : Set (Point (m+4))) ⊆ W := by
    have inSum : (0 : Point (m+4)) ∈ Q+S := ⟨-p,rfl,p,hp,neg_add_cancel p⟩
    exact fun z hz => ⟨0,inSum,z,hz,zero_add z⟩
  obtain ⟨d,u,desc,positive,facets⟩ := irredundant_finite_hull W fw (interior_mono sub inside)
  obtain ⟨k,_,V,pk,oneFace,summand⟩ := common_fan_for_summands W u desc positive facets (U := univ) univ_mem
  let P := fanVertexHull V.vertex
  have p0 : (0 : Point (m+4)) ∈ P := by
    change (0 : Point (m+4)) ∈ (fanVertexHull V.vertex : Set (Point (m+4)))
    rw [V.description]; intro i; simpa [dot] using (pk i).le
  have gX := summand X (B+Y+Q+T) (by simp only [W,S,add_assoc,add_comm,add_left_comm])
  have gY := summand Y (B+X+Q+T) (by simp only [W,S,add_assoc,add_comm,add_left_comm])
  have gC (i) : bodyOnFan u V.vertex k (C i) := by
    let rest := ∑ j ∈ Finset.univ.erase i,C j
    have total : C i+rest=B := Finset.add_sum_erase _ _ (Finset.mem_univ i)
    apply summand _ (rest+X+Y+Q+T)
    dsimp only [W,S]; rw [←total]; simp only [add_assoc,add_left_comm,add_comm]
  let G (s : ℝ) := fun i => C i+s • P
  have clim : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 C) :=
    tendsto_pi_nhds.mpr (fun i => (thicken_limit (C i) P p0).mono_left nhdsWithin_le_nhds)
  have lim (K L : Body (m+4)) : Tendsto (fun t => mixedQ (G t) K L) (𝓝[>] (0:ℝ)) (𝓝 (mixedQ C K L)) := by
    let f (Z : Fin (m+2) → Body (m+4)) := mixedQ Z K L
    have cont : Continuous f := mixedQ_continuous (fun i => continuous_apply i) continuous_const continuous_const
    exact (cont.tendsto _).comp clim
  apply le_of_tendsto_of_tendsto ((lim X X).mul (lim Y Y)) ((lim X Y).pow 2)
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
  exact thick_AF step ridgeArea u k V pk oneFace C X Y origin gC gX gY t ht

/-- Numerical AF in dimension m+4 from the preceding dimension and positive
mixed-area representation in dimensions m+2, m+3 and m+4. -/
theorem ordinary_next (step : Step (m+1)) (ridgeArea : ∀ G : Fin m → Body (m+2), areaFamily G)
    (C : Fin (m+2) → Body (m+4)) : OrdinaryAF C := by
  apply ordinaryAF_of_finite_hulls _ C
  intro G X Y fg fx fy
  choose p inside using fun i => (G i).nonempty
  let A := fun i => pointBody (-p i)+G i
  have center : (0 : Point (m+4)) ∈ A 0 := ⟨-p 0,rfl,p 0,inside 0,neg_add_cancel _⟩
  have h := centered_AF step ridgeArea A X Y (fun i => (finiteHull_point _).add (fg i)) fx fy center
  simpa only [A,mixedQ_translate_tuple] using h

end AFEquality.InductiveAF

namespace AFEquality

/-- Geometric AF equality in all dimensions from the single high-dimensional
family of positive mixed-area representations on finite polytopes. Ordinary
AF has been discharged by induction. -/
theorem paper_of_finite_area_from_five
    (highArea : ∀ k, FiniteAreaRepresentation (k+3)) : PaperTheorem := by
  have area : ∀ m (G : Fin m → Body (m+2)), areaFamily G := by
    intro m
    cases m with
    | zero => exact planar_area_unconditional
    | succ k =>
      cases k with
      | zero => exact spatial_area_unconditional
      | succ l =>
        cases l with
        | zero =>
          intro G
          have rows : G=![G 0,G 1] := by funext i; fin_cases i <;> rfl
          rw [rows]; exact fun X => ⟨_,actualMixedArea4_represents ..⟩
        | succ k => exact area_of_finite_area (highArea k)
  have af : ∀ k (G : Fin (k+2) → Body (k+4)), OrdinaryAF G := by
    intro k
    induction k with
    | zero => exact FanBochnerFour.four_ordinary_AF
    | succ k ih =>
      exact InductiveAF.ordinary_next (m := k+1) ⟨area _,area _,ih⟩ (area _)
  apply paper_of_finite_AF_and_area_from_five highArea
  intro k G X Y _ _ _
  exact af (k+1) G X Y

end AFEquality
