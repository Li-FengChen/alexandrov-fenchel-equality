import AFEquality.InnerPolytope4

open MeasureTheory Set Filter Metric
open scoped Topology BigOperators Pointwise NNReal
noncomputable section
namespace AFEquality

/-- A full-dimensional body has positive fourfold mixed volume, from the
segment lower bound on its actual area measure and domination by a full axis. -/
theorem diagonal_positive4 (T : Body 4) (full : (interior (T : Set (Point 4))).Nonempty) :
    0 < mixedQ (m := 2) ![T,T] T T := by
  have lo := areaFamily.nonneg_body (m := 2) ![T,T] (pairArea4 T T) T T
  by_contra! hn
  let v : Point 4 := Pi.single 0 1
  have vn : v ≠ 0 := by intro h; have := congrFun h 0; simp [v] at this
  obtain ⟨k,pk,low⟩ := uniform_reference_translations4 T T full full
  have b := low T T Subset.rfl Subset.rfl v
  rw [integral_abs_dot (actualMixedArea4_represents T T standardBall4.val)] at b
  have e := areaFamily.zero_of_full_axis (m := 2) ![T,T] (pairArea4 T T) T full
    (le_antisymm hn lo) (supportDifferences.ofBody (symmetricSegment v)) (supportDifferences.ofBody standardBall4.val)
  rw [areaFamily.form_body_body] at e
  rw [e,mul_zero] at b
  exact (not_le_of_gt (mul_pos pk (norm_pos_iff.mpr vn))) b

private def coordinateRay (i : Fin 4) : Dir 4 :=
  ⟨Pi.single i 1,by classical simp [dot,Pi.single_apply]⟩

private def diagonalRay : Dir 4 :=
  ⟨fun _ => -(1/2:ℝ),by norm_num [dot,Fin.sum_univ_four]⟩

private def fiveRays : Fin 5 → Dir 4 := Matrix.vecCons diagonalRay coordinateRay

private theorem strict_rays (i j : Fin 5) (ne : j ≠ i) : dot (fiveRays j).val (fiveRays i).val < 1 := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a,rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b,rfl⟩
  · exact (ne rfl).elim
  · change dot (coordinateRay b).val diagonalRay.val < 1
    norm_num [dot,coordinateRay,diagonalRay,Pi.single_apply,ite_mul]
  · change dot diagonalRay.val (coordinateRay a).val < 1
    norm_num [dot,coordinateRay,diagonalRay,Pi.single_apply,mul_ite]
  · have neq : b ≠ a := fun eq => ne (congrArg Fin.succ eq)
    change dot (coordinateRay b).val (coordinateRay a).val < 1
    simp [dot,coordinateRay,Pi.single_apply,ite_mul,neq,Ne.symm neq]

private theorem radius_bound {b : ℝ} (pb : 0 ≤ b) {k : Fin 5 → ℝ} (small : ∀ i, k i ≤ b)
    {x : Point 4} (hx : x ∈ halfspaceRegion fiveRays k) : ‖x‖ ≤ 5*b := by
  have upper (i : Fin 4) : x i ≤ b := by
    have h := (hx i.succ).trans (small i.succ)
    simpa [fiveRays,coordinateRay,dot,Pi.single_apply,ite_mul] using h
  have bottom := (hx 0).trans (small 0)
  change dot diagonalRay.val x ≤ b at bottom
  simp only [dot,diagonalRay,Fin.sum_univ_four] at bottom
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 5*b)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · fin_cases i
    all_goals first | change -(5*b) ≤ x 0 | change -(5*b) ≤ x 1 | change -(5*b) ≤ x 2 | change -(5*b) ≤ x 3
    all_goals linarith only [bottom,upper 0,upper 1,upper 2,upper 3]
  · linarith only [upper i,pb]

/-- In every prescribed neighborhood of the origin construct a finite
terminal body and prove its five-ray area property from the classical face
identity. The terminal object is independent of K and L. -/
theorem five_facet_terminal_in4 (cl : ClassicalFaces4) {U : Set (Point 4)} (around : U ∈ 𝓝 0) :
    ∃ T : Body 4, FiniteHull T ∧ (0 : Point 4) ∈ interior (T : Set (Point 4)) ∧
      ((T : Set (Point 4)) ⊆ U) ∧ Nonempty (FacetTerminal4 T) := by
  obtain ⟨δ,pδ,inside⟩ := Metric.mem_nhds_iff.mp around
  let r := δ/20
  have pr : 0 < r := by dsimp [r]; positivity
  let h := fun _ : Fin 5 => r
  have closedH : IsClosed (halfspaceRegion fiveRays h) := by
    unfold halfspaceRegion
    rw [setOf_forall]
    exact isClosed_iInter (fun i => isClosed_le (dot_continuous _) continuous_const)
  have compact : IsCompact (halfspaceRegion fiveRays h) := by
    apply (isCompact_closedBall (0 : Point 4) (5*r)).of_isClosed_subset closedH
    intro x hx
    exact mem_closedBall.mpr (by simpa using radius_bound pr.le (fun _ => le_rfl) hx)
  have facets (i : Fin 5) : ∃ x : Point 4, dot (fiveRays i).val x=h i ∧
      ∀ j, j ≠ i → dot (fiveRays j).val x<h j := by
    refine ⟨r • (fiveRays i).val,?_,fun j ne => ?_⟩
    · rw [←normalLinear_apply,map_smul,smul_eq_mul,normalLinear_apply,(fiveRays i).property,mul_one]
    · rw [←normalLinear_apply,map_smul,smul_eq_mul,normalLinear_apply]
      exact mul_lt_of_lt_one_right pr (strict_rays i j ne)
  have near : {k : Fin 5 → ℝ | ∀ i, k i < 2*r} ∈ 𝓝 h := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply i).tendsto h).eventually (gt_mem_nhds (by dsimp [h]; linarith only [pr]))
  obtain ⟨k,small,V,pos,_,_⟩ := simple_refinement_of_halfspaces fiveRays h compact (fun _ => pr) facets near
  let T := fanVertexHull V.vertex
  have oz : (0 : Point 4) ∈ interior (T : Set (Point 4)) := by
    apply mem_interior_iff_mem_nhds.mpr
    change (fanVertexHull V.vertex : Set (Point 4)) ∈ 𝓝 0
    rw [V.description]
    apply eventually_all.mpr
    intro i
    have strict : dot (fiveRays i).val (0 : Point 4) < k i := by simpa [dot] using pos i
    exact ((dot_continuous (fiveRays i).val).tendsto 0).eventually (p := fun a => a ≤ k i) (ge_mem_nhds strict)
  have sub : (T : Set (Point 4)) ⊆ U := by
    intro x hx
    have hx' : x ∈ halfspaceRegion fiveRays k := V.description ▸ hx
    have sz := radius_bound (by linarith : 0 ≤ 2*r) (fun i => (small i).le) hx'
    apply inside
    rw [mem_ball,dist_zero_right]
    dsimp [r] at sz
    linarith only [sz,pδ]
  have good : bodyOnFan fiveRays V.vertex k T := ⟨V.vertex,k,rfl,V.feasible,fun _ _ h => h⟩
  let F (i : Fin 5) := chartBody (facetProjection4 (fiveRays i)) (exposedFaceBody (fiveRays i) T)
  let w (i : Fin 5) : ℝ≥0 := ⟨mixedQ (m := 1) (fun _ => F i) (F i) (F i),
    areaFamily.nonneg_body _ (cl.area3 _) _ _⟩
  have face (X : Body 4) : (4:ℝ)*mixedQ (m := 2) ![T,T] X T =
      ∑ i : Fin 5, (w i : ℝ)*supportFn X (fiveRays i) := by
    rw [cl.face V T X T T good good good,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change 4*(_*(mixedQ (m := 1) (fun _ => F i) (F i) (F i)/4)) = _
    change 4*(_*(mixedQ (m := 1) (fun _ => F i) (F i) (F i)/4)) = mixedQ (m := 1) (fun _ => F i) (F i) (F i)*_
    ring
  refine ⟨T,⟨range V.vertex,finite_range _,rfl⟩,oz,sub,⟨facetTerminal4_of_face_formula T
    coordinateRay diagonalRay (Pi.basisFun ℝ (Fin 4)) ?_ w face (diagonal_positive4 T ⟨0,oz⟩)⟩⟩
  intro i
  exact Pi.basisFun_apply _ _ _

/-- Arbitrary independently located full-dimensional references. The complete
list of remaining global inputs consists of the irredundant finite-hull facet
description, ordinary AF, and the actual area and face identities. -/
theorem loritz4_of_classical_formulas (C D K L : Body 4) (fac : FacetRepresentation4)
    (af : ∀ A G, ordinaryAF4 A G) (cl : ClassicalFaces4)
    (hc : (interior (C : Set (Point 4))).Nonempty) (hd : (interior (D : Set (Point 4))).Nonempty)
    (pos : 0 < mixedQ (m := 2) ![C,D] K L) :
    mixedQ (m := 2) ![C,D] K L^2 = mixedQ ![C,D] K K * mixedQ ![C,D] L L ↔
    ∃ (a : ℝ) (v : Point 4), 0 < a ∧ fits K L (actualMixedArea4 C D standardBall4.val) a v := by
  obtain ⟨p,hp⟩ := hc
  obtain ⟨z,hz⟩ := hd
  have around (X : Body 4) (a : Point 4) (ha : a ∈ interior (X : Set (Point 4))) :
      (pointBody (-a)+X : Set (Point 4)) ∈ 𝓝 0 := by
    have lim : Tendsto (fun v : Point 4 => a+v) (𝓝 0) (𝓝 a) := by
      simpa using (continuous_const.add continuous_id : Continuous (fun v : Point 4 => a+v)).tendsto 0
    filter_upwards [lim.eventually (mem_interior_iff_mem_nhds.mp ha)] with v hv
    exact ⟨-a,rfl,a+v,hv,neg_add_cancel_left a v⟩
  obtain ⟨T,ft,oz,sub,⟨term⟩⟩ := five_facet_terminal_in4 cl (inter_mem (around C p hp) (around D z hz))
  have pos' : 0 < mixedQ (m := 2) ![pointBody (-p)+C,pointBody (-z)+D] K L := by
    rwa [mixedQ_translate_refs4]
  have eq := loritz4_of_classical_facet_inputs T (pointBody (-p)+C) (pointBody (-z)+D) K L fac term ft oz
    (sub.trans inter_subset_left) (sub.trans inter_subset_right) af cl pos'
  simpa only [mixedQ_translate_refs4,actual_area_translate_refs4] using eq

end AFEquality
