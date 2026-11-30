import AFEquality.RefiningCharts4

open MeasureTheory Set Filter Metric
open scoped Topology BigOperators Pointwise
noncomputable section
namespace AFEquality

/-- The classical three-dimensional area representations and ordinary AF, and
the four-dimensional polytope face formula in fixed orthogonal coordinates.
No statements about necessity, stability or near-extremals occur here. -/
structure ClassicalFaces4 : Prop where
  area3 : ∀ H : Fin 1 → Body 3, areaFamily H
  af3 : ∀ (H : Fin 1 → Body 3) X Y, mixedQ H X X*mixedQ H Y Y ≤ (mixedQ H X Y)^2
  face : ∀ {d : ℕ} {u : Fin d → Dir 4} {k : Fin d → ℝ} (V : HalfspaceVertexData u k)
    (H X Y Z : Body 4), bodyOnFan u V.vertex k H → bodyOnFan u V.vertex k Y → bodyOnFan u V.vertex k Z →
    mixedQ (m := 2) ![Z,H] X Y = ∑ i, supportFn X (u i) *
      (mixedQ (m := 1) (fun _ => chartBody (facetProjection4 (u i)) (exposedFaceBody (u i) H))
        (chartBody (facetProjection4 (u i)) (exposedFaceBody (u i) Y))
        (chartBody (facetProjection4 (u i)) (exposedFaceBody (u i) Z))/4)

/-- A finite old sum of which the fixed T and the four input bodies are
Minkowski summands. The half-space description is for this one old body. -/
structure SumDescription4 (P : BodyTuple4) (T : Body 4) where
  count : ℕ
  sumBody : Body 4
  u : Fin count → Dir 4
  description : (sumBody : Set (Point 4)) = halfspaceRegion u (fun i => supportFn sumBody (u i))
  positive : ∀ i, 0 < supportFn sumBody (u i)
  facets : ∀ i, ∃ x : Point 4, dot (u i).val x=supportFn sumBody (u i) ∧
    ∀ j, j ≠ i → dot (u j).val x < supportFn sumBody (u j)
  summandT : ∃ Y, sumBody=T+Y
  summandC : ∃ Y, sumBody=P.1+Y
  summandD : ∃ Y, sumBody=P.2.1+Y
  summandK : ∃ Y, sumBody=P.2.2.1+Y
  summandL : ∃ Y, sumBody=P.2.2.2+Y
  origin : (0 : Point 4) ∈ T
  insideC : (T : Set (Point 4)) ⊆ P.1
  insideD : (T : Set (Point 4)) ⊆ P.2.1

def thickenTuple4 (P : BodyTuple4) (G : Body 4) (t : ℝ) : BodyTuple4 :=
  (P.1+t • G,P.2.1+t • G,P.2.2.1+t • G,P.2.2.2+t • G)

/-- Actual common-fan data, including full facets in the chosen Euclidean
charts, are constructed for every positive thickening of all four bodies.
The terminal simplex is retained as the same unthickened summand. -/
theorem common_data_of_sum_description4 {P : BodyTuple4} {T : Body 4}
    (s : SumDescription4 P T) (cl : ClassicalFaces4) :
    ∃ G : Body 4, (0 : Point 4) ∈ G ∧
      ∀ t : ℝ, 0 < t → Nonempty (CommonFacetData4 (thickenTuple4 P G t) T) := by
  classical
  obtain ⟨k,_,V,pos,allX⟩ := simultaneous_refining_charts4 s.sumBody s.u s.description s.positive s.facets
    (U := univ) univ_mem
  let G := fanVertexHull V.vertex
  have zero : (0 : Point 4) ∈ G := by
    change (0 : Point 4) ∈ (fanVertexHull V.vertex : Set (Point 4))
    rw [V.description]; intro i; simpa [dot] using (pos i).le
  refine ⟨G,zero,fun t pt => ?_⟩
  let good := bodyOnFan s.u V.vertex k
  obtain ⟨zT,eT⟩ := s.summandT
  have gt : good T := (allX T zT eT).1
  have inc {X : Body 4} (inside : (T : Set (Point 4)) ⊆ X) :
      (T : Set (Point 4)) ⊆ X+t • G := by
    intro x hx; exact ⟨x,inside hx,t • (0 : Point 4),Set.smul_mem_smul_set zero,by simp⟩
  have thick (X : Body 4) (sum : ∃ Z, s.sumBody=X+Z) :
      good (X+t • G) ∧ (∀ i, (interior (chartBody (facetProjection4 (s.u i))
        (exposedFaceBody (s.u i) (X+t • G)) : Set (Point 3))).Nonempty) ∧
        ((0 : Point 4) ∈ X → ∀ i, 0 < supportFn (X+t • G) (s.u i)) := by
    obtain ⟨z,eq⟩ := sum; exact (allX X z eq).2 t pt
  have c := thick P.1 s.summandC
  have d := thick P.2.1 s.summandD
  have geometry (X H : Body 4) (gH : good H) (gx : good X)
      (nested : (T : Set (Point 4)) ⊆ X) (px : ∀ i, 0 < supportFn X (s.u i))
      (fx : ∀ i, (interior (chartBody (facetProjection4 (s.u i))
        (exposedFaceBody (s.u i) X) : Set (Point 3))).Nonempty) :
      FaceGeometry4 X H T s.u good := by
    refine ⟨fun i => facetProjection4 (s.u i),gx,gt,s.origin,nested,px,fx,
      fun _ => cl.area3 _,fun _ => cl.af3 _,?_⟩
    intro A Y Z gy gz
    simpa using cl.face V H A Y Z gH gy gz
  exact ⟨commonFacetData4_from_halfspaces s.u k V (thickenTuple4 P G t) T
    (geometry _ _ d.1 c.1 (inc s.insideC) (c.2.2 (s.insideC s.origin)) c.2.1)
    (geometry _ T gt d.1 (inc s.insideD) (d.2.2 (s.insideD s.origin)) d.2.1)
    (thick _ s.summandK).1 (thick _ s.summandL).1⟩

theorem thicken_limit {n : ℕ} (X G : Body n) (zero : (0 : Point n) ∈ G) :
    Tendsto (fun t : ℝ => X+t • G) (𝓝 0) (𝓝 X) := by
  obtain ⟨M,pm,bd⟩ := G.isBounded.exists_pos_norm_le
  have est (t : ℝ) : dist (X+t • G) X ≤ |t| * M := by
    rw [←ConvexBody.hausdorffDist_coe]
    apply hausdorffDist_le_of_mem_dist (mul_nonneg (abs_nonneg _) pm.le)
    · rintro _ ⟨a,ha,_,⟨g,hg,rfl⟩,rfl⟩
      exact ⟨a,ha,by simpa [dist_eq_norm,norm_smul,Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_left (bd g hg) (abs_nonneg t)⟩
    · intro x hx
      refine ⟨x,⟨x,hx,t • (0 : Point n),Set.smul_mem_smul_set zero,by simp⟩,?_⟩
      simpa only [dist_self] using mul_nonneg (abs_nonneg t) pm.le
  apply Metric.tendsto_nhds.mpr
  intro ε pe
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (div_pos pe pm)] with t ht
  exact (est t).trans_lt ((lt_div_iff₀ pm).mp (by simpa [mem_ball,dist_eq_norm] using ht))

/-- No uniform radius for the refining polytopes is required. For any one
convergent sequence of old descriptions, choose the thickness at each index
so that the actual common-fan tuples still converge to the same limit. -/
theorem common_fan_sequence_of_sums4 {P : BodyTuple4} {Pj : ℕ → BodyTuple4} {T : Body 4}
    (lim : Tendsto Pj atTop (𝓝 P)) (s : ∀ j, SumDescription4 (Pj j) T) (cl : ClassicalFaces4) :
    ∃ Q : ℕ → BodyTuple4, Tendsto Q atTop (𝓝 P) ∧ ∀ j, Nonempty (CommonFacetData4 (Q j) T) := by
  classical
  choose G zero good using fun j => common_data_of_sum_description4 (s j) cl
  have thick (j) : Tendsto (thickenTuple4 (Pj j) (G j)) (𝓝 0) (𝓝 (Pj j)) :=
    (thicken_limit _ _ (zero j)).prodMk_nhds ((thicken_limit _ _ (zero j)).prodMk_nhds
      ((thicken_limit _ _ (zero j)).prodMk_nhds (thicken_limit _ _ (zero j))))
  let e (j : ℕ) := (1:ℝ)/((j:ℝ)+1)
  have pe (j) : 0 < e j := by dsimp [e]; positivity
  have pick (j) : ∃ t : ℝ, 0 < t ∧ dist (thickenTuple4 (Pj j) (G j) t) (Pj j) < e j := by
    have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (thickenTuple4 (Pj j) (G j) t) (Pj j) < e j :=
      ((thick j).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually (ball_mem_nhds _ (pe j))
    have positive : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
    exact (positive.and near).exists
  choose t pt close using pick
  let Q (j) := thickenTuple4 (Pj j) (G j) (t j)
  have e0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have q0 : Tendsto (fun j => dist (Q j) (Pj j)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun j => (close j).le) e0
  exact ⟨Q,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun j => dist_triangle (Q j) (Pj j) P) (by simpa using q0.add (tendsto_iff_dist_tendsto_zero.mp lim))),
    fun j => good j _ (pt j)⟩

theorem loritz4_of_sum_descriptions {P : BodyTuple4} {Pj : ℕ → BodyTuple4} (T : Body 4)
    (term : FacetTerminal4 T) (af : ∀ A G, ordinaryAF4 A G) (cl : ClassicalFaces4)
    (lim : Tendsto Pj atTop (𝓝 P)) (s : ∀ j, SumDescription4 (Pj j) T)
    (hc : (interior (P.1 : Set (Point 4))).Nonempty) (hd : (interior (P.2.1 : Set (Point 4))).Nonempty)
    (pos : 0 < mixedQ (tupleRefs4 P) P.2.2.1 P.2.2.2) :
    let q := mixedQ (tupleRefs4 P)
    q P.2.2.1 P.2.2.2^2 = q P.2.2.1 P.2.2.1*q P.2.2.2 P.2.2.2 ↔
    ∃ (a : ℝ) (v : Point 4), 0 < a ∧ fits P.2.2.1 P.2.2.2
      (actualMixedArea4 P.1 P.2.1 standardBall4.val) a v := by
  obtain ⟨Q,qLim,data⟩ := common_fan_sequence_of_sums4 lim s cl
  exact loritz4_of_common_fan_data T term af qLim (fun j => (data j).some) hc hd pos

end AFEquality
