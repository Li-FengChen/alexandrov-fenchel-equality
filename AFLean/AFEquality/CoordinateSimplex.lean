import AFEquality.ReferenceCentering

open MeasureTheory Set Filter Metric
open scoped Topology BigOperators Pointwise NNReal
noncomputable section
namespace AFEquality

def axisRay {n : ℕ} (i : Fin n) : Dir n := ⟨Pi.single i 1,by classical simp [dot,Pi.single_apply]⟩

def minusDiagonal (n : ℕ) : Dir (n+1) :=
  ⟨fun _ => -(Real.sqrt ((n+1:ℕ):ℝ))⁻¹,by
    have h : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    have eq := Real.mul_self_sqrt h.le
    simp only [dot,neg_mul_neg,←mul_inv,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,eq]
    exact mul_inv_cancel₀ h.ne'⟩

def simplexDirections (n : ℕ) : Fin (n+2) → Dir (n+1) := Fin.cons (minusDiagonal n) axisRay

private theorem strict_directions (n : ℕ) (i j : Fin (n+2)) (ne : j ≠ i) :
    dot (simplexDirections n j).val (simplexDirections n i).val < 1 := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a,rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b,rfl⟩
  · exact (ne rfl).elim
  · change dot (axisRay b).val (minusDiagonal n).val < 1
    simp [dot,axisRay,minusDiagonal,Pi.single_apply,ite_mul]
    exact (neg_nonpos.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_lt zero_lt_one
  · change dot (minusDiagonal n).val (axisRay a).val < 1
    simp [dot,axisRay,minusDiagonal,Pi.single_apply,mul_ite]
    exact (neg_nonpos.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_lt zero_lt_one
  · have neq : b ≠ a := fun eq => ne (congrArg Fin.succ eq)
    change dot (axisRay b).val (axisRay a).val < 1
    simp [dot,axisRay,Pi.single_apply,ite_mul,neq,Ne.symm neq]

private def radiusFactor (n : ℕ) : ℝ := Real.sqrt ((n+1:ℕ):ℝ)+((n+1:ℕ):ℝ)+1

private theorem simplex_radius (n : ℕ) {b : ℝ} (pb : 0 ≤ b) {k : Fin (n+2) → ℝ} (small : ∀ i, k i ≤ b)
    {x : Point (n+1)} (hx : x ∈ halfspaceRegion (simplexDirections n) k) : ‖x‖ ≤ radiusFactor n * b := by
  classical
  let N : ℝ := ((n+1:ℕ):ℝ)
  let s := Real.sqrt N
  have ps : 0 < s := by dsimp [s,N]; positivity
  have upper (i : Fin (n+1)) : x i ≤ b := by
    have h := (hx i.succ).trans (small i.succ)
    simpa [simplexDirections,axisRay,dot,Pi.single_apply,ite_mul] using h
  have bottom := (hx 0).trans (small 0)
  change (∑ i, -s⁻¹*x i) ≤ b at bottom
  rw [←Finset.mul_sum] at bottom
  have low : -(∑ i, x i) ≤ s*b := by
    have v := mul_le_mul_of_nonneg_left bottom ps.le
    rwa [←mul_assoc,mul_neg,mul_inv_cancel₀ ps.ne',neg_one_mul] at v
  have nr : 0 ≤ N*b := mul_nonneg (by dsimp [N]; positivity) pb
  have sr : 0 ≤ s*b := mul_nonneg ps.le pb
  have iden : radiusFactor n*b=s*b+N*b+b := by dsimp [radiusFactor,s,N]; ring
  apply (pi_norm_le_iff_of_nonneg (by rw [iden]; positivity : 0 ≤ radiusFactor n*b)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_le,iden]
  have off : ∑ j ∈ Finset.univ.erase i, x j ≤ N*b := by
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, b := Finset.sum_le_sum (fun j _ => upper j)
      _ ≤ ∑ _j : Fin (n+1), b := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => pb)
      _ = N*b := by simp [N]
  have split := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
  constructor <;> linarith only [off,split,low,upper i,pb,nr,sr]

/-- An actual polytope with just the coordinate normals and the negative
diagonal. Every listed facet has interior in its Euclidean chart. -/
theorem coordinate_simplex_in {n : ℕ} {U : Set (Point (n+1))} (around : U ∈ 𝓝 0) :
    ∃ (k : Fin (n+2) → ℝ) (V : HalfspaceVertexData (simplexDirections n) k),
      (0 : Point (n+1)) ∈ interior (fanVertexHull V.vertex : Set (Point (n+1))) ∧
      ((fanVertexHull V.vertex : Set (Point (n+1))) ⊆ U) ∧
      ∀ i, (interior (chartBody (euclideanFacetFrame (simplexDirections n i)).projection
        (exposedFaceBody (simplexDirections n i) (fanVertexHull V.vertex)) : Set (Point n))).Nonempty := by
  obtain ⟨δ,pδ,inside⟩ := Metric.mem_nhds_iff.mp around
  have pf : 0 < radiusFactor n := by dsimp [radiusFactor]; positivity
  let r := δ/(4*radiusFactor n)
  have pr : 0 < r := by dsimp [r]; positivity
  let h := fun _ : Fin (n+2) => r
  let u := simplexDirections n
  have closedH : IsClosed (halfspaceRegion u h) := by
    unfold halfspaceRegion
    rw [setOf_forall]
    exact isClosed_iInter (fun i => isClosed_le (dot_continuous _) continuous_const)
  have compact : IsCompact (halfspaceRegion u h) := by
    apply (isCompact_closedBall (0 : Point (n+1)) (radiusFactor n*r)).of_isClosed_subset closedH
    intro x hx
    exact mem_closedBall.mpr (by simpa using simplex_radius n pr.le (fun _ => le_rfl) hx)
  have facets (i : Fin (n+2)) : ∃ x : Point (n+1), dot (u i).val x=h i ∧ ∀ j, j ≠ i → dot (u j).val x<h j := by
    refine ⟨r • (u i).val,?_,fun j ne => ?_⟩
    · rw [←normalLinear_apply,map_smul,smul_eq_mul,normalLinear_apply,(u i).property,mul_one]
    · rw [←normalLinear_apply,map_smul,smul_eq_mul,normalLinear_apply]
      exact mul_lt_of_lt_one_right pr (strict_directions n i j ne)
  have near : {k : Fin (n+2) → ℝ | ∀ i, k i < 2*r} ∈ 𝓝 h := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply i).tendsto h).eventually (gt_mem_nhds (by dsimp [h]; linarith only [pr]))
  obtain ⟨k,small,V,pos,strict,_⟩ := simple_refinement_of_halfspaces u h compact (fun _ => pr) facets near
  refine ⟨k,V,?_,?_,fun i => ?_⟩
  · apply mem_interior_iff_mem_nhds.mpr
    rw [V.description]
    apply eventually_all.mpr
    intro i
    have strict0 : dot (u i).val (0 : Point (n+1)) < k i := by simpa [dot] using pos i
    exact ((dot_continuous (u i).val).tendsto 0).eventually (p := fun a => a ≤ k i) (ge_mem_nhds strict0)
  · intro x hx
    have hx' : x ∈ halfspaceRegion u k := V.description ▸ hx
    have sz := simplex_radius n (by linarith only [pr] : 0 ≤ 2*r) (fun i => (small i).le) hx'
    apply inside
    rw [mem_ball,dist_zero_right]
    have fac : radiusFactor n*(2*r)=δ/2 := by dsimp [r]; field_simp; ring
    linarith only [sz,fac,pδ]
  · let F := euclideanFacetFrame (u i)
    exact facet_chart_interior V i F.projection F.lift F.rightInv F.tangent (strict i)

end AFEquality
