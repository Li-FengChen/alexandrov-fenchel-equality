import AFEquality.SimpleRefinement

open Set
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

private theorem normal_upper {n : ℕ} (X : Body n) (u : Dir n) {x : Point n}
    (hx : x ∈ X) : dot u.val x ≤ supportFn X u := by
  have flip : dot u.val x = dot x u.val := by simp only [dot,mul_comm]
  exact flip.trans_le (point_le_support X x hx u)

/-- Actual points of X attaining the incident support values determine all of
X. The reconstructed hull may have coincident vertices or lower dimension. -/
theorem on_fan_of_incident_points {n : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → Dir n} {k : ι → ℝ} (V : HalfspaceVertexData u k) (X : Body n)
    (g : Fin (V.last+1) → Point n) (inside : ∀ v, g v ∈ X)
    (tight : ∀ v i, dot (u i).val (V.vertex v)=k i → dot (u i).val (g v)=supportFn X (u i)) :
    bodyOnFan u V.vertex k X := by
  classical
  let a := fun i => supportFn X (u i)
  have upper (v i) : dot (u i).val (g v) ≤ a i := normal_upper X (u i) (inside v)
  refine ⟨g,a,?_,upper,tight⟩
  apply body_support_injective
  apply Subtype.ext
  funext w
  change supportFn X w = supportFn (fanVertexHull g) w
  obtain ⟨v,c,nonneg,sum,active⟩ := facet_cover_of_descriptions u V.vertex k V.description V.bases V.rays w
  have atHull := cone_support u g a upper w v c nonneg sum (fun i hi => tight v i (active i hi))
  rw [atHull]
  apply le_antisymm
  · apply csSup_le (X.nonempty.image _)
    rintro _ ⟨x,hx,rfl⟩
    change dot w.val x ≤ _
    rw [←sum,combineNormals]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (normal_upper X (u i) hx) (nonneg i))
  · have eq : dot w.val (g v) = ∑ i, c i*a i := by
      rw [←sum,combineNormals]
      apply Finset.sum_congr rfl
      intro i _
      rcases eq_or_lt_of_le (nonneg i) with zero | lt
      · simp [←zero]
      · rw [tight v i (active i lt)]
    exact eq.symm.trans_le (normal_upper X w (inside v))

/-- A single simple refinement of an old polytope automatically carries
every one of its Minkowski summands, simultaneously, including a fixed simplex.
Only facet heights and the compact half-space description of the old sum enter. -/
theorem common_fan_for_summands {n : ℕ} {ι : Type*} [Fintype ι] (W : Body n)
    (u : ι → Dir n) (description : (W : Set (Point n)) = halfspaceRegion u (fun i => supportFn W (u i)))
    (positive : ∀ i, 0 < supportFn W (u i))
    (facets : ∀ i, ∃ x : Point n, dot (u i).val x = supportFn W (u i) ∧
      ∀ j, j ≠ i → dot (u j).val x < supportFn W (u j))
    {U : Set (ι → ℝ)} (near : U ∈ 𝓝 (fun i => supportFn W (u i))) :
    ∃ k ∈ U, ∃ V : HalfspaceVertexData u k,
      (∀ i, 0 < k i) ∧
      (∀ i, ∃ x : Point n, dot (u i).val x=k i ∧ ∀ j, j ≠ i → dot (u j).val x < k j) ∧
      ∀ X Y : Body n, W = X+Y → bodyOnFan u V.vertex k X := by
  classical
  obtain ⟨k,inU,V,pos,rel,owns⟩ := simple_refinement_of_halfspaces u (fun i => supportFn W (u i))
    (description ▸ W.isCompact) positive facets near
  refine ⟨k,inU,V,pos,rel,fun X Y sum => ?_⟩
  choose z zs contact using owns
  have isSum (v) : z v ∈ (X+Y : Body n) := by
    rw [←sum]
    change z v ∈ (W : Set (Point n))
    rw [description]
    exact zs v
  have pieces (v) : ∃ x ∈ X, ∃ y ∈ Y, x+y=z v := isSum v
  choose x hx y hy xy using pieces
  apply on_fan_of_incident_points V X x hx
  intro v i hit
  have reached := contact v i hit
  rw [←xy v,←normalLinear_apply,map_add,normalLinear_apply,normalLinear_apply,sum,support_add_body] at reached
  exact le_antisymm (normal_upper X (u i) (hx v))
    (by linarith only [reached,normal_upper Y (u i) (hy v)])

end AFEquality
