import AFEquality.HalfspaceVertices

open Set Filter
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

private theorem closed_region {n : ℕ} {ι : Type*} (u : ι → Dir n) (h : ι → ℝ) :
    IsClosed (halfspaceRegion u h) := by
  unfold halfspaceRegion
  rw [Set.setOf_forall]
  exact isClosed_iInter (fun i => isClosed_le (dot_continuous _) continuous_const)

/-- Boundedness, all genuine facets, simplicity and refinement hold for one
choice of heights. The compact window for incidence stability is constructed
from the old body. An old facet is specified by one strictly relative-interior
witness; the normals are unit vectors. -/
theorem simple_refinement_of_halfspaces {n : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Dir n) (h : ι → ℝ) (compact : IsCompact (halfspaceRegion u h))
    (positive : ∀ i, 0 < h i)
    (facets : ∀ i, ∃ x : Point n, dot (u i).val x=h i ∧ ∀ j, j ≠ i → dot (u j).val x < h j)
    {U : Set (ι → ℝ)} (near : U ∈ 𝓝 h) :
    ∃ k ∈ U, ∃ V : HalfspaceVertexData u k,
      (∀ i, 0 < k i) ∧
      (∀ i, ∃ x : Point n, dot (u i).val x=k i ∧ ∀ j, j ≠ i → dot (u j).val x < k j) ∧
      ∀ v, ∃ y ∈ halfspaceRegion u h, ∀ i, dot (u i).val (V.vertex v)=k i → dot (u i).val y=h i := by
  classical
  let R := halfspaceRegion u h
  let W := (fun x : Point n => (2:ℝ) • x) '' R
  have cw : IsCompact W := compact.image (continuous_const.smul continuous_id)
  have heights : ∀ᶠ k in 𝓝 h, ∀ i, 0 < k i ∧ k i < 2*h i := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply i).tendsto h).eventually
      (inter_mem (lt_mem_nhds (positive i)) (gt_mem_nhds (by linarith only [positive i] : h i < 2*h i)))
  choose p touch strict using facets
  let y (k : ι → ℝ) (i : ι) := p i+(k i-h i) • (u i).val
  have shift (k : ι → ℝ) (i : ι) : dot (u i).val (y k i)=k i := by
    change dot (u i).val (p i+(k i-h i) • (u i).val)=_
    rw [←normalLinear_apply,map_add,map_smul,smul_eq_mul,normalLinear_apply,normalLinear_apply,touch,(u i).property]
    ring
  have atOld (i) : y h i=p i := by simp [y]
  have wall : ∀ᶠ k in 𝓝 h, ∀ i j, j ≠ i → dot (u j).val (y k i) < k j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases e : j=i
    · exact Eventually.of_forall (fun _ hn => (hn e).elim)
    have ct : Continuous (fun k : ι → ℝ => dot (u j).val (y k i)) :=
      (dot_continuous _).comp (continuous_const.add (((continuous_apply i).sub continuous_const).smul continuous_const))
    have ht : dot (u j).val (y h i) < h j := (atOld i ▸ strict i j e)
    filter_upwards [(isOpen_lt ct (continuous_apply j)).mem_nhds ht] with k lt
    exact fun _ => lt
  let O := U ∩ {k : ι → ℝ | (∀ i, 0 < k i ∧ k i < 2*h i) ∧ ∀ i j, j ≠ i → dot (u j).val (y k i) < k j}
  have ok : O ∈ 𝓝 h := inter_mem near (heights.and wall)
  obtain ⟨k,⟨inU,bnd,rel⟩,inherit,indep⟩ := generic_facet_perturbation (fun i => (u i).val) cw h ok
  have window : halfspaceRegion u k ⊆ W := by
    intro x hx
    refine ⟨(1/2:ℝ) • x,?_,?_⟩
    · intro i
      rw [←normalLinear_apply,map_smul,smul_eq_mul,normalLinear_apply]
      linarith only [hx i,(bnd i).2]
    · change (2:ℝ) • ((1/2:ℝ) • x)=x
      rw [smul_smul]; norm_num
  have fresh : IsCompact (halfspaceRegion u k) := cw.of_isClosed_subset (closed_region u k) window
  have origin : (0 : Point n) ∈ halfspaceRegion u k := by
    intro i
    simpa [dot] using (bnd i).1.le
  have actual (i) : y k i ∈ halfspaceRegion u k := by
    intro j
    by_cases e : j=i
    · subst j; exact (shift k i).le
    · exact (rel i j e).le
  let active (x : Point n) := Finset.univ.filter (fun i => dot (u i).val x=k i)
  have mem (x i) : i ∈ active x ↔ dot (u i).val x=k i := by simp [active]
  have independent (x : Point n) : LinearIndependent ℝ (fun i : {i // dot (u i).val x=k i} => (u i.val).val) := by
    let f (i : {i // dot (u i).val x=k i}) : {i // i ∈ active x} := ⟨i.val,(mem ..).mpr i.property⟩
    have inj : Function.Injective f := fun a b eq => Subtype.ext (congrArg (fun t : {i // i ∈ active x} => t.val) eq)
    exact (indep x (active x) (fun i hi => (mem ..).mp hi)).comp f inj
  obtain ⟨V⟩ := halfspace_vertices_exist u k fresh ⟨0,origin⟩
    (fun i => ⟨y k i,actual i,shift ..⟩) (fun x _ => independent x)
  refine ⟨k,inU,V,fun i => (bnd i).1,fun i => ⟨y k i,shift ..,rel i⟩,fun v => ?_⟩
  have old := inherit (active (V.vertex v)) ⟨V.vertex v,window (V.feasible v),V.feasible v,
    fun _ hi => (mem ..).mp hi⟩
  obtain ⟨z,_,feas,tight⟩ := old
  exact ⟨z,feas,fun i hi => tight i ((mem ..).mpr hi)⟩

end AFEquality
