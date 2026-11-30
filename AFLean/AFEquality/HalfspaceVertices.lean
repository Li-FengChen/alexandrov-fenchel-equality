import AFEquality.HalfspaceCones
import Mathlib.Analysis.Convex.KreinMilman

open Set Filter
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

/-- At an extreme point of a finite half-space intersection, the active
normals span the ambient space, even if the description is redundant. -/
theorem active_normals_span {n : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Dir n) (h : ι → ℝ) (x : Point n)
    (extreme : x ∈ (halfspaceRegion u h).extremePoints ℝ) :
    Submodule.span ℝ (range (fun i : {i // dot (u i).val x=h i} => (u i.val).val)) = ⊤ := by
  classical
  let I := {i // dot (u i).val x=h i}
  let N := Submodule.span ℝ (range (fun i : I => (u i.val).val))
  change N = ⊤
  by_contra hn
  obtain ⟨F,nonzero,ker⟩ := N.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
  let d : Point n := fun j => F (Pi.single j 1)
  have eval (z : Point n) : dot z d = F z := coordinates_of_linear F z
  have tangent (i) (hit : dot (u i).val x=h i) : dot (u i).val d=0 := by
    rw [eval]
    exact ker (Submodule.subset_span (mem_range_self (⟨i,hit⟩ : I)))
  have plus := eventually_feasible_direction u h extreme.1 (fun i hit => (tangent i hit).le)
  have minus := eventually_feasible_direction (d := -d) u h extreme.1 (fun i hit => by
    rw [←normalLinear_apply,map_neg,normalLinear_apply,tangent i hit,neg_zero])
  obtain ⟨t,⟨ha,hb⟩,ht⟩ := ((plus.and minus).and
    (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  have middle : x ∈ openSegment ℝ (x+t • d) (x+t • -d) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext i; simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]; ring
  have stop := (mem_extremePoints_iff_left.mp extreme).2 _ ha _ hb middle
  have td : t • d=0 := add_eq_left.mp stop
  have dz : d=0 := (smul_eq_zero.mp td).resolve_left (ne_of_gt ht)
  apply nonzero
  apply LinearMap.ext
  intro z
  change F z=0
  rw [←eval,dz]
  simp [dot]

/-- Tight indices distinguish extreme points. This gives finiteness without
assuming any vertex list or any general polytope representation theorem. -/
theorem finite_halfspace_extremes {n : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Dir n) (h : ι → ℝ) : ((halfspaceRegion u h).extremePoints ℝ).Finite := by
  classical
  let A := (halfspaceRegion u h).extremePoints ℝ
  let indices (x : A) : Finset ι := Finset.univ.filter (fun i => dot (u i).val x.val = h i)
  have inject : Function.Injective indices := by
    intro x y eq
    let I := {i // dot (u i).val x.val=h i}
    let F := normalLinear (x.val-y.val)
    have bound : Submodule.span ℝ (range (fun i : I => (u i.val).val)) ≤ LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have xi : i.val ∈ indices x := by simp [indices,i.property]
      rw [eq] at xi
      have yi : dot (u i.val).val y.val=h i.val := (Finset.mem_filter.mp xi).2
      change F (u i.val).val=0
      rw [normalLinear_apply]
      have flip (v z : Point n) : dot v z=dot z v := by simp only [dot,mul_comm]
      rw [flip,←normalLinear_apply,map_sub,normalLinear_apply,normalLinear_apply,i.property,yi,sub_self]
    rw [active_normals_span u h x.val x.property] at bound
    have z (i : Fin n) := bound (show Pi.single i 1 ∈ (⊤ : Submodule ℝ (Point n)) from trivial)
    apply Subtype.ext; funext i
    have zz : F (Pi.single i 1)=0 := z i
    simpa [F,normalLinear_apply,dot,Pi.single_apply,mul_ite,Pi.sub_apply,sub_eq_zero] using zz
  letI : Finite A := Finite.of_injective indices inject
  exact Set.toFinite A

/-- A common simple fan described by an actual finite list of vertices. Its
source is a compact half-space body, and the list covers the whole body. -/
structure HalfspaceVertexData {n : ℕ} {ι : Type*} [Fintype ι] (u : ι → Dir n) (h : ι → ℝ) where
  last : ℕ
  vertex : Fin (last+1) → Point n
  description : (fanVertexHull vertex : Set (Point n)) = halfspaceRegion u h
  feasible : ∀ v i, dot (u i).val (vertex v) ≤ h i
  onFacet : ∀ i, ∃ v, dot (u i).val (vertex v)=h i
  bases : ∀ v, Basis {i // dot (u i).val (vertex v)=h i} ℝ (Point n)
  rays : ∀ v i, bases v i=(u i.val).val

/-- From a compact nonempty half-space intersection with independent incident
normals, construct the vertex list and all the data for cone interpolation.
Each supplied inequality must touch the body somewhere. -/
theorem halfspace_vertices_exist {n : ℕ} {ι : Type*} [Fintype ι] (u : ι → Dir n) (h : ι → ℝ)
    (compact : IsCompact (halfspaceRegion u h)) (inh : (halfspaceRegion u h).Nonempty)
    (touch : ∀ i, ∃ x ∈ halfspaceRegion u h, dot (u i).val x=h i)
    (indep : ∀ x ∈ (halfspaceRegion u h).extremePoints ℝ,
      LinearIndependent ℝ (fun i : {i // dot (u i).val x=h i} => (u i.val).val)) :
    Nonempty (HalfspaceVertexData u h) := by
  classical
  let A := (halfspaceRegion u h).extremePoints ℝ
  letI : Fintype A := (finite_halfspace_extremes u h).fintype
  have nh : A.Nonempty := compact.extremePoints_nonempty inh
  letI : Nonempty A := nh.to_subtype
  let r := Fintype.card A-1
  have card : Fintype.card A=r+1 := by dsimp [r]; have hp := Fintype.card_pos (α := A); omega
  let perm : A ≃ Fin (r+1) := Fintype.equivFinOfCardEq card
  let p (j : Fin (r+1)) : Point n := (perm.symm j).val
  have extrem (j) : p j ∈ A := (perm.symm j).property
  have image : range p=A := by
    ext x; constructor
    · rintro ⟨j,rfl⟩; exact extrem j
    · intro hx; exact ⟨perm ⟨x,hx⟩,by simp [p]⟩
  have convex : Convex ℝ (halfspaceRegion u h) := by
    change Convex ℝ {x | ∀ i, dot (u i).val x ≤ h i}
    rw [Set.setOf_forall]
    apply convex_iInter
    intro i
    simpa only [←normalLinear_apply] using convex_halfSpace_le (normalLinear (u i).val).isLinear (h i)
  have desc : (fanVertexHull p : Set (Point n))=halfspaceRegion u h := by
    change convexHull ℝ (range p)=_
    rw [image]
    have hull : IsCompact (convexHull ℝ A) := (finite_halfspace_extremes u h).isCompact_convexHull
    exact hull.isClosed.closure_eq.symm.trans (closure_convexHull_extremePoints compact convex)
  let basis (j) := Basis.mk (indep (p j) (extrem j)) (active_normals_span u h (p j) (extrem j)).ge
  refine ⟨⟨r,p,desc,fun j => (extrem j).1,?_,basis,fun j i => Basis.mk_apply ..⟩⟩
  intro i
  obtain ⟨x,hx,hit⟩ := touch i
  obtain ⟨v,_,maximal⟩ := Finset.exists_max_image Finset.univ (fun j => dot (u i).val (p j)) Finset.univ_nonempty
  have top : dot (u i).val x ≤ dot (u i).val (p v) := by
    rw [←desc] at hx
    apply (normalLinear_apply (u i).val x).symm.trans_le
    apply convexHull_min (s := range p) (t := {z | normalLinear (u i).val z ≤ dot (u i).val (p v)}) _
      (convex_halfSpace_le (normalLinear _).isLinear _) hx
    rintro _ ⟨j,rfl⟩
    exact (normalLinear_apply ..).trans_le (maximal j (Finset.mem_univ _))
  exact ⟨v,le_antisymm ((extrem v).1 i) (hit ▸ top)⟩

def commonFacetData4_from_halfspaces {d : ℕ} (u : Fin d → Dir 4) (h : Fin d → ℝ)
    (V : HalfspaceVertexData u h) (P : BodyTuple4) (T : Body 4)
    (first : FaceGeometry4 P.1 P.2.1 T u (bodyOnFan u V.vertex h))
    (second : FaceGeometry4 P.2.1 T T u (bodyOnFan u V.vertex h))
    (K : bodyOnFan u V.vertex h P.2.2.1) (L : bodyOnFan u V.vertex h P.2.2.2) :
    CommonFacetData4 P T :=
  commonFacetData4_of_vertices u V.vertex h V.feasible V.onFacet V.bases V.rays
    (facet_cover_of_descriptions u V.vertex h V.description V.bases V.rays) P T first second K L

end AFEquality
