import AFEquality.VirtualMoment
import Mathlib.Analysis.Convex.Topology

open Set Filter
open scoped BigOperators Pointwise

noncomputable section
namespace AFEquality

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]

/-- Convex hull of a finite nonempty vertex family. -/
def fanVertexHull (p : κ → Point n) : Body n where
  carrier := convexHull ℝ (range p)
  convex' := convex_convexHull _ _
  isCompact' := (finite_range p).isCompact_convexHull
  nonempty' := (range_nonempty p).mono (subset_convexHull ℝ _)

private def evalNormal (u : Point n) : Point n →ₗ[ℝ] ℝ :=
  ∑ i : Fin n, u i • LinearMap.proj i

private theorem evalNormal_eq (u x : Point n) : evalNormal u x = dot u x := by
  simp [evalNormal,dot,LinearMap.sum_apply,smul_eq_mul]

private theorem dotSwap (x y : Point n) : dot x y = dot y x := by
  simp only [dot,mul_comm]

private theorem at_vertex (p : κ → Point n) (v : κ) (u : Dir n)
    (maximizes : ∀ k, dot u.val (p k) ≤ dot u.val (p v)) :
    supportFn (fanVertexHull p) u = dot u.val (p v) := by
  apply le_antisymm
  · apply csSup_le ((fanVertexHull p).nonempty.image _)
    rintro _ ⟨x,hx,rfl⟩
    have inc : convexHull ℝ (range p) ⊆ {y | evalNormal u.val y ≤ dot u.val (p v)} := by
      apply convexHull_min _ (convex_halfSpace_le (evalNormal u.val).isLinear _)
      rintro _ ⟨k,rfl⟩
      exact (evalNormal_eq ..).trans_le (maximizes k)
    exact (evalNormal_eq ..).symm.trans_le (inc hx)
  · rw [dotSwap]
    exact point_le_support _ _ (subset_convexHull ℝ _ (mem_range_self v)) _

theorem combineNormals (u : ι → Dir n) (c : ι → ℝ) (x : Point n) :
    dot (∑ i, c i • (u i).val) x = ∑ i, c i * dot (u i).val x := by
  rw [dotSwap,←evalNormal_eq,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,evalNormal_eq,dotSwap]

theorem cone_support (u : ι → Dir n) (P : κ → Point n) (H : ι → ℝ)
    (upper : ∀ k i, dot (u i).val (P k) ≤ H i)
    (w : Dir n) (v : κ) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hw : ∑ i, c i • (u i).val = w.val)
    (touch : ∀ i, 0 < c i → dot (u i).val (P v) = H i) :
    supportFn (fanVertexHull P) w = ∑ i, c i * H i := by
  have atv : dot w.val (P v) = ∑ i, c i * H i := by
    rw [←hw,combineNormals]; apply Finset.sum_congr rfl; intro i _
    rcases eq_or_lt_of_le (hc i) with h|h
    · simp [←h]
    · rw [touch i h]
  apply (at_vertex P v w ?_).trans atv
  intro k
  rw [atv,←hw,combineNormals]; apply Finset.sum_le_sum
  exact fun i _ => mul_le_mul_of_nonneg_left (upper k i) (hc i)

/-- A cone certificate expresses a unit direction in the cone of the normals
incident to one vertex of the input polytope. -/
def facetCone (u : ι → Dir n) (p : κ → Point n) (h : ι → ℝ)
    (v : κ) (w : Dir n) (c : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ c i) ∧ (∑ i, c i • (u i).val = w.val) ∧
    ∀ i, 0 < c i → dot (u i).val (p v) = h i

omit [Fintype ι] [Fintype κ] [Nonempty κ] in
private theorem displace_vertices (u : ι → Dir n) (p : κ → Point n) (h a : ι → ℝ)
    (bases : ∀ v, Basis {i // dot (u i).val (p v) = h i} ℝ (Point n))
    (basisRay : ∀ v i, bases v i = (u i.val).val) :
    ∃ d : κ → Point n, ∀ v i, dot (u i).val (p v) = h i → dot (u i).val (d v) = a i := by
  classical
  let F (v : κ) : Point n →ₗ[ℝ] ℝ := (bases v).constr ℝ (fun i => a i.val)
  let d (v : κ) : Point n := fun j => F v (Pi.single j 1)
  have repr' (v) (x : Point n) : dot x (d v) = F v x := by
    have e : ∑ j : Fin n, x j • (Pi.single j 1 : Point n) = x := by
      ext j; simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
    conv_rhs => rw [←e]
    simp [dot,d,map_sum,map_smul,smul_eq_mul]
  refine ⟨d,?_⟩
  intro v i hi
  rw [repr',←basisRay v ⟨i,hi⟩]
  exact (bases v).constr_basis ℝ _ _

/-- A finite vertex family supports the array k on the original cones.
Coincident labels allow polytopes with a coarser normal fan. -/
def compatibleFanHeights (u : ι → Dir n) (p : κ → Point n) (h k : ι → ℝ) : Prop :=
  ∃ P : κ → Point n, (∀ v i, dot (u i).val (P v) ≤ k i) ∧
    ∀ v i, dot (u i).val (p v)=h i → dot (u i).val (P v)=k i

omit [Nonempty κ] in
/-- Any array is a difference of two *compatible* actual polytope height arrays. -/
theorem fan_difference_of_compatible_heights (u : ι → Dir n) (p : κ → Point n) (h a : ι → ℝ)
    (feasible : ∀ v i, dot (u i).val (p v) ≤ h i)
    (bases : ∀ v, Basis {i // dot (u i).val (p v) = h i} ℝ (Point n))
    (basisRay : ∀ v i, bases v i = (u i.val).val) :
    ∃ b b' : ι → ℝ, a=b-b' ∧ compatibleFanHeights u p h b ∧ compatibleFanHeights u p h b' := by
  classical
  obtain ⟨d,delta⟩ := displace_vertices u p h a bases basisRay
  have eventual : ∀ v i, ∀ᶠ s : ℝ in atTop,
      s*dot (u i).val (p v) + dot (u i).val (d v) ≤ s*h i+a i := by
    intro v i
    rcases (feasible v i).lt_or_eq with lt|eq
    · filter_upwards [eventually_ge_atTop ((dot (u i).val (d v)-a i)/(h i-dot (u i).val (p v)))] with s hs
      have := (div_le_iff₀ (sub_pos.mpr lt)).mp hs
      linarith
    · filter_upwards with s
      rw [eq,delta v i eq]
  have finite := eventually_all.mpr (fun v => eventually_all.mpr (eventual v))
  obtain ⟨s,hs,allIneq⟩ := ((eventually_ge_atTop (0:ℝ)).and finite).exists
  let P (v : κ) := s • p v + d v
  let Q (v : κ) := s • p v
  have eP (v i) : dot (u i).val (P v) = s * dot (u i).val (p v) + dot (u i).val (d v) := by
    simp only [P,←evalNormal_eq,map_add,map_smul,smul_eq_mul]
  have eQ (v i) : dot (u i).val (Q v) = s * dot (u i).val (p v) := by
    simp only [Q,←evalNormal_eq,map_smul,smul_eq_mul]
  refine ⟨fun i => s*h i+a i,fun i => s*h i,?_,⟨P,?_,?_⟩,⟨Q,?_,?_⟩⟩
  · funext i; change a i = s*h i+a i-s*h i; ring
  · exact fun v i => (eP v i).trans_le (allIneq v i)
  · intro v i hit; rw [eP,delta v i hit,hit]
  · exact fun v i => (eQ v i).trans_le (mul_le_mul_of_nonneg_left (feasible v i) hs)
  · intro v i hit; rw [eQ,hit]

private theorem realize_array (u : ι → Dir n) (p : κ → Point n) (h a : ι → ℝ)
    (feasible : ∀ v i, dot (u i).val (p v) ≤ h i)
    (bases : ∀ v, Basis {i // dot (u i).val (p v) = h i} ℝ (Point n))
    (basisRay : ∀ v i, bases v i = (u i.val).val) :
    ∃ X Y : Body n, ∀ v w c, facetCone u p h v w c →
      supportFn X w - supportFn Y w = ∑ i, c i * a i := by
  obtain ⟨b,b',eq,⟨P,ub,hP⟩,⟨Q,ub',hQ⟩⟩ := fan_difference_of_compatible_heights u p h a
    feasible bases basisRay
  refine ⟨fanVertexHull P,fanVertexHull Q,?_⟩
  intro v w c cone
  obtain ⟨hc,hw,hit⟩ := cone
  rw [cone_support u P b ub w v c hc hw (fun i hi => hP v i (hit i hi)),
    cone_support u Q b' ub' w v c hc hw (fun i hi => hQ v i (hit i hi)),eq,
    ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _; simp [mul_sub]

/-- Linear realization of all facet data by genuine virtual polytope supports.
Simplicity is given by the incident normal bases and completeness by a cone
certificate for each direction. The interpolation formula holds for *every*
certificate, including directions on intersections of adjacent cones. -/
theorem fan_support_realization (u : ι → Dir n) (p : κ → Point n) (h : ι → ℝ)
    (feasible : ∀ v i, dot (u i).val (p v) ≤ h i)
    (onFacet : ∀ i, ∃ v, dot (u i).val (p v) = h i)
    (bases : ∀ v, Basis {i // dot (u i).val (p v) = h i} ℝ (Point n))
    (basisRay : ∀ v i, bases v i = (u i.val).val)
    (cover : ∀ w, ∃ v c, facetCone u p h v w c) :
    ∃ E : (ι → ℝ) →ₗ[ℝ] supportDifferences n,
      (∀ a i, (E a).val (u i) = a i) ∧
      ∀ a v w c, facetCone u p h v w c → (E a).val w = ∑ i, c i*a i := by
  classical
  choose owner coeff cert using cover
  let F (a : ι → ℝ) (w : Dir n) := ∑ i, coeff w i * a i
  have mem (a) : ∃ X Y : Body n, F a = supportFn X - supportFn Y ∧
      ∀ v w c, facetCone u p h v w c → supportFn X w-supportFn Y w = ∑ i, c i*a i := by
    obtain ⟨X,Y,realize⟩ := realize_array u p h a feasible bases basisRay
    exact ⟨X,Y,funext (fun w => (realize _ _ _ (cert w)).symm),realize⟩
  let E : (ι → ℝ) →ₗ[ℝ] supportDifferences n :=
    { toFun := fun a => ⟨F a,by obtain ⟨X,Y,eq,_⟩ := mem a; exact ⟨X,Y,eq⟩⟩
      map_add' := by intro a b; apply Subtype.ext; funext w
                     simp [F,Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := by intro c a; apply Subtype.ext; funext w
                      change ∑ i, coeff w i*(c*a i) = c*∑ i, coeff w i*a i
                      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring }
  have onCone (a v w c) (cw : facetCone u p h v w c) : (E a).val w = ∑ i, c i*a i := by
    obtain ⟨X,Y,eq,hxy⟩ := mem a
    exact (congrFun eq w).trans (hxy _ _ _ cw)
  refine ⟨E,?_,onCone⟩
  intro a i
  obtain ⟨v,touch⟩ := onFacet i
  let c : ι → ℝ := Pi.single i 1
  have ray : facetCone u p h v (u i) c := by
    refine ⟨fun j => by simp [c,Pi.single_apply]; split <;> norm_num,?_,?_⟩
    · simp [c,Pi.single_apply,ite_smul]
    · intro j hj
      by_cases e : j=i
      · simpa [e] using touch
      · simp [c,Pi.single_apply,e] at hj
  simpa [c,Pi.single_apply,ite_mul] using onCone a v (u i) c ray

/-- The same interpolation map recovers all polytopes carried by the fan,
including a polytope with coarser cones. Different vertex labels may coincide.
It also recovers actual translations on the whole sphere. -/
theorem fan_realizes_compatible_bodies (u : ι → Dir n) (p : κ → Point n) (h : ι → ℝ)
    (feasible : ∀ v i, dot (u i).val (p v) ≤ h i)
    (onFacet : ∀ i, ∃ v, dot (u i).val (p v) = h i)
    (bases : ∀ v, Basis {i // dot (u i).val (p v) = h i} ℝ (Point n))
    (basisRay : ∀ v i, bases v i = (u i.val).val)
    (cover : ∀ w, ∃ v c, facetCone u p h v w c) :
    ∃ E : (ι → ℝ) →ₗ[ℝ] supportDifferences n,
      (∀ a i, (E a).val (u i) = a i) ∧
      (∀ b : Point n, E (fun i => dot (u i).val b) = supportDifferences.ofBody (pointBody b)) ∧
      (∀ (P : κ → Point n) (k : ι → ℝ), (∀ v i, dot (u i).val (P v) ≤ k i) →
        (∀ v i, dot (u i).val (p v) = h i → dot (u i).val (P v) = k i) →
        E k = supportDifferences.ofBody (fanVertexHull P)) ∧
      ∀ a v w c, facetCone u p h v w c → (E a).val w = ∑ i, c i*a i := by
  obtain ⟨E,ray,interp⟩ := fan_support_realization u p h feasible onFacet bases basisRay cover
  refine ⟨E,ray,?_,?_,interp⟩
  · intro b
    apply Subtype.ext; funext w
    obtain ⟨v,c,hc⟩ := cover w
    change (E _).val w = supportFn (pointBody b) w
    rw [interp _ _ _ _ hc,←combineNormals,hc.2.1,point_support,dotSwap]
  · intro P k upper touch
    apply Subtype.ext; funext w
    obtain ⟨v,c,hc⟩ := cover w
    change (E k).val w = supportFn (fanVertexHull P) w
    rw [interp _ _ _ _ hc]
    exact (cone_support u P k upper w v c hc.1 hc.2.1
      (fun i hi => touch v i (hc.2.2 i hi))).symm

/-- Bodies specified by actual finite vertex families, with incidence inherited
from a fixed fan. Repeated labels permit a coarser normal fan. -/
def bodyOnFan (u : ι → Dir n) (p : κ → Point n) (h : ι → ℝ) (X : Body n) : Prop :=
  ∃ (P : κ → Point n) (k : ι → ℝ), X=fanVertexHull P ∧
    (∀ v i, dot (u i).val (P v) ≤ k i) ∧
    ∀ v i, dot (u i).val (p v)=h i → dot (u i).val (P v)=k i

/-- Construct the body generators, their common interpolation and the span
hypothesis needed to polarize one classical face formula. -/
theorem fan_body_generators (u : ι → Dir n) (p : κ → Point n) (h : ι → ℝ)
    (feasible : ∀ v i, dot (u i).val (p v) ≤ h i)
    (onFacet : ∀ i, ∃ v, dot (u i).val (p v) = h i)
    (bases : ∀ v, Basis {i // dot (u i).val (p v) = h i} ℝ (Point n))
    (basisRay : ∀ v i, bases v i = (u i.val).val)
    (cover : ∀ w, ∃ v c, facetCone u p h v w c) :
    ∃ E : (ι → ℝ) →ₗ[ℝ] supportDifferences n,
      (∀ a i, (E a).val (u i)=a i) ∧
      (∀ X, bodyOnFan u p h X → E (fun i => supportFn X (u i)) = supportDifferences.ofBody X) ∧
      ∀ x, ∃ a b, x=a-b ∧ (∃ X, bodyOnFan u p h X ∧ E a=supportDifferences.ofBody X) ∧
        (∃ Y, bodyOnFan u p h Y ∧ E b=supportDifferences.ofBody Y) := by
  obtain ⟨E,ray,_,compatible,_⟩ :=
    fan_realizes_compatible_bodies u p h feasible onFacet bases basisRay cover
  have lift (b) (hb : compatibleFanHeights u p h b) :
      ∃ X, bodyOnFan u p h X ∧ E b=supportDifferences.ofBody X := by
    obtain ⟨P,bound,touch⟩ := hb
    exact ⟨fanVertexHull P,⟨P,b,rfl,bound,touch⟩,compatible P b bound touch⟩
  refine ⟨E,ray,?_,?_⟩
  · rintro _ ⟨P,k,rfl,bound,touch⟩
    have eq := compatible P k bound touch
    have vals : (fun i => supportFn (fanVertexHull P) (u i))=k := by
      funext i
      exact (congrArg (fun z : supportDifferences n => z.val (u i)) eq).symm.trans (ray _ i)
    rw [vals,eq]
  · intro x
    obtain ⟨a,b,eq,ha,hb⟩ := fan_difference_of_compatible_heights u p h x feasible bases basisRay
    exact ⟨a,b,eq,lift _ ha,lift _ hb⟩

end AFEquality
