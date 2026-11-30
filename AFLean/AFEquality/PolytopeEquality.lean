import AFEquality.EuclideanEquality
import AFEquality.FacetDirections4

open MeasureTheory Set
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

private theorem dot_flip {n : ℕ} (x y : Point n) : dot x y=dot y x := by simp only [dot,mul_comm]

theorem full_facet_unique_normal {n : ℕ} (X : Body (n+1)) (w u : Dir (n+1))
    (full : (interior (chartBody (euclideanFacetFrame w).projection (exposedFaceBody w X) : Set (Point n))).Nonempty)
    (fixed : ∀ x ∈ exposedFaceBody w X, dot u.val x=supportFn X u) (pos : 0 < dot w.val u.val) : u=w := by
  let P := (euclideanFacetFrame w).projection
  let F : Point n →L[ℝ] ℝ := (normalLinear u.val).toContinuousLinearMap.comp (euclideanFacetFrame w).lift
  have coord (x : Point (n+1)) : F (P x)=dot u.val x-dot w.val x*dot u.val w.val := by
    change normalLinear u.val ((euclideanFacetFrame w).lift ((euclideanFacetFrame w).projection x))=_
    rw [(euclideanFacetFrame w).reconstruct,map_sub,map_smul,smul_eq_mul,normalLinear_apply,normalLinear_apply]
  let A := chartBody P (exposedFaceBody w X)
  have same (y : Point n) (hy : y ∈ A) : F y=supportFn X u-supportFn X w*dot u.val w.val := by
    obtain ⟨x,hx,rfl⟩ := hy
    rw [coord,fixed x hx,((mem_exposedFaceBody ..).mp hx).2]
  obtain ⟨p,hp⟩ := full
  have localMax : IsLocalMax F p := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hp] with y hy
    exact (same y hy).trans_le (same p (interior_subset hp)).symm.le
  have zero := localMax.hasFDerivAt_eq_zero F.hasFDerivAt
  have dual (x : Point (n+1)) : dot u.val x=dot w.val x*dot u.val w.val := by
    have hz : F (P x)=0 := by rw [zero]; rfl
    exact sub_eq_zero.mp ((coord x).symm.trans hz)
  have self := dual u.val
  rw [u.property,dot_flip u.val w.val] at self
  have one : dot w.val u.val=1 := by nlinarith only [self,pos,sq_nonneg (dot w.val u.val-1)]
  apply Subtype.ext
  funext i
  have value := dual (Pi.single i 1)
  rw [dot_flip u.val w.val,one,mul_one] at value
  simpa [dot,Pi.single_apply,mul_ite] using value

theorem covers_facet_normals {n m d : ℕ} {u : Fin d → Dir (n+1)} {k : Fin d → ℝ}
    (V : HalfspaceVertexData u k) (H : Fin m → Body (n+1)) (Y Z : Body (n+1))
    (gh : ∀ i, bodyOnFan u V.vertex k (H i)) (gy : bodyOnFan u V.vertex k Y) (gz : bodyOnFan u V.vertex k Z)
    (w : Dir (n+1)) (full : (interior (chartBody (euclideanFacetFrame w).projection
      (exposedFaceBody w ((∑ i,H i)+(Y+Z))) : Set (Point n))).Nonempty) : w ∈ range u := by
  classical
  obtain ⟨v,c,nc,sum,active⟩ := facet_cover_of_descriptions u V.vertex k V.description V.bases V.rays w
  have cone : facetCone u V.vertex k v w c := ⟨nc,sum,active⟩
  let compatible (X : Body (n+1)) := supportFn X w=∑ i,c i*supportFn X (u i)
  have plus {A B : Body (n+1)} (a : compatible A) (b : compatible B) : compatible (A+B) := by
    dsimp only [compatible] at *
    simp only [support_add_body,mul_add,Finset.sum_add_distrib,a,b]
  have total (s : Finset (Fin m)) : compatible ((∑ i ∈ s,H i)+(Y+Z)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty,zero_add] using plus (support_in_cone V gy cone) (support_in_cone V gz cone)
    | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi,add_assoc] using plus (support_in_cone V (gh i) cone) ih
  have pair : (∑ i, c i*dot (u i).val w.val)=1 := by rw [←combineNormals,sum,w.property]
  have existsPos : ∃ i, 0 < c i*dot (u i).val w.val := by
    by_contra! no
    have le := Finset.sum_nonpos (s := Finset.univ) (fun i _ => no i)
    linarith only [pair,le]
  obtain ⟨i,hi⟩ := existsPos
  have angle := pos_of_mul_pos_right hi (nc i)
  have ci := pos_of_mul_pos_left hi angle.le
  exact ⟨i,full_facet_unique_normal _ w (u i) full
    (component_tight _ nc sum (total Finset.univ) ci) (angle.trans_eq (dot_flip _ _))⟩

/-- Classical polytope mixed-area formula expressed solely in terms of
convex hulls of finite sets, their exposed faces, and orthogonal charts. -/
def PolytopeFaceSum (m : ℕ) : Prop :=
  ∀ (H : Fin m → Body (m+3)) (X Y Z : Body (m+3)), (∀ j, FiniteHull (H j)) → FiniteHull Y → FiniteHull Z →
    ∀ (d : ℕ) (u : Fin d → Dir (m+3)), Function.Injective u →
    (∀ w, (interior (chartBody (euclideanFacetFrame w).projection
      (exposedFaceBody w ((∑ j,H j)+(Y+Z))) : Set (Point (m+2)))).Nonempty → w ∈ range u) →
    mixedQ (Fin.cons Z H) X Y = ∑ i, supportFn X (u i) *
      (mixedQ (fun j => chartBody (euclideanFacetFrame (u i)).projection (exposedFaceBody (u i) (H j)))
        (chartBody (euclideanFacetFrame (u i)).projection (exposedFaceBody (u i) Y))
        (chartBody (euclideanFacetFrame (u i)).projection (exposedFaceBody (u i) Z))/(m+3:ℝ))

theorem fan_face_sum_of_polytopes {m : ℕ} (face : PolytopeFaceSum m) : FanFaceSum m := by
  intro d u k V H gh X Y Z gy gz
  have finite {Q : Body (m+3)} (g : bodyOnFan u V.vertex k Q) : FiniteHull Q := by
    obtain ⟨p,_,rfl,_,_⟩ := g
    exact ⟨range p,finite_range _,rfl⟩
  exact face H X Y Z (fun j => finite (gh j)) (finite gy) (finite gz) d u (facet_rays_injective V)
    (covers_facet_normals V H Y Z gh gy gz)

/-- The positive-mixed-volume formulation for independently located full
references and a specified actual representing measure, in every n≥3. -/
theorem loritz_of_classical_formulas {m : ℕ} (C : Fin (m+1) → Body (m+3)) (K L B : Body (m+3))
    (μ : Measure (Dir (m+3))) (ball : isUnitBall B) (rep : representsArea C B μ)
    (full : ∀ i, (interior (C i : Set (Point (m+3)))).Nonempty)
    (area : ∀ G : Fin (m+1) → Body (m+3), areaFamily G) (af : ∀ G : Fin (m+1) → Body (m+3), OrdinaryAF G)
    (areaL : ∀ G : Fin m → Body (m+2), areaFamily G) (afL : ∀ G : Fin m → Body (m+2), OrdinaryAF G)
    (face : PolytopeFaceSum m) (vol : PositiveDiagonal (m+1)) (volL : PositiveDiagonal m)
    (dom : ∀ Z, measureSupport (area C Z).choose ⊆ measureSupport (area C B).choose)
    (pos : 0 < mixedQ C K L) :
    mixedQ C K L^2=mixedQ C K K*mixedQ C L L ↔ ∃ (a : ℝ) (v : Point (m+3)), 0 < a ∧ fits K L μ a v := by
  rw [representsArea_unique ball rep (area C B).choose_spec]
  exact loritz_ball_support C K L B ball full area af areaL afL (fan_face_sum_of_polytopes face) vol volL dom pos

end AFEquality
