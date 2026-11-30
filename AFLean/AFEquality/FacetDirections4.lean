import AFEquality.IrredundantFacets

open MeasureTheory Set
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

private theorem flip {n : ℕ} (a b : Point n) : dot a b=dot b a := by simp only [dot,mul_comm]

theorem facet_rays_injective {n d : ℕ} {u : Fin d → Dir n} {h : Fin d → ℝ} (V : HalfspaceVertexData u h) :
    Function.Injective u := by
  intro i j eq
  obtain ⟨v,hit⟩ := V.onFacet i
  have heights : h i=h j := (reference_fan_heights V i).symm.trans (eq ▸ reference_fan_heights V j)
  have hit' : dot (u j).val (V.vertex v)=h j := eq ▸ hit.trans heights
  have bj := (V.rays v ⟨i,hit⟩).trans ((congrArg Subtype.val eq).trans (V.rays v ⟨j,hit'⟩).symm)
  exact congrArg Subtype.val ((V.bases v).injective bj)

theorem support_in_cone {n d : ℕ} {u : Fin d → Dir n} {k : Fin d → ℝ} (V : HalfspaceVertexData u k)
    {X : Body n} (good : bodyOnFan u V.vertex k X) {v w c} (cone : facetCone u V.vertex k v w c) :
    supportFn X w=∑ i, c i*supportFn X (u i) := by
  obtain ⟨P,a,rfl,upper,tight⟩ := good
  have ht (i) : supportFn (fanVertexHull P) (u i)=a i := by
    obtain ⟨j,hj⟩ := V.onFacet i
    let coeff : Fin d → ℝ := Pi.single i 1
    have cone1 : ∑ z : Fin d, coeff z • (u z).val=(u i).val := by
      classical simp [coeff,Pi.single_apply,ite_smul]
    rw [cone_support u P a upper (u i) j coeff (fun z => by classical simp [coeff,Pi.single_apply,apply_ite]) cone1]
    · classical simp [coeff,Pi.single_apply,ite_mul]
    · intro z hit
      by_cases e : z=i
      · simpa [e] using tight j i hj
      · simp [coeff,Pi.single_apply,e,Ne.symm e] at hit
  simpa only [ht] using cone_support u P a upper w v c cone.1 cone.2.1 (fun i h => tight v i (cone.2.2 i h))

theorem component_tight {n d : ℕ} {u : Fin d → Dir n} (X : Body n) {w : Dir n} {c : Fin d → ℝ}
    (nonneg : ∀ i, 0 ≤ c i) (sum : ∑ i, c i • (u i).val=w.val)
    (hw : supportFn X w=∑ i, c i*supportFn X (u i)) {i} (pi : 0 < c i) :
    ∀ x ∈ exposedFaceBody w X, dot (u i).val x = supportFn X (u i) := by
  intro x hx
  obtain ⟨mem,eq⟩ := (mem_exposedFaceBody ..).mp hx
  have le (j) : dot (u j).val x ≤ supportFn X (u j) := (flip ..).trans_le (point_le_support _ _ mem _)
  rw [←sum,combineNormals,hw] at eq
  have z : ∑ j, c j*(supportFn X (u j)-dot (u j).val x)=0 := by simp only [mul_sub,Finset.sum_sub_distrib,eq,sub_self]
  have each := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (nonneg j) (sub_nonneg.mpr (le j)))).mp z i (Finset.mem_univ _)
  exact ((sub_eq_zero.mp ((mul_eq_zero.mp each).resolve_left pi.ne'))).symm

/-- A second normal constant on an exposed face of full dimension in the
supporting hyperplane, and positively aligned with its normal, must coincide
with it. The projected affine functional is constant on an open set. -/
theorem full_facet_unique_positive_normal4 (X : Body 4) (w u : Dir 4)
    (full : (interior (chartBody (facetProjection4 w) (exposedFaceBody w X) : Set (Point 3))).Nonempty)
    (fixed : ∀ x ∈ exposedFaceBody w X, dot u.val x=supportFn X u) (pos : 0 < dot w.val u.val) : u=w := by
  let F : Point 3 →L[ℝ] ℝ := (pointFunctional u.val).comp (facetLift4 w)
  have coord (x : Point 4) : F (facetProjection4 w x)=dot x u.val-dot w.val x*dot w.val u.val := by
    change pointFunctional u.val (facetLift4 w (facetProjection4 w x))=_
    rw [facetLift_projection4,map_sub,map_smul,smul_eq_mul,pointFunctional_apply,pointFunctional_apply]
  let A := chartBody (facetProjection4 w) (exposedFaceBody w X)
  have same (y : Point 3) (hy : y ∈ A) :
      F y=supportFn X u-supportFn X w*dot w.val u.val := by
    obtain ⟨x,hx,rfl⟩ := hy
    rw [coord,flip x u.val,fixed x hx,((mem_exposedFaceBody ..).mp hx).2]
  obtain ⟨p,hp⟩ := full
  have atp : F p=supportFn X u-supportFn X w*dot w.val u.val := same p (interior_subset hp)
  have localMax : IsLocalMax F p := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hp] with y hy
    exact (same y hy).trans_le atp.symm.le
  have zero := localMax.hasFDerivAt_eq_zero F.hasFDerivAt
  have dual (x : Point 4) : dot x u.val=dot w.val x*dot w.val u.val := by
    have hz : F (facetProjection4 w x)=0 := by rw [zero]; rfl
    exact sub_eq_zero.mp ((coord x).symm.trans hz)
  have self := dual u.val
  rw [u.property] at self
  have one : dot w.val u.val=1 := by nlinarith only [self,pos,sq_nonneg (dot w.val u.val-1)]
  apply Subtype.ext
  funext i
  have value := dual (Pi.single i 1)
  rw [one,mul_one] at value
  simpa [dot,Pi.single_apply,ite_mul,mul_ite] using value

/-- The list contains every normal where the sum of the three input
polytopes has a three-dimensional exposed face, including a flat sum. -/
theorem covers_facet_normals4 {d : ℕ} {u : Fin d → Dir 4} {k : Fin d → ℝ} (V : HalfspaceVertexData u k)
    (H Y Z : Body 4) (gh : bodyOnFan u V.vertex k H) (gy : bodyOnFan u V.vertex k Y)
    (gz : bodyOnFan u V.vertex k Z) (w : Dir 4)
    (full : (interior (chartBody (facetProjection4 w) (exposedFaceBody w (H+Y+Z)) : Set (Point 3))).Nonempty) :
    w ∈ range u := by
  obtain ⟨v,c,nc,sum,active⟩ := facet_cover_of_descriptions u V.vertex k V.description V.bases V.rays w
  have cone : facetCone u V.vertex k v w c := ⟨nc,sum,active⟩
  have whole : supportFn (H+Y+Z) w=∑ i, c i*supportFn (H+Y+Z) (u i) := by
    simp only [support_add_body,mul_add,Finset.sum_add_distrib]
    rw [support_in_cone V gh cone,support_in_cone V gy cone,support_in_cone V gz cone]
  have pair : (∑ i, c i*dot (u i).val w.val)=1 := by rw [←combineNormals,sum,w.property]
  have existsPos : ∃ i, 0 < c i*dot (u i).val w.val := by
    by_contra! no
    have le := Finset.sum_nonpos (s := Finset.univ) (fun i _ => no i)
    linarith only [pair,le]
  obtain ⟨i,hi⟩ := existsPos
  have angle := pos_of_mul_pos_right hi (nc i)
  have ci := pos_of_mul_pos_left hi angle.le
  refine ⟨i,full_facet_unique_positive_normal4 _ w (u i) full
    (component_tight _ nc sum whole ci) (angle.trans_eq (flip _ _))⟩

/-- The standard finite face-sum formula, stated entirely on convex hulls
of finite point sets. Any injective list containing every full face normal of
the Minkowski sum may be used. X is an arbitrary compact convex body. -/
def PolytopeFaceSum4 : Prop :=
  ∀ (H X Y Z : Body 4), FiniteHull H → FiniteHull Y → FiniteHull Z →
    ∀ (d : ℕ) (u : Fin d → Dir 4), Function.Injective u →
    (∀ w, (interior (chartBody (facetProjection4 w) (exposedFaceBody w (H+Y+Z)) : Set (Point 3))).Nonempty → w ∈ range u) →
    mixedQ (m := 2) ![Z,H] X Y = ∑ i, supportFn X (u i) *
      (mixedQ (m := 1) (fun _ => chartBody (facetProjection4 (u i)) (exposedFaceBody (u i) H))
        (chartBody (facetProjection4 (u i)) (exposedFaceBody (u i) Y))
        (chartBody (facetProjection4 (u i)) (exposedFaceBody (u i) Z))/4)

theorem classicalFaces4_of_polytope_formula (area : ∀ H : Fin 1 → Body 3, areaFamily H)
    (af : ∀ (H : Fin 1 → Body 3) X Y, mixedQ H X X*mixedQ H Y Y ≤ (mixedQ H X Y)^2)
    (face : PolytopeFaceSum4) : ClassicalFaces4 := by
  refine ⟨area,af,?_⟩
  intro d u k V H X Y Z gh gy gz
  have finite {Q : Body 4} (g : bodyOnFan u V.vertex k Q) : FiniteHull Q := by
    obtain ⟨p,_,rfl,_,_⟩ := g
    exact ⟨range p,finite_range _,rfl⟩
  exact face H X Y Z (finite gh) (finite gy) (finite gz) d u (facet_rays_injective V)
    (covers_facet_normals4 V H Y Z gh gy gz)

theorem loritz4_of_AF_area_and_face_sum (C D K L : Body 4) (af4 : ∀ A G, ordinaryAF4 A G)
    (af3 : ∀ (H : Fin 1 → Body 3) X Y, mixedQ H X X*mixedQ H Y Y ≤ (mixedQ H X Y)^2)
    (area3 : ∀ H : Fin 1 → Body 3, areaFamily H) (face4 : PolytopeFaceSum4)
    (hc : (interior (C : Set (Point 4))).Nonempty) (hd : (interior (D : Set (Point 4))).Nonempty)
    (pos : 0 < mixedQ (m := 2) ![C,D] K L) :
    mixedQ (m := 2) ![C,D] K L^2 = mixedQ ![C,D] K K*mixedQ ![C,D] L L ↔
    ∃ (a : ℝ) (v : Point 4), 0 < a ∧ fits K L (actualMixedArea4 C D standardBall4.val) a v :=
  loritz4_from_mixed_volume_formulas C D K L af4 (classicalFaces4_of_polytope_formula area3 af3 face4) hc hd pos

end AFEquality
