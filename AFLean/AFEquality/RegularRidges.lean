import AFEquality.RidgeMass

open Set Filter
open scoped Topology BigOperators Pointwise
noncomputable section
namespace AFEquality.FanBochnerFour

/-- A simple vertex incident with i and j admits a point where precisely
these two inequalities are tight. -/
private theorem two_tight {n d : ℕ} {u : Fin d → Dir n} {k : Fin d → ℝ}
    (V : HalfspaceVertexData u k) (v) (i j : Fin d)
    (hi : dot (u i).val (V.vertex v)=k i) (hj : dot (u j).val (V.vertex v)=k j) :
    ∃ x : Point n, dot (u i).val x=k i ∧ dot (u j).val x=k j ∧
      ∀ l, l≠i → l≠j → dot (u l).val x < k l := by
  classical
  let s (l : Fin d) : ℝ := if l=i ∨ l=j then 0 else -1
  obtain ⟨a,b,diff,⟨p,_,hp⟩,⟨q,_,hq⟩⟩ :=
    fan_difference_of_compatible_heights u V.vertex k s V.feasible V.bases V.rays
  let D := p v-q v
  have slope (l) (hit : dot (u l).val (V.vertex v)=k l) : dot (u l).val D=s l := by
    change dot (u l).val (p v-q v)=s l
    rw [←normalLinear_apply,map_sub,normalLinear_apply,normalLinear_apply,hp _ _ hit,hq _ _ hit]
    exact (congrFun diff l).symm
  let path (t : ℝ) := V.vertex v+t • D
  have f (t l) : dot (u l).val (path t)=dot (u l).val (V.vertex v)+t*dot (u l).val D := by
    simp only [path,←normalLinear_apply,map_add,map_smul,smul_eq_mul]
  have eventual : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l, l≠i → l≠j → dot (u l).val (path t)<k l := by
    apply eventually_all.mpr
    intro l
    by_cases il : l=i
    · exact Eventually.of_forall (fun _ bad => (bad il).elim)
    by_cases jl : l=j
    · exact Eventually.of_forall (fun _ _ bad => (bad jl).elim)
    rcases (V.feasible v l).lt_or_eq with lt|hit
    · have cont : Continuous (fun t : ℝ => dot (u l).val (V.vertex v)+t*dot (u l).val D) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have near := (cont.tendsto 0).eventually (gt_mem_nhds (by simpa using lt : _ < k l))
      filter_upwards [near.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with t ht
      exact fun _ _ => (f t l).trans_lt ht
    · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
      intro _ _
      rw [f,hit,slope l hit]
      simp [s,il,jl] 
      exact ht
  obtain ⟨t,allSlack⟩ := eventual.exists
  refine ⟨path t,?_,?_,allSlack⟩
  · rw [f,hi,slope i hi]; simp [s]
  · rw [f,hj,slope j hj]; simp [s]

/-- On a four-dimensional simple fan, every incident pair of distinct
normals defines an actual two-dimensional face of its defining polytope in
the two successive orthogonal charts. -/
theorem model_ridge_interior {d : ℕ} {u : Fin d → Dir 4} {k : Fin d → ℝ}
    (V : HalfspaceVertexData u k) (v) (i j : Fin d)
    (hi : dot (u i).val (V.vertex v)=k i) (hj : dot (u j).val (V.vertex v)=k j)
    (z : Dir 3) (c : ℝ) (pos : 0<c) (eq : (euclideanFacetFrame (u i)).projection (u j).val=c • z.val) :
    (interior (ridgeFace (u i) z (fanVertexHull V.vertex) : Set (Point 2))).Nonempty := by
  let P := fanVertexHull V.vertex
  let F := euclideanFacetFrame (u i)
  let J := euclideanFacetFrame z
  have onFan : bodyOnFan u V.vertex k P := ⟨V.vertex,k,rfl,V.feasible,fun _ _ h => h⟩
  obtain ⟨x,hitI,hitJ,slack⟩ := two_tight V v i j hi hj
  let a := J.projection (F.projection x)
  let lift (p : Point 2) := x+F.lift (J.lift (p-a))
  have cont : Continuous lift := continuous_const.add
    (F.lift.continuous.comp (J.lift.continuous.comp (continuous_id.sub continuous_const)))
  have center : lift a=x := by simp [lift]
  have pi (p) : F.projection (lift p)=F.projection x+J.lift (p-a) := by
    simp only [lift,map_add,F.rightInv]
  have proj (p) : J.projection (F.projection (lift p))=p := by
    rw [pi,map_add,J.rightInv]; change a+(p-a)=p; abel
  have fixedI (p) : dot (u i).val (lift p)=k i := by
    change dot (u i).val (x+F.lift _)=_
    rw [←normalLinear_apply,map_add,normalLinear_apply,normalLinear_apply,hitI,F.tangent,add_zero]
  have sameZ (p) : dot z.val (F.projection (lift p))=dot z.val (F.projection x) := by
    rw [pi,←normalLinear_apply,map_add,normalLinear_apply,normalLinear_apply,J.tangent,add_zero]
  have fixedJ (p) : dot (u j).val (lift p)=k j := by
    have one := tangent_decomposition (u i) (u j) z c eq (lift p)
    have two := tangent_decomposition (u i) (u j) z c eq x
    rw [fixedI,sameZ] at one
    rw [hitI,hitJ] at two
    exact one.trans two.symm
  have near : ∀ᶠ p in 𝓝 a, ∀ l, dot (u l).val (lift p) ≤ k l := by
    apply eventually_all.mpr
    intro l
    by_cases il : l=i
    · subst l; exact Eventually.of_forall (fun _ => (fixedI _).le)
    by_cases jl : l=j
    · subst l; exact Eventually.of_forall (fun _ => (fixedJ _).le)
    have strict : dot (u l).val (lift a)<k l := by rw [center]; exact slack l il jl
    exact (((dot_continuous _).comp cont).tendsto a |>.eventually (gt_mem_nhds strict)).mono (fun _ h => h.le)
  refine ⟨a,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [near] with p hp
  have inp : lift p ∈ P := by change lift p ∈ (fanVertexHull V.vertex : Set _); rw [V.description]; exact hp
  have faceI : lift p ∈ exposedFaceBody (u i) P :=
    (mem_exposedFaceBody ..).mpr ⟨inp,(fixedI p).trans (reference_fan_heights V i).symm⟩
  have faceJ : dot z.val (F.projection (lift p))=supportFn (face (u i) P) z := by
    have row := ridge_height V v i j hi hj z c pos eq P onFan
    have decomp := tangent_decomposition (u i) (u j) z c eq (lift p)
    rw [reference_fan_heights V i,reference_fan_heights V j] at row
    rw [fixedI,fixedJ] at decomp
    apply mul_left_cancel₀ pos.ne' (a := c)
    linarith only [row,decomp]
  exact ⟨F.projection (lift p),(mem_exposedFaceBody ..).mpr ⟨⟨lift p,faceI,rfl⟩,faceJ⟩,proj p⟩

end AFEquality.FanBochnerFour
