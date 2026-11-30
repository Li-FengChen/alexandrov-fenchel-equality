import AFEquality.BochnerFanInduction

open Set Filter MeasureTheory
open scoped Topology BigOperators Pointwise
noncomputable section
namespace AFEquality.InductiveAF
variable {m : ℕ}

private theorem flip {n : ℕ} (a b : Point n) : dot a b=dot b a := by
  simp only [dot,mul_comm]

/-- The tangent component of one incident ray is a nonzero positive multiple
of a unit direction in the chart of the other facet. -/
theorem incident_direction {d : ℕ} {u : Fin d → Dir (m+4)} {k : Fin d → ℝ}
    (V : HalfspaceVertexData u k) (v) (i j : Fin d) (ne : i≠j)
    (hi : dot (u i).val (V.vertex v)=k i) (hj : dot (u j).val (V.vertex v)=k j) :
    ∃ (z : Dir (m+3)) (c : ℝ), 0 < c ∧
      (euclideanFacetFrame (u i)).projection (u j).val=c • z.val := by
  let F := euclideanFacetFrame (u i)
  let y := F.projection (u j).val
  have nonzero : y≠0 := by
    intro eq
    have rec := F.reconstruct (u j).val
    change F.lift y=(u j).val-dot (u i).val (u j).val • (u i).val at rec
    rw [eq,map_zero] at rec
    have relation := sub_eq_zero.mp rec.symm
    let I : {l // dot (u l).val (V.vertex v)=k l} := ⟨i,hi⟩
    let J : {l // dot (u l).val (V.vertex v)=k l} := ⟨j,hj⟩
    have different : I≠J := fun same => ne (congrArg Subtype.val same)
    have rel : V.bases v J=dot (u i).val (u j).val • V.bases v I := by
      rw [V.rays,V.rays]; exact relation
    have coord := congrArg (fun b : Point (m+4) => (V.bases v).repr b J) rel
    simp [different,Finsupp.single_apply] at coord
  obtain ⟨l,hl⟩ : ∃ l, y l≠0 := by
    by_contra! allZero
    exact nonzero (funext allZero)
  have pos : 0 < dot y y := Finset.sum_pos' (fun a _ => mul_self_nonneg _) ⟨l,Finset.mem_univ _,mul_self_pos.mpr hl⟩
  let c := Real.sqrt (dot y y)
  have cp : 0 < c := Real.sqrt_pos.mpr pos
  let z : Dir (m+3) := ⟨c⁻¹ • y,by
    change (∑ l, (c⁻¹*y l)*(c⁻¹*y l))=1
    calc
      _ = (c⁻¹*c⁻¹)*dot y y := by unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 1 := by rw [←Real.mul_self_sqrt pos.le]; change c⁻¹*c⁻¹*(c*c)=1; field_simp [cp.ne']⟩
  exact ⟨z,c,cp,by change y=c • (c⁻¹ • y); rw [smul_smul,mul_inv_cancel₀ cp.ne',one_smul]⟩

private theorem tangent_dot (u : Dir (m+4)) (z : Point (m+3)) (x : Point (m+4)) :
    dot ((euclideanFacetFrame u).lift z) x=dot z ((euclideanFacetFrame u).projection x) := by
  let F := euclideanFacetFrame u
  change dot (F.lift z) x=dot z (F.projection x)
  rw [←F.isometry,F.reconstruct,←normalLinear_apply (F.lift z) (x-_),map_sub,map_smul,
    normalLinear_apply,normalLinear_apply,flip (F.lift z) u.val,F.tangent,smul_zero,sub_zero]

theorem tangent_decomposition (u v : Dir (m+4)) (z : Dir (m+3)) (c : ℝ)
    (eq : (euclideanFacetFrame u).projection v.val=c • z.val) (x : Point (m+4)) :
    dot v.val x = dot u.val v.val*dot u.val x+c*dot z.val ((euclideanFacetFrame u).projection x) := by
  let F := euclideanFacetFrame u
  have rec := F.reconstruct v.val
  rw [show F.projection v.val=c • z.val from eq,map_smul] at rec
  have vector := (eq_sub_iff_add_eq.mp rec).symm
  calc
    _ = normalLinear x v.val := (flip _ _).trans (normalLinear_apply ..).symm
    _ = _ := by
      conv_lhs => rw [vector,map_add,map_smul,map_smul,normalLinear_apply,normalLinear_apply]
      rw [flip x (F.lift z.val),tangent_dot,flip x u.val]
      simp only [smul_eq_mul]; ring

private theorem joint_contact {d : ℕ} {u : Fin d → Dir (m+4)} {k : Fin d → ℝ}
    (V : HalfspaceVertexData u k) (v) (i j : Fin d)
    (hi : dot (u i).val (V.vertex v)=k i) (hj : dot (u j).val (V.vertex v)=k j)
    (A : Body (m+4)) (good : bodyOnFan u V.vertex k A) :
    ∃ x ∈ exposedFaceBody (u i) A, dot (u j).val x=supportFn A (u j) := by
  classical
  obtain ⟨p,a,rfl,upper,tight⟩ := good
  have height (l) (hit : dot (u l).val (V.vertex v)=k l) :
      supportFn (fanVertexHull p) (u l)=a l := by
    let c : Fin d → ℝ := Pi.single l 1
    have ray : ∑ s, c s • (u s).val=(u l).val := by simp [c,Pi.single_apply,ite_smul]
    rw [cone_support u p a upper (u l) v c (fun s => by simp [c,Pi.single_apply,apply_ite]) ray]
    · simp [c,Pi.single_apply,ite_mul]
    · intro s pos
      by_cases eq : s=l
      · subst s; exact tight v l hit
      · simp [c,Pi.single_apply,eq,Ne.symm eq] at pos
  refine ⟨p v,(mem_exposedFaceBody ..).mpr ⟨subset_convexHull ℝ _ (mem_range_self v),?_⟩,?_⟩
  · rw [height i hi]; exact tight v i hi
  · rw [height j hj]; exact tight v j hj

/-- The support of an exposed facet in the projected direction of a second
incident normal is an explicit signed combination of the two heights. -/
theorem ridge_height {d : ℕ} {u : Fin d → Dir (m+4)} {k : Fin d → ℝ}
    (V : HalfspaceVertexData u k) (v) (i j : Fin d)
    (hi : dot (u i).val (V.vertex v)=k i) (hj : dot (u j).val (V.vertex v)=k j)
    (z : Dir (m+3)) (c : ℝ) (pos : 0 < c) (eq : (euclideanFacetFrame (u i)).projection (u j).val=c • z.val)
    (A : Body (m+4)) (good : bodyOnFan u V.vertex k A) :
    c * supportFn (face (u i) A) z = supportFn A (u j) - dot (u i).val (u j).val * supportFn A (u i) := by
  let F := euclideanFacetFrame (u i)
  let b := supportFn A (u j)-dot (u i).val (u j).val*supportFn A (u i)
  have value (x) (hx : x ∈ exposedFaceBody (u i) A) :
      dot (u j).val x=dot (u i).val (u j).val*supportFn A (u i)+c*dot z.val (F.projection x) := by
    simpa only [((mem_exposedFaceBody ..).mp hx).2] using tangent_decomposition (u i) (u j) z c eq x
  have ub : supportFn (face (u i) A) z ≤ b/c := by
    apply csSup_le ((face (u i) A).nonempty.image _)
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    apply (le_div_iff₀ pos).mpr
    have bound := (flip _ _).trans_le (point_le_support A x ((mem_exposedFaceBody ..).mp hx).1 (u j))
    dsimp only [b]; linarith only [value x hx,bound,mul_comm c (dot z.val (F.projection x))]
  obtain ⟨x,hx,top⟩ := joint_contact V v i j hi hj A good
  have lower := point_le_support (face (u i) A) (F.projection x) ⟨x,hx,rfl⟩ z
  rw [flip (F.projection x) z.val] at lower
  have h := value x hx
  rw [top] at h
  apply le_antisymm
  · simpa only [mul_comm c] using (le_div_iff₀ pos).mp ub
  · linarith only [h,mul_le_mul_of_nonneg_left lower pos.le]

/-- The mixed area measure of the reference facets at u. -/
def facetMeasure (step : Step (m+1)) (u : Dir (m+4)) (R : Body (m+4)) (H : Fin (m+1) → Body (m+4)) : Measure (Dir (m+3)) :=
  (step.facet (fun t => face u (H t)) (face u R)).choose

theorem support_forces_increase (step : Step (m+1)) {d : ℕ} {u : Fin d → Dir (m+4)} {k : Fin d → ℝ}
    (V : HalfspaceVertexData u k) (v) (i j : Fin d) (ne : i≠j)
    (hi : dot (u i).val (V.vertex v)=k i) (hj : dot (u j).val (V.vertex v)=k j)
    (R : Body (m+4)) (H : Fin (m+1) → Body (m+4))
    (z : Dir (m+3)) (c : ℝ) (pos : 0<c) (eq : (euclideanFacetFrame (u i)).projection (u j).val=c • z.val)
    (mass : z ∈ measureSupport (facetMeasure step (u i) R H)) : edgeIncrease u k V R H i j := by
  classical
  let h (T : Body (m+4)) := fun l => supportFn T (u l)
  obtain ⟨E,ray,_,span⟩ := fan_body_generators u V.vertex k V.feasible V.onFacet V.bases V.rays
    (facet_cover_of_descriptions u V.vertex k V.description V.bases V.rays)
  obtain ⟨a,b,diff,⟨A,gA,ea⟩,⟨B,gB,eb⟩⟩ := span (Pi.single j (1:ℝ))
  have ht (s T) (es : E s=supportDifferences.ofBody T) : h T=s := by
    funext l
    exact (congrArg (fun f : supportDifferences (m+4) => f.val (u l)) es).symm.trans (ray _ _)
  have height : h A-h B=Pi.single j (1:ℝ) := by rw [ht _ _ ea,ht _ _ eb,diff]
  have delta (l) : supportFn A (u l)-supportFn B (u l)=(Pi.single j (1:ℝ) : Fin d → ℝ) l := congrFun height l
  have atI : supportFn A (u i)=supportFn B (u i) := sub_eq_zero.mp (by simpa [Pi.single_apply,ne,Ne.symm ne] using delta i)
  have atJ : supportFn A (u j)-supportFn B (u j)=1 := by simpa using delta j
  have nested := nested_faces V gA gB (fun l => sub_nonneg.mp (by
    rw [delta]; by_cases h' : l=j <;> simp [Pi.single_apply,h'])) i atI.symm
  let α := face (u i) A
  let β := face (u i) B
  let G (t : Fin (m+1)) := face (u i) (H t)
  let T := face (u i) R
  let μ := facetMeasure step (u i) R H
  let f := fun w => supportFn α w-supportFn β w
  have nonneg (w) : 0 ≤ f w := by
    apply sub_nonneg.mpr
    apply csSup_le (β.nonempty.image _)
    rintro _ ⟨x,hx,rfl⟩
    exact le_csSup (α.isCompact.bddAbove_image (dot_continuous w.val).continuousOn) ⟨x,nested hx,rfl⟩
  have gain : c*f z=1 := by
    have aeq := ridge_height V v i j hi hj z c pos eq A gA
    have beq := ridge_height V v i j hi hj z c pos eq B gB
    change c*(supportFn (face (u i) A) z-supportFn (face (u i) B) z)=1
    rw [mul_sub,aeq,beq,atI]; linarith only [atJ]
  have rep : representsArea G T μ := (step.facet G T).choose_spec
  letI : IsFiniteMeasure μ := rep.1
  have cont : Continuous f := (supportFn_continuous α).sub (supportFn_continuous β)
  have integral : 0 < ∫ w, f w ∂μ := by
    apply lt_of_le_of_ne (integral_nonneg nonneg)
    intro zero
    have absEq (w) : |f w|=f w := abs_of_nonneg (nonneg w)
    have kill := zeroOnSupport μ f cont (sphere_integrable μ cont.abs) (by simpa only [absEq] using zero.symm) z mass
    rw [kill,mul_zero] at gain
    exact zero_ne_one gain
  change 0 < ∫ w, supportFn α w-supportFn β w ∂μ at integral
  rw [integral_sub (sphere_integrable _ (supportFn_continuous _)) (sphere_integrable _ (supportFn_continuous _)),
    rep.2 α,rep.2 β] at integral
  refine ⟨A,B,gA,gB,height,?_⟩
  change mixedQ G T β < mixedQ G T α
  rw [mixedQ_comm G T β,mixedQ_comm G T α]
  have scale : 0 < (((m+1)+2 : ℕ):ℝ) := by positivity
  exact (mul_lt_mul_left scale).mp (sub_pos.mp integral)

/-- A sufficient geometric condition for numerical AF on a common fan. All
additional support tests are in the facet dimension and refer to genuine mixed
area measures of the exposed facets. -/
theorem ordinary_of_ridge_support (step : Step (m+1)) {d : ℕ} (u : Fin d → Dir (m+4)) (k : Fin d → ℝ)
    (V : HalfspaceVertexData u k) (R : Body (m+4)) (H : Fin (m+1) → Body (m+4))
    (gR : bodyOnFan u V.vertex k R) (gH : ∀ j, bodyOnFan u V.vertex k (H j))
    (hr : ∀ i, 0 < supportFn R (u i)) (ha : ∀ i, 0 < axisMass (u i) R H)
    (ridge : ∀ v i j, i≠j → dot (u i).val (V.vertex v)=k i →
      dot (u j).val (V.vertex v)=k j → ∀ z : Dir (m+3), ∀ c : ℝ, 0<c →
      (euclideanFacetFrame (u i)).projection (u j).val=c • z.val →
      z ∈ measureSupport (facetMeasure step (u i) R H))
    (X Y : Body (m+4)) (gX : bodyOnFan u V.vertex k X) (gY : bodyOnFan u V.vertex k Y) :
    mixedQ (Fin.cons R H) X X*mixedQ (Fin.cons R H) Y Y ≤ (mixedQ (Fin.cons R H) X Y)^2 := by
  apply ordinary_on_fan step u k V R H gR gH hr ha _ X Y gX gY
  intro v i j ne hi hj
  obtain ⟨z,c,pos,eq⟩ := incident_direction V v i j ne hi hj
  exact support_forces_increase step V v i j ne hi hj R H z c pos eq (ridge v i j ne hi hj z c pos eq)

def ridgeFace (u : Dir (m+4)) (z : Dir (m+3)) (A : Body (m+4)) : Body (m+2) :=
  chartBody (euclideanFacetFrame z).projection (exposedFaceBody z (face u A))

/-- For finite polytopes the atom at a genuine ridge is its lower mixed
volume. Strict positivity uses positive area representation two dimensions
below the ambient dimension. -/
theorem positive_ridge (step : Step (m+1))
    (ridgeArea : ∀ G : Fin m → Body (m+2), areaFamily G)
    (u : Dir (m+4)) (z : Dir (m+3)) (R : Body (m+4)) (H : Fin (m+1) → Body (m+4))
    (fr : FiniteHull R) (fh : ∀ j, FiniteHull (H j))
    (rfull : (interior (ridgeFace u z R : Set (Point (m+2)))).Nonempty)
    (hfull : ∀ j, (interior (ridgeFace u z (H j) : Set (Point (m+2)))).Nonempty) :
    z ∈ measureSupport (facetMeasure step u R H) := by
  let B := face u R
  let Z := face u (H 0)
  let tail := fun j : Fin m => face u (H j.succ)
  have rows : (fun t => face u (H t))=Fin.cons Z tail := by
    funext i; exact Fin.cases rfl (fun _ => rfl) i
  have finite (X : Body (m+4)) (fx : FiniteHull X) : FiniteHull (face u X) :=
    (fx.exposed u).chart _
  have atom := polytope_mixed_face_atom step.facet tail B Z (fun j => finite _ (fh j.succ))
    (finite _ fr) (finite _ (fh 0)) z
  apply FanBochnerFour.support_of_positive_atom
  change 0 < (step.facet (fun t => face u (H t)) B).choose.real {z}
  rw [rows,atom]
  exact positive_full_mixed ridgeArea _ _ _ (fun j => hfull j.succ) rfull (hfull 0)

open private AFEquality.FanBochnerFour.two_tight from AFEquality.RegularRidges in
/-- On a simple fan, every incident pair of distinct
normals defines an face of codimension two of its defining polytope in
the two successive orthogonal charts. -/
theorem model_ridge_interior {d : ℕ} {u : Fin d → Dir (m+4)} {k : Fin d → ℝ}
    (V : HalfspaceVertexData u k) (v) (i j : Fin d)
    (hi : dot (u i).val (V.vertex v)=k i) (hj : dot (u j).val (V.vertex v)=k j)
    (z : Dir (m+3)) (c : ℝ) (pos : 0<c) (eq : (euclideanFacetFrame (u i)).projection (u j).val=c • z.val) :
    (interior (ridgeFace (u i) z (fanVertexHull V.vertex) : Set (Point (m+2)))).Nonempty := by
  let P := fanVertexHull V.vertex
  let F := euclideanFacetFrame (u i)
  let J := euclideanFacetFrame z
  have onFan : bodyOnFan u V.vertex k P := ⟨V.vertex,k,rfl,V.feasible,fun _ _ h => h⟩
  obtain ⟨x,hitI,hitJ,slack⟩ := AFEquality.FanBochnerFour.two_tight V v i j hi hj
  let a := J.projection (F.projection x)
  let lift (p : Point (m+2)) := x+F.lift (J.lift (p-a))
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

theorem thick_ridge (u : Dir (m+4)) (z : Dir (m+3)) (X P : Body (m+4)) {t : ℝ} (pt : 0<t)
    (full : (interior (ridgeFace u z P : Set (Point (m+2)))).Nonempty) :
    (interior (ridgeFace u z (X+t • P) : Set (Point (m+2)))).Nonempty := by
  have eq : ridgeFace u z (X+t • P)=ridgeFace u z X+t • ridgeFace u z P := by
    simp only [ridgeFace,face,face_add,face_scale _ _ pt,chart_add,chart_scale]
  rw [eq]
  let A := ridgeFace u z X
  let B := ridgeFace u z P
  obtain ⟨p,hp⟩ := A.nonempty
  obtain ⟨b,hb⟩ := full
  have inner : t • b ∈ interior (↑(t • B) : Set (Point (m+2))) := by
    change t • b ∈ interior (t • (B : Set (Point (m+2))))
    rw [interior_smul₀ pt.ne']; exact Set.smul_mem_smul_set hb
  let f (y : Point (m+2)) := p+y
  have op : IsOpen (f '' interior (↑(t • B) : Set (Point (m+2)))) :=
    (Homeomorph.addLeft p).isOpenMap _ isOpen_interior
  have sub : f '' interior (↑(t • B) : Set (Point (m+2))) ⊆ (A+t • B : Set (Point (m+2))) := by
    rintro _ ⟨y,hy,rfl⟩; exact ⟨p,hp,y,interior_subset hy,rfl⟩
  exact ⟨_,interior_maximal sub op ⟨_,inner,rfl⟩⟩


end AFEquality.InductiveAF
