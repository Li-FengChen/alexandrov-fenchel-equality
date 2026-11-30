import AFEquality.FanNumericalFour

open Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace AFEquality.FanBochnerFour

private theorem flip {n : ℕ} (a b : Point n) : dot a b=dot b a := by
  simp only [dot,mul_comm]

/-- The tangent component of one incident ray is a nonzero positive multiple
of a unique unit direction in the chart of the other facet. -/
theorem incident_direction {d : ℕ} {u : Fin d → Dir 4} {k : Fin d → ℝ}
    (V : HalfspaceVertexData u k) (v) (i j : Fin d) (ne : i≠j)
    (hi : dot (u i).val (V.vertex v)=k i) (hj : dot (u j).val (V.vertex v)=k j) :
    ∃ (z : Dir 3) (c : ℝ), 0 < c ∧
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
    have coord := congrArg (fun b : Point 4 => (V.bases v).repr b J) rel
    simp [different,Finsupp.single_apply] at coord
  obtain ⟨l,hl⟩ : ∃ l, y l≠0 := by
    by_contra! allZero
    exact nonzero (funext allZero)
  have pos : 0 < dot y y := Finset.sum_pos' (fun a _ => mul_self_nonneg _) ⟨l,Finset.mem_univ _,mul_self_pos.mpr hl⟩
  let c := Real.sqrt (dot y y)
  have cp : 0 < c := Real.sqrt_pos.mpr pos
  let z : Dir 3 := ⟨c⁻¹ • y,by
    change (∑ l, (c⁻¹*y l)*(c⁻¹*y l))=1
    calc
      _ = (c⁻¹*c⁻¹)*dot y y := by unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 1 := by rw [←Real.mul_self_sqrt pos.le]; change c⁻¹*c⁻¹*(c*c)=1; field_simp [cp.ne']⟩
  exact ⟨z,c,cp,by change y=c • (c⁻¹ • y); rw [smul_smul,mul_inv_cancel₀ cp.ne',one_smul]⟩

private theorem tangent_dot (u : Dir 4) (z : Point 3) (x : Point 4) :
    dot ((euclideanFacetFrame u).lift z) x=dot z ((euclideanFacetFrame u).projection x) := by
  let F := euclideanFacetFrame u
  change dot (F.lift z) x=dot z (F.projection x)
  rw [←F.isometry,F.reconstruct,←normalLinear_apply (F.lift z) (x-_),map_sub,map_smul,
    normalLinear_apply,normalLinear_apply,flip (F.lift z) u.val,F.tangent,smul_zero,sub_zero]

theorem tangent_decomposition (u v : Dir 4) (z : Dir 3) (c : ℝ)
    (eq : (euclideanFacetFrame u).projection v.val=c • z.val) (x : Point 4) :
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

private theorem joint_contact {d : ℕ} {u : Fin d → Dir 4} {k : Fin d → ℝ}
    (V : HalfspaceVertexData u k) (v) (i j : Fin d)
    (hi : dot (u i).val (V.vertex v)=k i) (hj : dot (u j).val (V.vertex v)=k j)
    (A : Body 4) (good : bodyOnFan u V.vertex k A) :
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
theorem ridge_height {d : ℕ} {u : Fin d → Dir 4} {k : Fin d → ℝ}
    (V : HalfspaceVertexData u k) (v) (i j : Fin d)
    (hi : dot (u i).val (V.vertex v)=k i) (hj : dot (u j).val (V.vertex v)=k j)
    (z : Dir 3) (c : ℝ) (pos : 0 < c) (eq : (euclideanFacetFrame (u i)).projection (u j).val=c • z.val)
    (A : Body 4) (good : bodyOnFan u V.vertex k A) :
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

end AFEquality.FanBochnerFour
