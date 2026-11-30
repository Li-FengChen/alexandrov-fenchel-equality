import AFEquality.CommonSummandFan

open Set Filter
open scoped Topology BigOperators Pointwise
noncomputable section
namespace AFEquality

private theorem hull_height {n : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    (g : κ → Point n) (u : Dir n) (r : ℝ) (upper : ∀ v, dot u.val (g v) ≤ r)
    (touch : ∃ v, dot u.val (g v)=r) : supportFn (fanVertexHull g) u = r := by
  obtain ⟨v,hit⟩ := touch
  apply le_antisymm
  · apply csSup_le ((fanVertexHull g).nonempty.image _)
    rintro _ ⟨x,hx,rfl⟩
    apply (normalLinear_apply u.val x).symm.trans_le
    apply convexHull_min (s := range g) (t := {z | normalLinear u.val z ≤ r}) _
      (convex_halfSpace_le (normalLinear _).isLinear _) hx
    rintro _ ⟨j,rfl⟩
    exact (normalLinear_apply ..).trans_le (upper j)
  · have le := point_le_support (fanVertexHull g) (g v)
      (subset_convexHull ℝ _ (mem_range_self v)) u
    have flip : dot (g v) u.val = dot u.val (g v) := by simp only [dot,mul_comm]
    simpa only [flip,hit] using le

theorem reference_fan_heights {n : ℕ} {ι : Type*} [Fintype ι] {u : ι → Dir n} {k : ι → ℝ}
    (V : HalfspaceVertexData u k) (i : ι) : supportFn (fanVertexHull V.vertex) (u i) = k i :=
  hull_height V.vertex (u i) (k i) (fun v => V.feasible v i) (V.onFacet i)

/-- Thickening a summand by a positive multiple of the refining polytope
preserves the chart. At every labelled vertex the tight indices become
exactly those of the refining polytope, including when X is a point. -/
theorem thickened_reference_on_fan {n : ℕ} {ι : Type*} [Fintype ι] {u : ι → Dir n} {k : ι → ℝ}
    (V : HalfspaceVertexData u k) {X : Body n} (mem : bodyOnFan u V.vertex k X)
    {t : ℝ} (pt : 0 < t) :
    let R := X+t • fanVertexHull V.vertex
    bodyOnFan u V.vertex k R ∧ ∃ g : Fin (V.last+1) → Point n,
      (∀ v, g v ∈ R) ∧ ∀ v i, dot (u i).val (g v)=supportFn R (u i) ↔
        dot (u i).val (V.vertex v)=k i := by
  intro R
  obtain ⟨p,a,body,upper,tight⟩ := mem
  have hX (i) : supportFn X (u i)=a i := by
    rw [body]
    obtain ⟨v,hit⟩ := V.onFacet i
    exact hull_height p (u i) (a i) (fun j => upper j i) ⟨v,tight v i hit⟩
  let g (v) := p v+t • V.vertex v
  have inside (v) : g v ∈ R := by
    have xp : p v ∈ X := by rw [body]; exact subset_convexHull ℝ _ (mem_range_self v)
    have gv : V.vertex v ∈ fanVertexHull V.vertex := subset_convexHull ℝ _ (mem_range_self v)
    exact ⟨_,xp,_,Set.smul_mem_smul_set gv,rfl⟩
  have exactI (v i) : dot (u i).val (g v)=supportFn R (u i) ↔ dot (u i).val (V.vertex v)=k i := by
    change dot (u i).val (p v+t • V.vertex v) = supportFn (X+t • fanVertexHull V.vertex) (u i) ↔ _
    rw [←normalLinear_apply,map_add,map_smul,smul_eq_mul,normalLinear_apply,normalLinear_apply,
      support_add_body,support_scale_body _ _ pt.le,reference_fan_heights,hX]
    constructor
    · intro eq
      apply le_antisymm (V.feasible v i)
      by_contra! lt
      linarith only [upper v i,eq,mul_lt_mul_of_pos_left lt pt]
    · intro h
      rw [tight v i h,h]
  exact ⟨on_fan_of_incident_points V R g inside (fun v i => (exactI v i).mpr),g,inside,exactI⟩

/-- A strict facet witness produces interior after applying a chart that has
a right inverse into the tangent hyperplane. Orthogonal charts satisfy this. -/
theorem facet_chart_interior {n d : ℕ} {ι : Type*} [Fintype ι] {u : ι → Dir n} {k : ι → ℝ}
    (V : HalfspaceVertexData u k) (i : ι) (P : Point n →L[ℝ] Point d)
    (R : Point d →L[ℝ] Point n) (right : ∀ z, P (R z)=z)
    (tangent : ∀ z, dot (u i).val (R z)=0)
    (strict : ∃ x : Point n, dot (u i).val x=k i ∧ ∀ j, j ≠ i → dot (u j).val x < k j) :
    (interior (chartBody P (exposedFaceBody (u i) (fanVertexHull V.vertex)) : Set (Point d))).Nonempty := by
  obtain ⟨x,hit,slack⟩ := strict
  let lift (z : Point d) := x+R (z-P x)
  have center : lift (P x)=x := by simp [lift]
  have cont : Continuous lift := continuous_const.add (R.continuous.comp (continuous_id.sub continuous_const))
  have section' (z) : P (lift z)=z := by simp only [lift,map_add,right]; abel
  have fixed (z) : dot (u i).val (lift z)=k i := by
    change dot (u i).val (x+R (z-P x))=k i
    rw [←normalLinear_apply,map_add,normalLinear_apply,normalLinear_apply,hit,tangent,add_zero]
  have feasible : ∀ᶠ z in 𝓝 (P x), ∀ j, dot (u j).val (lift z) ≤ k j := by
    apply eventually_all.mpr
    intro j
    by_cases eq : j=i
    · subst j; exact Eventually.of_forall (fun _ => (fixed _).le)
    · have lt : dot (u j).val (lift (P x)) < k j := by rw [center]; exact slack j eq
      exact (((dot_continuous _).comp cont).tendsto (P x) |>.eventually (gt_mem_nhds lt)).mono
        (fun _ a => a.le)
  refine ⟨P x,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [feasible] with z feasible'
  refine ⟨lift z,(mem_exposedFaceBody ..).mpr ⟨?_,(fixed z).trans (reference_fan_heights V i).symm⟩,section' z⟩
  change lift z ∈ (fanVertexHull V.vertex : Set (Point n))
  rw [V.description]; exact feasible'

/-- The genuine exposed face of every positively thickened body has
full-dimensional chart image, even if the original exposed face is a point. -/
theorem thickened_facet_interior {n d : ℕ} {ι : Type*} [Fintype ι] {u : ι → Dir n} {k : ι → ℝ}
    (V : HalfspaceVertexData u k) (i : ι) (P : Point n →L[ℝ] Point d)
    (R : Point d →L[ℝ] Point n) (right : ∀ z, P (R z)=z)
    (tangent : ∀ z, dot (u i).val (R z)=0)
    (strict : ∃ x : Point n, dot (u i).val x=k i ∧ ∀ j, j ≠ i → dot (u j).val x < k j)
    (X : Body n) {t : ℝ} (pt : 0 < t) :
    (interior (chartBody P (exposedFaceBody (u i) (X+t • fanVertexHull V.vertex)) : Set (Point d))).Nonempty := by
  rw [face_add,face_scale _ _ pt,chart_add,chart_scale]
  let H := chartBody P (exposedFaceBody (u i) (fanVertexHull V.vertex))
  let A := chartBody P (exposedFaceBody (u i) X)
  obtain ⟨z,hz⟩ := facet_chart_interior V i P R right tangent strict
  obtain ⟨x,hx⟩ := A.nonempty
  have htz : t • z ∈ interior (↑(t • H) : Set (Point d)) := by
    change t • z ∈ interior (t • (H : Set (Point d)))
    rw [interior_smul₀ pt.ne']
    exact Set.smul_mem_smul_set hz
  let embed (p : Point d) := x+p
  have op : IsOpen (embed '' interior (↑(t • H) : Set (Point d))) :=
    (Homeomorph.addLeft x).isOpenMap _ isOpen_interior
  have sub : embed '' interior (↑(t • H) : Set (Point d)) ⊆ (↑(A+t • H) : Set (Point d)) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨x,hx,y,interior_subset hy,rfl⟩
  exact ⟨embed (t • z),interior_maximal sub op ⟨_,htz,rfl⟩⟩

end AFEquality
