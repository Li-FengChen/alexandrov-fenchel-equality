import AFEquality.BallSupportInclusion

open MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

/-- Disjoint nonnegative virtual supports pair to zero. -/
theorem form_zero_of_disjoint {m : ℕ} (C : Fin m → Body (m+2)) (rep : areaFamily C)
    (g h : supportDifferences (m+2)) (ng : ∀ u, 0 ≤ g.val u) (nh : ∀ u, 0 ≤ h.val u)
    (disjoint : ∀ u, g.val u=0 ∨ h.val u=0) : areaFamily.form C rep g h=0 := by
  have e : absVal (g-h)=g+h := by
    apply Subtype.ext
    funext u
    change |g.val u-h.val u|=g.val u+h.val u
    rcases disjoint u with a | a
    · simp [a,abs_of_nonneg (nh u)]
    · simp [a,abs_of_nonneg (ng u)]
  have d := areaFamily.abs_diagonal C rep (g-h)
  rw [e] at d
  simp only [map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply] at d
  linarith only [d,areaFamily.form_sym C rep h g]

/-- A fixed support point on a neighborhood cannot carry the mixed area
measure with T as a slot. The references may be arbitrary. -/
theorem outside_area_of_locally_point {m : ℕ} (C : Fin m → Body (m+2)) (rep : areaFamily C)
    (T : Body (m+2)) {x : Point (m+2)} (hx : x ∈ T) {w : Dir (m+2)}
    (localEq : ∀ᶠ v in 𝓝 w, supportFn T v=dot x v.val) : w ∉ measureSupport (rep T).choose := by
  obtain ⟨U,inside,op,mem⟩ := mem_nhds_iff.mp localEq
  obtain ⟨p,up,off⟩ := point_cap_separates (S := Uᶜ) op.isClosed_compl (not_not.mpr mem)
  let B := euclideanBall (m+2)
  let g := ofBody (bodyHull B (pointBody p))-ofBody B
  let h := ofBody T-ofBody (pointBody x)
  have vg (v) : g.val v=max 1 (dot p v.val)-1 := by
    change supportFn (bodyHull B (pointBody p)) v-supportFn B v=_
    rw [support_hull_body,point_support,unitBall_support (euclideanBall_isUnit _)]
  have vh (v) : h.val v=supportFn T v-dot x v.val := by
    change supportFn T v-supportFn (pointBody x) v=_
    rw [point_support]
  have ng v : 0 ≤ g.val v := by rw [vg]; exact sub_nonneg.mpr (le_max_left ..)
  have pair := form_zero_of_disjoint C rep g h ng (fun v => (vh v).symm ▸ sub_nonneg.mpr (point_le_support T x hx v))
    (fun v => by
      by_cases a : v ∈ U
      · exact Or.inr (by rw [vh,show supportFn T v=dot x v.val from inside a, sub_self])
      · exact Or.inl (by rw [vg,max_eq_left (off v a),sub_self]))
  have point : areaFamily.form C rep g (ofBody (pointBody x))=0 := by
    rw [areaFamily.form_sym]
    obtain ⟨P,Q,e⟩ := write_diff g
    rw [e,map_sub,areaFamily.form_body_body,areaFamily.form_body_body,mixedQ_point,mixedQ_point,sub_self]
  change areaFamily.form C rep g (ofBody T-ofBody (pointBody x))=0 at pair
  rw [map_sub,point,sub_zero,areaFamily.form_body_right] at pair
  change (∫ v, g.val v ∂(rep T).choose)/((m+2:ℕ):ℝ)=0 at pair
  have iz := (div_eq_zero_iff.mp pair).resolve_right (by positivity)
  letI := (rep T).choose_spec.1
  intro hw
  have zero := zeroOnSupport (rep T).choose g.val (continuous_val g)
    (sphere_integrable _ (continuous_val g).abs)
    (by simpa only [abs_of_nonneg (ng _)] using iz) w hw
  rw [vg,max_eq_right up.le] at zero
  linarith

private theorem line_interior_of_distinct (A : Body 1) {p q : Point 1} (hp : p ∈ A) (hq : q ∈ A)
    (ne : p ≠ q) : (interior (A : Set (Point 1))).Nonempty := by
  have inj : Function.Injective (fun z : Point 1 => z 0) := by
    intro a b eq; funext i; exact Subsingleton.elim i 0 ▸ eq
  have step (x y : Point 1) (hx : x ∈ A) (hy : y ∈ A) (lt : x 0 < y 0) :
      (interior (A : Set (Point 1))).Nonempty := by
    let f := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
    let U := (fun z : Point 1 => z 0) ⁻¹' Ioo (x 0) (y 0)
    have op : IsOpen U := isOpen_Ioo.preimage (continuous_apply _)
    have sub : U ⊆ (A : Set (Point 1)) := by
      intro z hz
      obtain ⟨a,ha,eq⟩ := (A.convex.linear_image f).ordConnected.out (mem_image_of_mem f hx)
        (mem_image_of_mem f hy) (show z 0 ∈ Icc (x 0) (y 0) from ⟨hz.1.le,hz.2.le⟩)
      exact (inj eq) ▸ ha
    obtain ⟨c,low,high⟩ := exists_between lt
    exact ⟨fun _ => c,interior_mono sub (op.interior_eq.symm ▸ (show (fun _ : Fin 1 => c) ∈ U from ⟨low,high⟩))⟩
  rcases lt_or_gt_of_ne (show p 0 ≠ q 0 from fun e => ne (inj e)) with a|a
  · exact step p q hp hq a
  · exact step q p hq hp a

/-- For finite planar hulls the positivity and locality of the area
representation force every support direction to expose an edge. -/
theorem polygonNormals_of_area (area : ∀ C : Fin 0 → Body 2, areaFamily C) : PolygonNormals area := by
  classical
  intro C T finite w hw
  by_contra emptyInterior
  let F := euclideanFacetFrame w
  let E := exposedFaceBody w T
  have unique (a b : Point 2) (ha : a ∈ E) (hb : b ∈ E) : a=b := by
    have eq : F.projection a=F.projection b := by
      by_contra ne
      exact emptyInterior (line_interior_of_distinct _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ne)
    have reconstruct := congrArg F.lift eq
    rw [F.reconstruct,F.reconstruct,((mem_exposedFaceBody ..).mp ha).2,
      ((mem_exposedFaceBody ..).mp hb).2] at reconstruct
    exact sub_left_inj.mp reconstruct
  obtain ⟨A,finiteA,desc⟩ := finite
  have neA : A.Nonempty := convexHull_nonempty_iff.mp (desc ▸ T.nonempty)
  have sub : A ⊆ (T : Set (Point 2)) := desc ▸ subset_convexHull ℝ A
  obtain ⟨x,hx,high⟩ := finiteA.isCompact.exists_isMaxOn neA (dot_continuous w.val).continuousOn
  have peak (v : Dir 2) (bound : ∀ y ∈ A, dot v.val y ≤ dot v.val x) :
      supportFn T v=dot x v.val := by
    have flip : dot x v.val = dot v.val x := by simp only [dot,mul_comm]
    apply le_antisymm _ (point_le_support T x (sub hx) v)
    rw [flip]
    apply csSup_le (T.nonempty.image _)
    rintro _ ⟨y,hy,rfl⟩
    exact convexHull_min bound (convex_halfSpace_le (normalLinear v.val).isLinear (dot v.val x)) (desc ▸ hy)
  have top : supportFn T w=dot w.val x := (peak w (fun _ hy => high hy)).trans (by simp only [dot,mul_comm])
  have xe : x ∈ E := (mem_exposedFaceBody ..).mpr ⟨sub hx,top.symm⟩
  letI := finiteA.fintype
  have bounds (y : A) : ∀ᶠ v : Dir 2 in 𝓝 w, dot v.val y.val ≤ dot v.val x := by
    by_cases eq : y.val=x
    · exact Eventually.of_forall (fun _ => eq ▸ le_rfl)
    have strict : dot w.val y.val < dot w.val x := (high y.property).lt_of_ne
      (fun e => eq (unique _ _ ((mem_exposedFaceBody ..).mpr ⟨sub y.property,e.trans top.symm⟩) xe))
    have cont (s : Point 2) : Continuous (fun v : Dir 2 => dot v.val s) := by
      simpa only [dot,mul_comm] using (dot_continuous s).comp continuous_subtype_val
    have near : ∀ᶠ v : Dir 2 in 𝓝 w, dot v.val y.val < dot v.val x :=
      (isOpen_lt (cont _) (cont _)).mem_nhds strict
    exact near.mono (fun _ h => h.le)
  apply outside_area_of_locally_point C (area C) T (sub hx) _ hw
  filter_upwards [eventually_all.mpr bounds] with v hv
  exact peak v (fun y hy => hv ⟨y,hy⟩)

end AFEquality
