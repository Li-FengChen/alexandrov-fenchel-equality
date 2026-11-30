import AFEquality.SmoothHull4

open MeasureTheory Set Filter Metric
open scoped Topology Pointwise NNReal
noncomputable section
namespace AFEquality

private abbrev B := euclideanBall 4

private theorem mem_parallel4 {K : Body 4} {x : Point 4} (hx : x ∈ K) (δ : ℝ) :
    x ∈ K+δ • B := by
  have zero := (euclideanBall_isUnit 4 0).mpr (by simp [dot])
  exact ⟨x,hx,δ • (0:Point 4),Set.smul_mem_smul_set zero,by simp⟩

/-- Enclose a prescribed finite subset of K in a C² body inside K+δB. -/
theorem finite_smooth_cover4 (K : Body 4) (s : Finset (Point 4))
    (hs : (s : Set (Point 4)) ⊆ K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : C2Body4, smoothSupport4 A.val ∧ (s : Set (Point 4)) ⊆ A.val ∧ (A.val : Set (Point 4)) ⊆ K+δ • B := by
  classical
  induction s using Finset.induction_on generalizing δ with
  | empty =>
    obtain ⟨z,hz⟩ := K.nonempty
    have regular : smoothSupport4 (pointBody z) := by
      intro u n
      rw [ambientSupport_pointBody]
      exact (pointFunctional z).contDiff.contDiffAt
    refine ⟨⟨pointBody z,fun u => regular u 2⟩,regular,by simp,?_⟩
    · intro x hx
      change x ∈ ({z}:Set (Point 4)) at hx
      exact hx ▸ mem_parallel4 hz δ
  | @insert z s hzs ih =>
    have hz : z ∈ K := hs (Finset.mem_insert_self _ _)
    have sub : (s : Set (Point 4)) ⊆ K := fun _ hx => hs (Finset.mem_insert_of_mem hx)
    have hd : 0 < δ/2 := half_pos hδ
    obtain ⟨A,regular,inc,close⟩ := ih sub (δ/2) hd
    let Z : C2Body4 := ⟨roundedHull4 A.val z (δ/2),roundedHull4_smooth A z hd⟩
    have both := roundedHull4_contains A.val z (δ/2)
    refine ⟨Z,fun u n => roundedHull4_contDiff A.val z hd u n (regular u n),?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact both.2
      · exact both.1 (inc h)
    · have outer := roundedHull4_subset (δ := δ/2) A.val (K+(δ/2) • B) z close (mem_parallel4 hz _)
      have merge : (δ/2) • B + (δ/2) • B = δ • B := by
        let r : ℝ≥0 := ⟨δ/2,hd.le⟩
        change r • B + r • B = _
        rw [←add_smul]
        change ((δ/2+δ/2):ℝ) • B = _
        rw [add_halves]
      change (Z.val : Set (Point 4)) ⊆ ((K+(δ/2) • B)+(δ/2) • B : Body 4) at outer
      rw [add_assoc,merge] at outer
      exact outer

/-- Hausdorff density of genuine C² convex bodies, including approximation of
lower-dimensional sets. The cutoff and the smoothing are explicit. -/
theorem exists_all_orders_hausdorff4 (K : Body 4) :
    ∃ Xj : ℕ → {A : C2Body4 // smoothSupport4 A.val}, Tendsto (fun j => (Xj j).val.val) atTop (𝓝 K) := by
  classical
  obtain ⟨R,hR,bnd⟩ := B.isBounded.exists_pos_norm_le
  have approx (ε : ℝ) (he : 0 < ε) : ∃ A : {T : C2Body4 // smoothSupport4 T.val}, dist A.val.val K < ε := by
    obtain ⟨p,sub,fin,cov⟩ := K.isCompact.finite_cover_balls (half_pos he)
    let δ := ε/(2*R)
    have hd : 0 < δ := div_pos he (by positivity)
    obtain ⟨A,regular,inc,encl⟩ := finite_smooth_cover4 K fin.toFinset (by simpa using sub) δ hd
    refine ⟨⟨A,regular⟩,lt_of_le_of_lt ?_ (half_lt_self he)⟩
    rw [←ConvexBody.hausdorffDist_coe]
    apply hausdorffDist_le_of_mem_dist (half_pos he).le
    · intro x hx
      obtain ⟨y,hy,_,⟨v,hv,rfl⟩,rfl⟩ := encl hx
      refine ⟨y,hy,?_⟩
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
      exact (mul_le_mul_of_nonneg_left (bnd v hv) hd.le).trans_eq (by dsimp [δ]; field_simp; ring)
    · intro x hx
      obtain ⟨z,hz⟩ := mem_iUnion.mp (cov hx)
      obtain ⟨hp,near⟩ := mem_iUnion.mp hz
      exact ⟨z,inc (fin.mem_toFinset.mpr hp),near.le⟩
  have cl : K ∈ closure (Set.range (fun A : {T : C2Body4 // smoothSupport4 T.val} => A.val.val)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨A,hA⟩ := approx ε he
    exact ⟨A.val.val,mem_range_self A,(dist_comm K A.val.val).trans_lt hA⟩
  obtain ⟨s,hs,hlim⟩ := mem_closure_iff_seq_limit.mp cl
  choose Xj hX using hs
  exact ⟨Xj,by simpa only [hX] using hlim⟩

theorem exists_smooth_hausdorff4 (K : Body 4) :
    ∃ Xj : ℕ → C2Body4, Tendsto (fun j => (Xj j).val) atTop (𝓝 K) := by
  obtain ⟨Xj,lim⟩ := exists_all_orders_hausdorff4 K
  exact ⟨fun j => (Xj j).val,lim⟩

/-- The curvature density of a smooth reference pair tested at Z represents
the actual mixed volume for every compact convex test, including nonsmooth ones. -/
theorem SmoothPair4.actual_curvatureMeasure (P : SmoothPair4) (Z : C2Body4) :
    representsArea P.references Z.val (P.curvatureMeasure Z.val) :=
  P.curvatureMeasure_of_smooth_dense Z exists_smooth_hausdorff4

end AFEquality
