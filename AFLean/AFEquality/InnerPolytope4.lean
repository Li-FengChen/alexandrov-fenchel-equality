import AFEquality.FiniteTupleCharts4

open Set Filter Metric
open scoped Pointwise Topology
noncomputable section
namespace AFEquality

def FiniteHull {n : ℕ} (X : Body n) : Prop :=
  ∃ A : Set (Point n), A.Finite ∧ (X : Set (Point n)) = convexHull ℝ A

theorem FiniteHull.add {n : ℕ} {X Y : Body n} (x : FiniteHull X) (y : FiniteHull Y) :
    FiniteHull (X+Y) := by
  obtain ⟨A,fa,ha⟩ := x
  obtain ⟨B,fb,hb⟩ := y
  refine ⟨A+B, fa.add fb, ?_⟩
  change (X : Set (Point n))+(Y : Set (Point n))=_
  rw [ha,hb,convexHull_add]

theorem finiteHull_point {n : ℕ} (v : Point n) : FiniteHull (pointBody v) :=
  ⟨{v},finite_singleton _,(convex_singleton v).convexHull_eq.symm⟩

/-- An inner finite hull at prescribed Hausdorff accuracy can keep a
specified finite set in the hull. This applies equally to points and segments. -/
theorem finite_hull_net {n : ℕ} (X : Body n) {A : Set (Point n)}
    (fa : A.Finite) (inside : A ⊆ X) {e : ℝ} (pe : 0 < e) :
    ∃ Y : Body n, FiniteHull Y ∧ (convexHull ℝ A ⊆ (Y : Set (Point n))) ∧
      ((Y : Set (Point n)) ⊆ X) ∧ dist Y X ≤ e := by
  obtain ⟨B,bX,fb,cover⟩ := finite_approx_of_totallyBounded X.isCompact.totallyBounded e pe
  have near (x : Point n) (hx : x ∈ X) : ∃ y ∈ B, dist x y < e := by
    simpa only [mem_iUnion,mem_ball,exists_prop] using cover hx
  obtain ⟨x,hx⟩ := X.nonempty
  obtain ⟨y,hy,_⟩ := near x hx
  let Y : Body n :=
    ⟨convexHull ℝ (A∪B),convex_convexHull _ _,(fa.union fb).isCompact_convexHull,
      ⟨y,subset_convexHull ℝ _ (Or.inr hy)⟩⟩
  have sub : (Y : Set (Point n)) ⊆ X := convexHull_min (union_subset inside bX) X.convex
  refine ⟨Y,⟨A∪B,fa.union fb,rfl⟩,convexHull_mono subset_union_left,sub,?_⟩
  rw [←ConvexBody.hausdorffDist_coe]
  apply hausdorffDist_le_of_mem_dist pe.le
  · exact fun w hw => ⟨w,sub hw,(dist_self w).trans_le pe.le⟩
  · intro w hw
    obtain ⟨v,hv,hvw⟩ := near w hw
    exact ⟨v,subset_convexHull ℝ _ (Or.inr hv),hvw.le⟩

/-- Ordinary irredundant facet representation, for one finite hull with
the origin in its interior. This assumption mentions no mixed volumes. -/
def FacetRepresentation4 : Prop :=
  ∀ W : Body 4, FiniteHull W → (0 : Point 4) ∈ interior (W : Set (Point 4)) →
    ∃ (d : ℕ) (u : Fin d → Dir 4),
      (W : Set (Point 4))=halfspaceRegion u (fun i => supportFn W (u i)) ∧
      (∀ i, 0 < supportFn W (u i)) ∧
      ∀ i, ∃ z : Point 4, dot (u i).val z=supportFn W (u i) ∧
        ∀ j, j ≠ i → dot (u j).val z < supportFn W (u j)

theorem sum_description_of_finite_hulls4 (T C D K L : Body 4) (fac : FacetRepresentation4)
    (t : FiniteHull T) (c : FiniteHull C) (d : FiniteHull D) (k : FiniteHull K) (l : FiniteHull L)
    (zero : (0 : Point 4) ∈ interior (T : Set (Point 4))) (tc : (T : Set (Point 4)) ⊆ C)
    (td : (T : Set (Point 4)) ⊆ D) : Nonempty (SumDescription4 (C,D,K,L) T) := by
  let S := C+D+K+L
  obtain ⟨a,ha⟩ := S.nonempty
  let A := pointBody (-a)
  let W := A+S+T
  have wz : (0 : Point 4) ∈ A+S := ⟨-a,rfl,a,ha,neg_add_cancel a⟩
  have sub : (T : Set (Point 4)) ⊆ W := fun z hz => ⟨0,wz,z,hz,zero_add z⟩
  obtain ⟨m,u,desc,pos,fs⟩ := fac W (((finiteHull_point (-a)).add (((c.add d).add k).add l)).add t)
    (interior_mono sub zero)
  refine ⟨⟨m,W,u,desc,pos,fs,⟨A+S,add_comm ..⟩,⟨A+D+K+L+T,?_⟩,
    ⟨A+C+K+L+T,?_⟩,⟨A+C+D+L+T,?_⟩,⟨A+C+D+K+T,?_⟩,interior_subset zero,tc,td⟩⟩ <;>
    simp only [W,S,add_assoc,add_left_comm,add_comm]

/-- Construct the sequence from the input compact bodies. Only the two
references have a prescribed core. K and L may be lower-dimensional. -/
theorem inner_sum_sequence4 (T C D K L : Body 4) (fac : FacetRepresentation4)
    (finiteT : FiniteHull T) (zero : (0 : Point 4) ∈ interior (T : Set (Point 4)))
    (tc : (T : Set (Point 4)) ⊆ C) (td : (T : Set (Point 4)) ⊆ D) :
    ∃ Pj : ℕ → BodyTuple4, Tendsto Pj atTop (𝓝 (C,D,K,L)) ∧ ∀ j, Nonempty (SumDescription4 (Pj j) T) := by
  classical
  obtain ⟨A,fa,eq⟩ := finiteT
  let e (j : ℕ) := (1:ℝ)/((j:ℝ)+1)
  have pe (j) : 0 < e j := by dsimp [e]; positivity
  have e0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pick (X : Body 4) (B : Set (Point 4)) (fb : B.Finite) (bx : B ⊆ X) :
      ∃ Y : ℕ → Body 4, Tendsto Y atTop (𝓝 X) ∧
        (∀ j, FiniteHull (Y j)) ∧ ∀ j, convexHull ℝ B ⊆ (Y j : Set (Point 4)) := by
    choose Y fy core sub close using fun j => finite_hull_net X fb bx (pe j)
    exact ⟨Y,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) close e0),fy,core⟩
  have aT : A ⊆ T := eq ▸ subset_convexHull ℝ A
  obtain ⟨Cj,cj,fc,coreC⟩ := pick C A fa (aT.trans tc)
  obtain ⟨Dj,dj,fd,coreD⟩ := pick D A fa (aT.trans td)
  obtain ⟨Kj,kj,fk,_⟩ := pick K ∅ finite_empty (empty_subset _)
  obtain ⟨Lj,lj,fl,_⟩ := pick L ∅ finite_empty (empty_subset _)
  refine ⟨fun j => (Cj j,Dj j,Kj j,Lj j),cj.prodMk_nhds (dj.prodMk_nhds (kj.prodMk_nhds lj)),fun j => ?_⟩
  exact sum_description_of_finite_hulls4 T _ _ _ _ fac ⟨A,fa,eq⟩ (fc j) (fd j) (fk j) (fl j) zero
    (eq ▸ coreC j) (eq ▸ coreD j)

theorem loritz4_of_classical_facet_inputs (T C D K L : Body 4) (fac : FacetRepresentation4)
    (term : FacetTerminal4 T) (finiteT : FiniteHull T) (zero : (0 : Point 4) ∈ interior (T : Set (Point 4)))
    (tc : (T : Set (Point 4)) ⊆ C) (td : (T : Set (Point 4)) ⊆ D)
    (af : ∀ A G, ordinaryAF4 A G) (cl : ClassicalFaces4) (pos : 0 < mixedQ (m := 2) ![C,D] K L) :
    let q := mixedQ (m := 2) ![C,D]
    q K L^2=q K K*q L L ↔ ∃ (a : ℝ) (v : Point 4), 0 < a ∧ fits K L (actualMixedArea4 C D standardBall4.val) a v := by
  obtain ⟨Pj,lim,descr⟩ := inner_sum_sequence4 T C D K L fac finiteT zero tc td
  exact loritz4_of_sum_descriptions (P := (C,D,K,L)) T term af cl lim (fun j => (descr j).some)
    ⟨0,interior_mono tc zero⟩ ⟨0,interior_mono td zero⟩ pos

end AFEquality
