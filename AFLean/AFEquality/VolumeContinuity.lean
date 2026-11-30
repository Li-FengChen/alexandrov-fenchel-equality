import AFEquality.TestSupport
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Filter Metric
open scoped Topology Pointwise
noncomputable section
namespace AFEquality

/-- The Hausdorff distance between compact nonempty bodies controls distance
to an actual point of the second body, including distance zero. -/
theorem exists_close_point {n : ℕ} (K L : Body n) {x : Point n} (hx : x ∈ K) :
    ∃ y ∈ L, dist x y ≤ dist K L := by
  obtain ⟨y,hy,he⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
  refine ⟨y,hy,?_⟩
  rw [← he, ← ConvexBody.hausdorffDist_coe]
  exact infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEdist_ne_top

/-- If K contains a ball around x, every sufficiently close convex body
contains x. Maximize a separating functional on a compact ball of displacements. -/
theorem interior_persists {n : ℕ} (K : Body n) {x : Point n}
    (hx : x ∈ interior (K : Set (Point n))) :
    ∀ᶠ L in 𝓝 K, x ∈ L := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  filter_upwards [ball_mem_nhds K hr] with L hL
  by_contra hn
  obtain ⟨f, c, hsep, hcx⟩ := geometric_hahn_banach_closed_point L.convex L.isCompact.isClosed hn
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall (0 : Point n) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr.le⟩ f.continuous.continuousOn
  have hxz : x+z ∈ K := hball (by simpa [mem_closedBall, dist_eq_norm] using hz)
  obtain ⟨y, hy, hdist⟩ := exists_close_point K L hxz
  have hKL : dist K L < r := by simpa [mem_ball,dist_comm] using hL
  have hzy : x+z-y ∈ closedBall 0 r := by
    simpa [mem_closedBall, dist_eq_norm] using hdist.trans hKL.le
  have h : f (x+z-y) ≤ f z := hmax hzy
  simp only [map_sub, map_add] at h
  linarith [hsep y hy]

theorem exterior_persists {n : ℕ} (K : Body n) {x : Point n} (hx : x ∉ K) :
    ∀ᶠ L in 𝓝 K, x ∉ L := by
  obtain ⟨r,hr,hrx⟩ := Metric.mem_nhds_iff.mp (K.isCompact.isClosed.isOpen_compl.mem_nhds hx)
  filter_upwards [ball_mem_nhds K hr] with L hL
  intro h
  obtain ⟨y,hy,hd⟩ := exists_close_point L K h
  have hyb : y ∈ ball x r := by rw [mem_ball,dist_comm]; exact hd.trans_lt hL
  exact hrx hyb hy

/-- Hausdorff continuity of Lebesgue volume on all compact nonempty convex
bodies in the coordinate model, including those with empty interior. -/
theorem realVolume_continuous (n : ℕ) : Continuous (@realVolume n) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro K
  obtain ⟨R,hR⟩ := K.isBounded.subset_closedBall (0 : Point n)
  let B := closedBall (0 : Point n) (R+1)
  let F (L : Body n) := (L : Set (Point n)).indicator (1 : Point n → ℝ)
  have vol_id (L : Body n) : (∫ x, F L x) = realVolume L :=
    integral_indicator_one L.isCompact.isClosed.measurableSet
  change Tendsto (fun L : Body n => realVolume L) (𝓝 K) (𝓝 (realVolume K))
  simp_rw [← vol_id]
  apply tendsto_integral_filter_of_dominated_convergence (B.indicator (1 : Point n → ℝ))
  · exact Eventually.of_forall fun L => measurable_const.aestronglyMeasurable.indicator
      L.isCompact.isClosed.measurableSet
  · filter_upwards [ball_mem_nhds K zero_lt_one] with L hL
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ L
    · obtain ⟨y,hy,hd⟩ := exists_close_point L K hx
      have hxb : x ∈ B := by
        change dist x 0 ≤ R+1
        linarith [dist_triangle x y 0, mem_closedBall.mp (hR hy),
          hd.trans (le_of_lt (mem_ball.mp hL))]
      simp [F, hx, hxb]
    · simp only [F, indicator_of_not_mem hx, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · exact ((integrableOn_const (C := (1:ℝ))).2 (Or.inr (measure_closedBall_lt_top))).integrable_indicator
      isClosed_closedBall.measurableSet
  · have ha : ∀ᵐ x ∂(volume : Measure (Point n)), x ∉ frontier (K : Set (Point n)) := by
      simpa only [ae_iff, not_not] using K.convex.addHaar_frontier volume
    filter_upwards [ha] with x hx
    apply tendsto_const_nhds.congr'
    by_cases hk : x ∈ K
    · have hi : x ∈ interior (K : Set (Point n)) := Classical.byContradiction
        (fun h => hx ⟨subset_closure hk,h⟩)
      filter_upwards [interior_persists K hi] with L hL
      simp [F,hL,hk]
    · filter_upwards [exterior_persists K hk] with L hL
      simp [F,hL,hk]

/-- Minkowski addition is Lipschitz for the sum of the two Hausdorff distances. -/
theorem minkowski_dist_le {n : ℕ} (A B C D : Body n) :
    dist (A+B) (C+D) ≤ dist A C + dist B D := by
  have one (K L M N : Body n) (x : Point n) (hx : x ∈ K+L) :
      ∃ y ∈ M+N, dist x y ≤ dist K M + dist L N := by
    obtain ⟨k,hk,l,hl,rfl⟩ := hx
    obtain ⟨m,hm,hkm⟩ := exists_close_point K M hk
    obtain ⟨j,hj,hlj⟩ := exists_close_point L N hl
    refine ⟨m+j, Set.add_mem_add hm hj, ?_⟩
    calc
      dist (k+l) (m+j) ≤ dist (k+l) (m+l) + dist (m+l) (m+j) := dist_triangle _ _ _
      _ ≤ _ := by simpa using add_le_add hkm hlj
  rw [← ConvexBody.hausdorffDist_coe]
  apply hausdorffDist_le_of_mem_dist (add_nonneg dist_nonneg dist_nonneg) (one A B C D)
  simpa only [dist_comm C A, dist_comm D B] using one C D A B

instance bodyContinuousAdd (n : ℕ) : ContinuousAdd (Body n) where
  continuous_add := by
    apply continuous_iff_continuousAt.mpr
    intro p
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε/2, half_pos hε, ?_⟩
    intro q hq
    have hh := max_lt_iff.mp (show max (dist q.1 p.1) (dist q.2 p.2) < ε/2 from hq)
    exact (minkowski_dist_le q.1 q.2 p.1 p.2).trans_lt (by linarith [hh.1,hh.2])

/-- Joint continuity of the actual mixed-volume finite difference, allowing
every reference and both test bodies to vary and to have empty interior. -/
theorem mixedQ_continuous {X : Type*} [TopologicalSpace X] {m : ℕ}
    {C : Fin m → X → Body (m+2)} {K L : X → Body (m+2)}
    (hC : ∀ i, Continuous (C i)) (hK : Continuous K) (hL : Continuous L) :
    Continuous (fun x => mixedQ (fun i => C i x) (K x) (L x)) := by
  unfold mixedQ
  apply Continuous.div_const
  apply continuous_finset_sum
  intro s _
  have hT : Continuous (fun x => ∑ i ∈ s, C i x) :=
    continuous_finset_sum s (fun i _ => hC i)
  have hv := realVolume_continuous (m+2)
  exact continuous_const.mul
    ((((hv.comp (hT.add (hK.add hL))).sub (hv.comp (hT.add hK))).sub
      (hv.comp (hT.add hL))).add (hv.comp hT))

theorem mixedQ_tendsto_tuple {m : ℕ} (X : Body (m+2)) {C : Fin m → Body (m+2)}
    {Z : Body (m+2)} (Cj : ℕ → Fin m → Body (m+2)) (Zj : ℕ → Body (m+2))
    (hC : ∀ i, Tendsto (fun j => Cj j i) atTop (𝓝 (C i)))
    (hZ : Tendsto Zj atTop (𝓝 Z)) :
    Tendsto (fun j => mixedQ (Cj j) X (Zj j)) atTop (𝓝 (mixedQ C X Z)) := by
  let q : ((Fin m → Body (m+2)) × Body (m+2)) → ℝ := fun p => mixedQ p.1 X p.2
  have cont : Continuous q := mixedQ_continuous
    (hC := fun i => (continuous_apply i).comp continuous_fst) continuous_const continuous_snd
  have hj : Tendsto Cj atTop (𝓝 C) := tendsto_pi_nhds.mpr hC
  change Tendsto (q ∘ fun j => (Cj j, Zj j)) atTop (𝓝 (q (C,Z)))
  exact (cont.tendsto (C,Z)).comp (hj.prodMk_nhds hZ)

/-- Volume continuity in the smooth-summand construction follows from ordinary
Hausdorff convergence. No continuity assumption on the mixed volume is required. -/
def TestMeasure.of_hausdorff_summands {m : ℕ} {C : Fin m → Body (m+2)}
    {μ ν : Measure (Dir (m+2))} [IsFiniteMeasure ν] {Z : Body (m+2)}
    (Zj : ℕ → Body (m+2)) (νj τj : ℕ → Measure (Dir (m+2))) (b : ℕ → ENNReal)
    (rep : ∀ j, representsArea C (Zj j) (νj j))
    (balance : ∀ j, νj j + τj j = b j • μ)
    (weak : ∀ φ : Dir (m+2) → ℝ, Continuous φ →
      Tendsto (fun j => ∫ u, φ u ∂(νj j)) atTop (𝓝 (∫ u, φ u ∂ν)))
    (lim : Tendsto Zj atTop (𝓝 Z)) : TestMeasure C μ Z := by
  apply TestMeasure.of_smooth_summands Zj νj τj b rep balance weak
  intro X
  exact ((mixedQ_continuous (C := fun i _ => C i) (K := fun _ => X) (L := id)
    (fun _ => continuous_const) continuous_const continuous_id).tendsto Z).comp lim

end AFEquality
