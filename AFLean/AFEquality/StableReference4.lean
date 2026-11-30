import AFEquality.TranslationBound4

open MeasureTheory Set Filter Metric
open scoped Topology
noncomputable section
namespace AFEquality

/-- A whole compact convex core with interior persists in a Hausdorff
neighborhood. The approximants need not contain their limit. -/
theorem stable_core4 (K : Body 4) (hi : (interior (K : Set (Point 4))).Nonempty) :
    ∃ A : Body 4, (interior (A : Set (Point 4))).Nonempty ∧
      ∀ᶠ L : Body 4 in 𝓝 K, (A : Set (Point 4)) ⊆ L := by
  obtain ⟨p,hp⟩ := hi
  obtain ⟨r,hr,inc⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let t := r/2
  have ht : 0 < t := half_pos hr
  let A : Body 4 := ⟨closedBall p t,convex_closedBall p t,isCompact_closedBall p t,
    ⟨p,mem_closedBall_self ht.le⟩⟩
  refine ⟨A,⟨p,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds p ht)⟩,?_⟩
  filter_upwards [ball_mem_nhds K ht] with L hL
  intro x hx
  have xp : dist x p ≤ t := hx
  by_contra hn
  obtain ⟨f,c,sep,lt⟩ := geometric_hahn_banach_closed_point L.convex L.isCompact.isClosed hn
  obtain ⟨z,hz,maximal⟩ := (isCompact_closedBall (0 : Point 4) t).exists_isMaxOn
    ⟨0,mem_closedBall_self ht.le⟩ f.continuous.continuousOn
  have zn : ‖z‖ ≤ t := by simpa [mem_closedBall] using hz
  have h : x+z ∈ K := by
    apply inc
    rw [mem_closedBall]
    have d : dist (x+z) x = ‖z‖ := by simp [dist_eq_norm]
    linarith only [dist_triangle (x+z) x p,d,xp,zn,show t=r/2 from rfl]
  obtain ⟨y,hy,bd⟩ := exists_close_point K L h
  have small : dist K L ≤ t := by simpa [dist_comm] using (mem_ball.mp hL).le
  have zy : x+z-y ∈ closedBall 0 t := by
    simpa [mem_closedBall,dist_eq_norm] using bd.trans small
  have le : f (x+z-y) ≤ f z := maximal zy
  simp only [map_sub,map_add] at le
  linarith only [le,sep y hy,lt]

/-- Uniform lower bound for all nearby bodies, with no inclusions assumed
between a perturbation and its limit. -/
theorem nearby_translation_bound4 (C D : Body 4)
    (hc : (interior (C : Set (Point 4))).Nonempty)
    (hd : (interior (D : Set (Point 4))).Nonempty) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ P : Body 4 × Body 4 in 𝓝 (C,D), ∀ v : Point 4,
      k*‖v‖ ≤ ∫ u : Dir 4, |dot v u.val| ∂actualMixedArea4 P.1 P.2 standardBall4.val := by
  obtain ⟨A,ha,ea⟩ := stable_core4 C hc
  obtain ⟨F,hf,ef⟩ := stable_core4 D hd
  obtain ⟨k,hk,bd⟩ := uniform_reference_translations4 A F ha hf
  refine ⟨k,hk,?_⟩
  filter_upwards [(continuous_fst.tendsto (C,D)).eventually ea,
    (continuous_snd.tendsto (C,D)).eventually ef] with P ca df
  exact bd _ _ ca df

end AFEquality
