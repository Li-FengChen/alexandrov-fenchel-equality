import AFEquality.Geometry

open MeasureTheory Set
open scoped BigOperators Pointwise
noncomputable section
namespace AFEquality

/-- The sphere defined using the coordinate dot product is compact in the product topology. -/
instance dirCompact (n : ℕ) : CompactSpace (Dir n) := by
  apply isCompact_iff_compactSpace.mp
  let lo : Point n := fun _ => -1
  let hi : Point n := fun _ => 1
  have hc : Continuous (fun x : Point n => dot x x) := by
    unfold dot
    exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul (continuous_apply i))
  apply (isCompact_Icc (a := lo) (b := hi)).of_isClosed_subset (isClosed_eq hc continuous_const)
  intro x hx
  have hs : ∑ i, x i * x i = 1 := hx
  have bound (i : Fin n) : x i*x i ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  exact ⟨fun i => by change -1 ≤ x i; nlinarith [bound i, sq_nonneg (x i + 1)],
    fun i => by change x i ≤ 1; nlinarith [bound i, sq_nonneg (x i - 1)]⟩

instance dirBorel (n : ℕ) : BorelSpace (Dir n) :=
  Subtype.borelSpace {x : Point n | dot x x = 1}

theorem sphere_integrable {n : ℕ} (μ : Measure (Dir n)) [IsFiniteMeasure μ]
    {f : Dir n → ℝ} (hc : Continuous f) : Integrable f μ := by
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image hc.norm.continuousOn
  apply (integrable_const (μ := μ) M).mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => hM ⟨x,Set.mem_univ x,rfl⟩)

def pointBody {n : ℕ} (v : Point n) : Body n :=
  ⟨{v}, convex_singleton v, isCompact_singleton, singleton_nonempty v⟩

theorem point_support {n : ℕ} (v : Point n) (u : Dir n) :
    supportFn (pointBody v) u = dot v u.val := by
  change sSup ((fun x => dot u.val x) '' {v}) = _
  rw [Set.image_singleton,csSup_singleton]
  unfold dot
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem translate_volume {n : ℕ} (v : Point n) (K : Body n) :
    realVolume (pointBody v + K) = realVolume K := by
  unfold realVolume
  rw [ConvexBody.coe_add]
  change (volume (({v} : Set (Point n)) + (K : Set (Point n)))).toReal = _
  rw [Set.singleton_add, Set.image_add_left, measure_preimage_add]

/-- The finite-difference definition, for arbitrary nonsmooth reference bodies. -/
theorem mixedQ_point {m : ℕ} (C : Fin m → Body (m+2)) (Z : Body (m+2)) (v : Point (m+2)) :
    mixedQ C (pointBody v) Z = 0 := by
  unfold mixedQ
  apply div_eq_zero_iff.mpr
  left
  apply Finset.sum_eq_zero
  intro s _
  dsimp only
  let T := ∑ i ∈ s, C i
  change _ * (realVolume (T + (pointBody v + Z)) - realVolume (T + pointBody v) -
    realVolume (T + Z) + realVolume T) = 0
  rw [add_left_comm T (pointBody v) Z, add_comm T (pointBody v),
    translate_volume, translate_volume]
  ring

theorem centroid_of_representation {m : ℕ} {C : Fin m → Body (m+2)} {Z : Body (m+2)}
    {ν : Measure (Dir (m+2))} (h : representsArea C Z ν) (v : Point (m+2)) :
    (∫ u, dot v u.val ∂ν) = 0 := by
  simpa only [point_support, mixedQ_point, mul_zero] using h.2 (pointBody v)

end AFEquality
