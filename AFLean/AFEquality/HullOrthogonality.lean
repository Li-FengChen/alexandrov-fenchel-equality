import AFEquality.VolumeContinuity
import AFEquality.SupportDensity
import Mathlib.Analysis.Convex.Join

open MeasureTheory Set
open scoped Pointwise
noncomputable section
namespace AFEquality

private theorem hull_contains {n : ℕ} (X Y : Body n) :
    (X : Set (Point n)) ∪ Y ⊆ bodyHull X Y :=
  (subset_convexHull ℝ _).trans subset_closure

private theorem double_hull_union {n : ℕ} (X Y : Body n) :
    let H := bodyHull X Y
    (↑(H+H) : Set (Point n)) = ↑(H+X) ∪ ↑(H+Y) := by
  let H := bodyHull X Y
  have inc := hull_contains X Y
  let U : Set (Point n) := ↑(H+X) ∪ ↑(H+Y)
  have cover : (H : Set (Point n)) ⊆ (fun v => v+v) ⁻¹' U := by
    apply closure_minimal _ (((H+X).isCompact.isClosed.union (H+Y).isCompact.isClosed).preimage
      (continuous_id.add continuous_id))
    rw [X.convex.convexHull_union Y.convex X.nonempty Y.nonempty]
    intro h hh
    obtain ⟨x,hx,y,hy,a,b,ha,hb,hab,rfl⟩ := mem_convexJoin.mp hh
    have Hx : x ∈ H := inc (Or.inl hx)
    have Hy : y ∈ H := inc (Or.inr hy)
    rcases le_total b a with order | order
    · left
      have h := H.convex Hx Hy (sub_nonneg.mpr order) (show 0 ≤ b+b by linarith) (by linarith : a-b+(b+b)=1)
      refine ⟨_,h,x,hx,?_⟩
      ext i; simp only [id_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      nlinarith only [congrArg (fun t : ℝ => t*x i) hab]
    · right
      have h := H.convex Hx Hy (show 0 ≤ a+a by linarith) (sub_nonneg.mpr order) (by linarith : a+a+(b-a)=1)
      refine ⟨_,h,y,hy,?_⟩
      ext i; simp only [id_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      nlinarith only [congrArg (fun t : ℝ => t*y i) hab]
  apply Set.Subset.antisymm
  · rintro _ ⟨a,ha,b,hb,rfl⟩
    have h := H.convex ha hb (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ)+1/2=1)
    have k := cover h
    change _ + _ ∈ U at k
    convert k using 1
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  · rintro z (⟨h,hh,x,hx,rfl⟩ | ⟨h,hh,y,hy,rfl⟩)
    · exact ⟨h,hh,x,inc (Or.inl hx),rfl⟩
    · exact ⟨h,hh,y,inc (Or.inr hy),rfl⟩

private theorem separated_inter {n : ℕ} (Z X Y : Body n) :
    let H := bodyHull X Y
    (↑(Z+(H+X)) : Set (Point n)) ∩ ↑(Z+(H+Y)) = ↑(Z+(X+Y)) := by
  let H := bodyHull X Y
  have inc := hull_contains X Y
  ext w
  constructor
  · intro hw
    by_contra hn
    obtain ⟨f,c,sep,lt⟩ := geometric_hahn_banach_closed_point
      (Z+(X+Y)).convex (Z+(X+Y)).isCompact.isClosed hn
    obtain ⟨x,hx,mx⟩ := X.isCompact.exists_isMaxOn X.nonempty f.continuous.continuousOn
    obtain ⟨y,hy,my⟩ := Y.isCompact.exists_isMaxOn Y.nonempty f.continuous.continuousOn
    have upper : (H : Set (Point n)) ⊆ {v | f v ≤ max (f x) (f y)} := by
      apply closure_minimal _ (isClosed_le f.continuous continuous_const)
      apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear _)
      rintro v (hv | hv)
      · exact (show f v ≤ f x from mx hv).trans (le_max_left _ _)
      · exact (show f v ≤ f y from my hv).trans (le_max_right _ _)
    rcases le_total (f x) (f y) with order | order
    · obtain ⟨z,hz,_,⟨h,hh,i,hi,rfl⟩,rfl⟩ := hw.1
      have k := upper hh
      change f h ≤ max (f x) (f y) at k
      rw [max_eq_right order] at k
      have s := sep (z+(x+y)) ⟨z,hz,x+y,⟨x,hx,y,hy,rfl⟩,rfl⟩
      simp only [map_add] at s lt
      linarith only [s,lt,k,show f i ≤ f x from mx hi]
    · obtain ⟨z,hz,_,⟨h,hh,j,hj,rfl⟩,rfl⟩ := hw.2
      have k := upper hh
      change f h ≤ max (f x) (f y) at k
      rw [max_eq_left order] at k
      have s := sep (z+(x+y)) ⟨z,hz,x+y,⟨x,hx,y,hy,rfl⟩,rfl⟩
      simp only [map_add] at s lt
      linarith only [s,lt,k,show f j ≤ f y from my hj]
  · rintro ⟨z,hz,_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨⟨z,hz,x+y,⟨y,inc (Or.inr hy),x,hx,add_comm ..⟩,rfl⟩,
      ⟨z,hz,x+y,⟨x,inc (Or.inl hx),y,hy,rfl⟩,rfl⟩⟩

/-- Inclusion-exclusion after adding an arbitrary compact convex summand. -/
theorem hull_volume_valuation {n : ℕ} (Z X Y : Body n) :
    let H := bodyHull X Y
    realVolume (Z+(H+H)) + realVolume (Z+(X+Y)) =
      realVolume (Z+(H+X)) + realVolume (Z+(H+Y)) := by
  let H := bodyHull X Y
  have un : ↑(Z+(H+H)) = (↑(Z+(H+X)) : Set (Point n)) ∪ ↑(Z+(H+Y)) := by
    change (Z : Set (Point n)) + ↑(H+H) = _
    rw [double_hull_union X Y,Set.add_union]; rfl
  have h := measureReal_union_add_inter (μ := (volume : Measure (Point n)))
    (s := (↑(Z+(H+X)) : Set (Point n))) (Z+(H+Y)).isCompact.measurableSet
    (Z+(H+X)).isCompact.measure_ne_top (Z+(H+Y)).isCompact.measure_ne_top
  rw [←un,separated_inter Z X Y] at h
  exact h

/-- The positive and negative parts of a virtual support are mixed-volume
orthogonal, for arbitrary reference bodies in all Euclidean dimensions. -/
theorem hull_orthogonality {m : ℕ} (C : Fin m → Body (m+2)) (X Y : Body (m+2)) :
    let H := bodyHull X Y
    mixedQ C H H + mixedQ C X Y = mixedQ C H X + mixedQ C H Y := by
  let H := bodyHull X Y
  dsimp only
  unfold mixedQ
  rw [←add_div,←add_div]
  congr 1
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  have v := hull_volume_valuation (∑ i ∈ s, C i) X Y
  linear_combination (-1:ℝ)^(m-s.card)*v

end AFEquality
