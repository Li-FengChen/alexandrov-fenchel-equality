import AFEquality.FacetPrismVolume

open MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

private def levelBody {n : ℕ} (w : Dir n) (K : Body n) := ∃ c : ℝ, ∀ x ∈ K, dot w.val x=c

private theorem level_sum {n : ℕ} {w : Dir n} {K L : Body n} (k : levelBody w K) (l : levelBody w L) :
    levelBody w (K+L) := by
  obtain ⟨a,ha⟩ := k
  obtain ⟨b,hb⟩ := l
  refine ⟨a+b,?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rw [←normalLinear_apply,map_add,normalLinear_apply,normalLinear_apply,ha x hx,hb y hy]

private def delta {n : ℕ} (K L T : Body n) :=
  realVolume (T+(K+L))-realVolume (T+K)-realVolume (T+L)+realVolume T

private theorem polar4 (A B C D : Body 4) :
    24*mixedQ (m := 2) ![C,D] A B=
    delta A B (C+D)-delta A B C-delta A B D+delta A B 0 := by
  have subs : (Finset.univ : Finset (Fin 2)).powerset={∅,{0},{1},{0,1}} := by decide
  unfold mixedQ
  rw [subs]
  simp (disch := decide) [Finset.sum_insert,Nat.factorial,delta]
  ring

private theorem polar3 (A B D : Body 3) :
    6*mixedQ (m := 1) (fun _ => D) A B=delta A B D-delta A B 0 := by
  have subs : (Finset.univ : Finset (Fin 1)).powerset={∅,{0}} := by decide
  unfold mixedQ
  rw [subs,Finset.sum_insert (by decide : (∅ : Finset (Fin 1)) ∉ ({ {0} } : Finset (Finset (Fin 1)))),Finset.sum_singleton]
  simp only [Finset.sum_empty,Finset.sum_singleton,Finset.card_empty,Finset.card_singleton]
  norm_num [Nat.factorial,delta]
  ring

set_option maxHeartbeats 1200000 in
/-- A unit segment normal to three parallel hyperplanes gives the exact
four-to-three dimensional polarization identity in the orthogonal chart. -/
theorem mixed_normal_prism4 (w : Dir 4) (C D Z : Body 4)
    (lc : ∃ b : ℝ, ∀ x ∈ C, dot w.val x=b) (ld : ∃ b : ℝ, ∀ x ∈ D, dot w.val x=b)
    (lz : ∃ b : ℝ, ∀ x ∈ Z, dot w.val x=b) :
    4*mixedQ (m := 2) ![C,D] (normalSegment w.val) Z =
      mixedQ (m := 1) (fun _ => chartBody (euclideanFacetFrame w).projection D)
        (chartBody (euclideanFacetFrame w).projection Z) (chartBody (euclideanFacetFrame w).projection C) := by
  let I := normalSegment w.val
  let P := (euclideanFacetFrame w).projection
  have z3 : realVolume (0 : Body 3)=0 := by change (volume ({0}:Set (Point 3))).toReal=0; simp
  have level0 : levelBody w 0 := ⟨0,fun x hx => (show x=(0 : Point 4) from hx) ▸ (by simp [dot])⟩
  have p0 : chartBody P 0=0 := by
    ext x
    change (∃ y ∈ ({0}:Set (Point 4)), P y=x) ↔ x ∈ ({0}:Set (Point 3))
    simp [eq_comm]
  have base (A : Body 4) (hA : levelBody w A) : realVolume (I+A)=realVolume (chartBody P A) := by
    obtain ⟨b,hb⟩ := hA; exact normal_prism_volume w A b hb
  have lCD := level_sum lc ld
  have prism (A : Body 4) (hA : levelBody w A) : realVolume (A+(I+Z))=realVolume (chartBody P A+chartBody P Z) := by
    rw [add_left_comm,base _ (level_sum hA lz),chart_add]
  have prism' (A : Body 4) (hA : levelBody w A) : realVolume (A+I)=realVolume (chartBody P A) := by
    rw [add_comm,base _ hA]
  have diff (A : Body 4) (hA : levelBody w A) : delta I Z A =
      realVolume (chartBody P A+chartBody P Z)-realVolume (chartBody P A) := by
    unfold delta
    rw [prism A hA,prism' A hA,realVolume_zero_of_level (level_sum hA lz),
      realVolume_zero_of_level hA,sub_zero,add_zero]
  have top := polar4 I Z C D
  rw [diff _ lCD,diff _ lc,diff _ ld,diff _ level0,p0,zero_add,z3,chart_add] at top
  have bottom := polar3 (chartBody P Z) (chartBody P C) (chartBody P D)
  unfold delta at bottom
  simp only [zero_add,z3,add_zero] at bottom
  simp only [add_assoc,add_left_comm,add_comm] at top bottom
  change 4*mixedQ (m := 2) ![C,D] I Z=mixedQ (m := 1) (fun _ => chartBody P D) (chartBody P Z) (chartBody P C)
  linarith only [top,bottom]

/-- The classical three-dimensional mixed-volume coefficient at every
normal of a four-dimensional polytope tuple, without geometric hypotheses. -/
theorem polytope_atom_is_mixed_face_volume4 (C D Z : Body 4)
    (fc : FiniteHull C) (fd : FiniteHull D) (fz : FiniteHull Z) (w : Dir 4) :
    (actualMixedArea4 C D Z).real {w} =
      mixedQ (m := 1) (fun _ => chartBody (euclideanFacetFrame w).projection (exposedFaceBody w D))
        (chartBody (euclideanFacetFrame w).projection (exposedFaceBody w Z))
        (chartBody (euclideanFacetFrame w).projection (exposedFaceBody w C)) := by
  rw [polytope_atom_normal_segment4 C D Z fc fd fz w]
  have level (P : Body 4) : levelBody w (exposedFaceBody w P) :=
    ⟨_,fun _ hx => ((mem_exposedFaceBody ..).mp hx).2⟩
  exact mixed_normal_prism4 w _ _ _ (level C) (level D) (level Z)

end AFEquality
