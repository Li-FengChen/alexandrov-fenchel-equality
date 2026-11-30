import AFEquality.FinitePolar
import AFEquality.FiveFacetCore4

open Set Filter Metric
open scoped Topology BigOperators Pointwise
noncomputable section
namespace AFEquality

/-- Drop redundant rows of a finite half-space description with positive
heights. Each surviving row admits a point where precisely that row is tight. -/
theorem irredundant_finite_hull {n : ℕ} (W : Body n) (fW : FiniteHull W)
    (zero : (0 : Point n) ∈ interior (W : Set (Point n))) :
    ∃ (d : ℕ) (u : Fin d → Dir n),
      (W : Set (Point n)) = halfspaceRegion u (fun i => supportFn W (u i)) ∧
      (∀ i, 0 < supportFn W (u i)) ∧
      ∀ i, ∃ x : Point n, dot (u i).val x = supportFn W (u i) ∧
        ∀ j, j ≠ i → dot (u j).val x < supportFn W (u j) := by
  classical
  obtain ⟨d,u,h,pos,rows⟩ := finite_hull_halfspaces W fW zero
  let R (J : Finset (Fin d)) : Set (Point n) := {x | ∀ i ∈ J, dot (u i).val x ≤ h i}
  let candidates := Finset.univ.filter (fun J : Finset (Fin d) => R J=(W : Set (Point n)))
  have all : Finset.univ ∈ candidates := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [rows]
    ext x; simp only [R,halfspaceRegion,Set.mem_setOf_eq,Finset.mem_univ,forall_const]
  obtain ⟨J,mem,minimal⟩ := candidates.exists_min_image Finset.card ⟨_,all⟩
  have same : R J=(W : Set (Point n)) := (Finset.mem_filter.mp mem).2
  have witness (i : J) : ∃ x ∈ W, dot (u i.val).val x=h i.val ∧
      ∀ j : J, j ≠ i → dot (u j.val).val x < h j.val := by
    have changed : ¬ R (J.erase i.val) ⊆ R J := by
      intro sub
      have old : R J ⊆ R (J.erase i.val) := fun _ hx j hj => hx j (Finset.mem_of_mem_erase hj)
      have cand : J.erase i.val ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sub.antisymm old).trans same⟩
      exact (not_le_of_gt (Finset.card_erase_lt_of_mem i.property)) (minimal _ cand)
    obtain ⟨y,lo,bad⟩ := Set.not_subset.mp changed
    have cross : h i.val < dot (u i.val).val y := by
      by_contra! ok
      apply bad
      intro j hj
      by_cases e : j=i.val
      · simpa [e] using ok
      · exact lo j (Finset.mem_erase.mpr ⟨e,hj⟩)
    let a := h i.val / dot (u i.val).val y
    have den := (pos i.val).trans cross
    have pa : 0 < a := div_pos (pos _) den
    have a1 : a < 1 := (div_lt_one den).mpr cross
    have hit : dot (u i.val).val (a • y)=h i.val := by
      rw [←normalLinear_apply,map_smul,smul_eq_mul,normalLinear_apply]
      exact div_mul_cancel₀ _ den.ne'
    have strict (j : J) (ne : j ≠ i) : dot (u j.val).val (a • y) < h j.val := by
      have lt := lo j.val (Finset.mem_erase.mpr ⟨fun eq => ne (Subtype.ext eq),j.property⟩)
      rw [←normalLinear_apply,map_smul,smul_eq_mul,normalLinear_apply]
      exact (mul_le_mul_of_nonneg_left lt pa.le).trans_lt (mul_lt_of_lt_one_left (pos _) a1)
    refine ⟨a • y,?_,hit,strict⟩
    change a • y ∈ (W : Set (Point n))
    rw [←same]
    intro j hj
    by_cases eq : (⟨j,hj⟩ : J)=i
    · simpa only [←eq] using hit.le
    · exact (strict ⟨j,hj⟩ eq).le
  have height (i : J) : supportFn W (u i.val)=h i.val := by
    obtain ⟨x,memX,hit,_⟩ := witness i
    apply le_antisymm
    · apply csSup_le (W.nonempty.image _)
      rintro _ ⟨y,hy,rfl⟩
      exact (show y ∈ R J from same ▸ hy) i.val i.property
    · rw [←hit]
      exact le_csSup (W.isCompact.bddAbove_image (dot_continuous _).continuousOn) ⟨x,memX,rfl⟩
  let e := Fintype.equivFin J
  let v (i : Fin (Fintype.card J)) := u (e.symm i).val
  refine ⟨_,v,?_,fun i => (height (e.symm i)).symm ▸ pos _,fun i => ?_⟩
  · ext x; rw [←same]
    constructor
    · intro hx j
      exact (hx _ (e.symm j).property).trans_eq (height (e.symm j)).symm
    · intro hx j hj
      have bound := hx (e ⟨j,hj⟩)
      exact (show dot (u j).val x ≤ supportFn W (u j) by simpa [v] using bound).trans_eq (height ⟨j,hj⟩)
  · obtain ⟨x,_,hit,strict⟩ := witness (e.symm i)
    refine ⟨x,hit.trans (height _).symm,fun j ne => ?_⟩
    exact (strict (e.symm j) (fun eq => ne (e.symm.injective eq))).trans_eq (height _).symm

theorem finite_facet_representation4 : FacetRepresentation4 :=
  fun W finite zero => irredundant_finite_hull W finite zero

/-- Four-dimensional equality with arbitrary full-dimensional references.
Only classical mixed-volume inputs remain: ordinary AF in dimensions 3 and
4, the area representation in dimension 3 and the polytope face formula
in dimension 4. All the polytope geometry is constructed inside the proof. -/
theorem loritz4_from_mixed_volume_formulas (C D K L : Body 4)
    (af : ∀ A G, ordinaryAF4 A G) (cl : ClassicalFaces4)
    (hc : (interior (C : Set (Point 4))).Nonempty) (hd : (interior (D : Set (Point 4))).Nonempty)
    (pos : 0 < mixedQ (m := 2) ![C,D] K L) :
    mixedQ (m := 2) ![C,D] K L^2 = mixedQ ![C,D] K K * mixedQ ![C,D] L L ↔
    ∃ (a : ℝ) (v : Point 4), 0 < a ∧ fits K L (actualMixedArea4 C D standardBall4.val) a v :=
  loritz4_of_classical_formulas C D K L finite_facet_representation4 af cl hc hd pos

end AFEquality
