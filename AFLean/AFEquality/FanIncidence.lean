import AFEquality.FacetEigenvalues
import Mathlib.Analysis.NormedSpace.Connected

open Set Metric
open scoped BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

/-- In dimension at least two, a nonempty collection of the rays of a
complete simple fan which contains all rays incident to any vertex that it
meets must contain every ray. -/
theorem fan_incidence_connected {n d : ℕ} (dim : 1 < n)
    (u : Fin d → Dir n) (k : Fin d → ℝ) (V : HalfspaceVertexData u k)
    (S : Set (Fin d)) (start : S.Nonempty)
    (closed : ∀ v i j, dot (u i).val (V.vertex v)=k i →
      dot (u j).val (V.vertex v)=k j → i ∈ S → j ∈ S) : ∀ j, j ∈ S := by
  classical
  intro j
  by_contra miss
  obtain ⟨i,inside⟩ := start
  let a (l : Fin d) : ℝ := if l ∈ S then 1 else -1
  let cover := facet_cover_of_descriptions u V.vertex k V.description V.bases V.rays
  obtain ⟨E,height,onCone⟩ := fan_support_realization u V.vertex k V.feasible V.onFacet V.bases V.rays cover
  let U := EuclideanSpace ℝ (Fin n)
  have rank : 1 < Module.rank ℝ U := by
    rw [←Module.finrank_eq_rank]
    change (1:Cardinal) < (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : Cardinal)
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast dim
  letI : PreconnectedSpace (sphere (0 : U) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere rank 0 1)
  let f := fun p : sphere (0 : U) 1 => (E a).val (dirHomeomorph n p)
  have cont : Continuous f := (continuous_val _).comp (dirHomeomorph n).continuous
  have atRay (l) : f ((dirHomeomorph n).symm (u l)) = a l := by
    dsimp only [f]; rw [Homeomorph.apply_symm_apply,height]
  have zeroMem : (0 : ℝ) ∈ Icc (f ((dirHomeomorph n).symm (u j))) (f ((dirHomeomorph n).symm (u i))) := by
    rw [atRay,atRay]; simp [a,inside,miss]
  obtain ⟨p,zero⟩ := intermediate_value_univ _ _ cont zeroMem
  let w := dirHomeomorph n p
  obtain ⟨v,c,cone⟩ := cover w
  have van : (∑ l, c l*a l)=0 := (onCone a v w c cone).symm.trans zero
  obtain ⟨l,hp⟩ : ∃ l, 0 < c l := by
    by_contra! none
    have allZero (s) : c s=0 := (none s).antisymm (cone.1 s)
    have ew : w.val=0 := by simpa [allZero] using cone.2.1.symm
    have impossible := w.property
    simp [ew,dot] at impossible
  have color (s) (hs : 0 < c s) : a s=a l := by
    have iff' : s ∈ S ↔ l ∈ S :=
      ⟨closed v s l (cone.2.2 s hs) (cone.2.2 l hp),closed v l s (cone.2.2 l hp) (cone.2.2 s hs)⟩
    simp only [a,iff']
  have factor : (∑ s, c s*a s)=(∑ s,c s)*a l := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rcases (cone.1 s).eq_or_lt with hs|hs
    · simp [hs.symm]
    · rw [color s hs]
  rw [factor] at van
  have total : 0 < ∑ s,c s := Finset.sum_pos' (fun s _ => cone.1 s) ⟨l,Finset.mem_univ _,hp⟩
  have nonzero : a l≠0 := by dsimp [a]; split <;> norm_num
  exact (mul_ne_zero total.ne' nonzero) van

/-- If each pair of distinct facets at a common vertex has a strictly
positive off-diagonal row entry, the fixed space consists of multiples of
the positive support array. -/
theorem fan_fixed_space {n d : ℕ} (dim : 1 < n) (u : Fin d → Dir n)
    (k : Fin d → ℝ) (V : HalfspaceVertexData u k) (r w : Fin d → ℝ)
    (L : Fin d → (Fin d → ℝ) →ₗ[ℝ] ℝ) (hr : ∀ i, 0 < r i)
    (fix : ∀ i, L i r=w i*r i)
    (positive : ∀ i y, (∀ j, 0 ≤ y j) → y i=0 → 0 ≤ L i y)
    (edge : ∀ v i j, i ≠ j → dot (u i).val (V.vertex v)=k i →
      dot (u j).val (V.vertex v)=k j → 0 < L i (Pi.single j 1))
    (x : Fin d → ℝ) (eigen : ∀ i, L i x=w i*x i) : ∃ c : ℝ, x=c • r := by
  classical
  cases isEmpty_or_nonempty (Fin d) with
  | inl empty =>
    exact ⟨0,funext (fun i => isEmptyElim i)⟩
  | inr nonempty =>
    letI := nonempty
    obtain ⟨a,_,best⟩ := Finset.exists_max_image Finset.univ (fun i => x i/r i) Finset.univ_nonempty
    let c := x a/r a
    let y := c • r-x
    have ny (i) : 0 ≤ y i := sub_nonneg.mpr ((div_le_iff₀ (hr i)).mp (best i (Finset.mem_univ _)))
    have null (i) : L i y=w i*y i := by
      simp only [y,map_sub,map_smul,smul_eq_mul,Pi.sub_apply,Pi.smul_apply,fix,eigen]; ring
    let S := {i | y i=0}
    have start : a ∈ S := sub_eq_zero.mpr (div_mul_cancel₀ _ (hr a).ne')
    have allZero := fan_incidence_connected dim u k V S ⟨a,start⟩ (by
      intro v i j hi hj mem
      change y i=0 at mem
      change y j=0
      by_cases eq : i=j
      · exact eq ▸ mem
      by_contra nz
      have py : 0 < y j := lt_of_le_of_ne (ny j) (Ne.symm nz)
      let z := y - y j • (Pi.single j (1:ℝ) : Fin d → ℝ)
      have residual (l) : 0 ≤ z l := by
        by_cases hit : l=j
        · subst l; simp [z]
        · simpa [z,Pi.single_apply,hit] using ny l
      have atI : z i=0 := by simp [z,Pi.single_apply,eq,mem]
      have cmp := positive i z residual atI
      change 0 ≤ L i (y - y j • (Pi.single j (1:ℝ) : Fin d → ℝ)) at cmp
      rw [map_sub,map_smul,smul_eq_mul,null,mem,mul_zero,zero_sub,neg_nonneg] at cmp
      exact (not_le_of_gt (mul_pos py (edge v i j eq hi hj))) cmp)
    refine ⟨c,funext (fun i => ?_)⟩
    exact (sub_eq_zero.mp (show y i=0 from allZero i)).symm

end AFEquality
