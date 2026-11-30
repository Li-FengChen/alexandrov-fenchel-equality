import AFEquality.FacetShellGeometry

open MeasureTheory Set Filter
open scoped BigOperators Pointwise Topology
noncomputable section
namespace AFEquality

private abbrev pyramid {n : ℕ} (F : Body n) := bodyHull (pointBody 0) F

private theorem radial_interval {n : ℕ} (F : Body n) {r : ℝ} (hr : 0<r) (x : Point n) :
    x ∈ r • pyramid F ↔ ∃ s ∈ Icc (0:ℝ) r, ∃ p ∈ F, s • p=x := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change y ∈ (pyramid F : Set (Point n)) at hy
    rw [origin_pyramid_description] at hy
    obtain ⟨⟨s,p⟩,⟨hs,hp⟩,rfl⟩ := hy
    refine ⟨r*s,⟨mul_nonneg hr.le hs.1,by nlinarith only [hs.2,hr]⟩,p,hp,?_⟩
    exact (smul_smul r s p).symm
  · rintro ⟨s,hs,p,hp,rfl⟩
    refine ⟨(s/r) • p,?_,?_⟩
    · change (s/r) • p ∈ (pyramid F : Set (Point n))
      rw [origin_pyramid_description]
      exact ⟨(s/r,p),⟨⟨div_nonneg hs.1 hr.le,(div_le_one hr).mpr hs.2⟩,hp⟩,rfl⟩
    · change r • ((s/r) • p)=s • p
      rw [smul_smul,mul_comm r,div_mul_cancel₀ _ hr.ne']

private theorem unscaled_interval {n : ℕ} (F : Body n) (x : Point n) :
    x ∈ pyramid F ↔ ∃ s ∈ Icc (0:ℝ) 1, ∃ p ∈ F, s • p=x := by
  simpa only [one_smul] using radial_interval F zero_lt_one x

theorem realVolume_nonneg_smul {n : ℕ} (F : Body n) {r : ℝ} (hr : 0≤r) :
    realVolume (r • F)=r^n*realVolume F := by
  unfold realVolume
  rw [ConvexBody.coe_smul,Measure.addHaar_smul_of_nonneg _ hr,Module.finrank_fin_fun,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr _)]

private theorem projected_contraction_volume {n : ℕ} (F : Body (n+1))
    (A : Point (n+1) →L[ℝ] Point n) (p : Point (n+1)) {e : ℝ} (e1 : e≤1) :
    realVolume (chartBody A (contractedFacet F p e))=(1-e)^n*realVolume (chartBody A F) := by
  have point : chartBody A (pointBody (e • p))=pointBody (A (e • p)) := by
    ext x; change x ∈ A '' {e • p} ↔ x ∈ {A (e • p)}; rw [image_singleton]
  unfold contractedFacet
  rw [chart_add,point,translate_volume,chart_scale,realVolume_nonneg_smul _ (sub_nonneg.mpr e1)]

/-- Volume gained outside a polytope contains the disjoint shells swept
by its contracted facets, whenever all their outer bases lie in the test body. -/
theorem facet_shell_lower {n d : ℕ} (P Y : Body (n+1)) (u : Fin d → Dir (n+1))
    (pos : ∀ i,0<supportFn P (u i)) (p : Fin d → Point (n+1))
    (hit : ∀ i,dot (u i).val (p i)=supportFn P (u i))
    (strict : ∀ i j,j≠i → dot (u j).val (p i)<supportFn P (u j))
    {e : ℝ} (ep : 0<e) (e1 : e≤1) (r : Fin d → ℝ) (r1 : ∀ i,1≤r i)
    (inside : (P : Set (Point (n+1))) ⊆ Y) (origin : (0 : Point (n+1)) ∈ Y)
    (outer : ∀ i,∀ z ∈ contractedFacet (exposedFaceBody (u i) P) (p i) e, r i • z ∈ Y) :
    (1-e)^n*(∑ i, ((r i)^(n+1)-1)*(supportFn P (u i)/(n+1))*
      realVolume (chartBody (euclideanFacetFrame (u i)).projection (exposedFaceBody (u i) P)))
      ≤ realVolume Y-realVolume P := by
  classical
  let F (i : Fin d) := exposedFaceBody (u i) P
  let B (i : Fin d) := contractedFacet (F i) (p i) e
  let K (i : Fin d) := pyramid (B i)
  let E (i : Fin d) := (r i • K i : Body (n+1))
  let S (i : Fin d) : Set (Point (n+1)) := (E i : Set (Point (n+1))) \ (K i : Set (Point (n+1)))
  let h (i : Fin d) := supportFn P (u i)
  let L (i : Fin d) := (h i)⁻¹ • normalLinear (u i).val
  have value (i) (x : Point (n+1)) : L i x=dot (u i).val x/h i := by simp [L,normalLinear_apply,div_eq_inv_mul]
  have bp (i j) (x : Point (n+1)) (hx : x ∈ B i) :
      (j=i → L j x=1) ∧ (j≠i → L j x<1) := by
    obtain ⟨f,hf,rfl⟩ := (mem_contractedFacet ..).mp hx
    obtain ⟨pf,tight⟩ := (mem_exposedFaceBody ..).mp hf
    rw [value,div_eq_one_iff_eq (pos j).ne',div_lt_one (pos j)]
    rw [←normalLinear_apply,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,normalLinear_apply,normalLinear_apply]
    constructor
    · rintro rfl; rw [hit,tight]; ring
    · intro ne
      have flip : dot (u j).val f=dot f (u j).val := by simp only [dot,mul_comm]
      have norm := flip.trans_le (point_le_support P f pf (u j))
      have a := mul_lt_mul_of_pos_left (strict i j ne) ep
      have b := mul_le_mul_of_nonneg_left norm (sub_nonneg.mpr e1)
      linarith only [a,b]
  have rp (i) := lt_of_lt_of_le zero_lt_one (r1 i)
  have nesting (i) : (K i : Set (Point (n+1))) ⊆ (E i : Set (Point (n+1))) := by
    intro x hx
    obtain ⟨s,hs,p,hp,eq⟩ := (unscaled_interval ..).mp hx
    exact (radial_interval _ (rp i) x).mpr ⟨s,⟨hs.1,hs.2.trans (r1 i)⟩,p,hp,eq⟩
  have shell {i x} (hx : x ∈ S i) : x ∈ Y ∧ 1<L i x ∧ ∀ j,j≠i → L j x<L i x := by
    obtain ⟨s,hs,z,hz,eq⟩ := (radial_interval _ (rp i) x).mp hx.1
    have s1 : 1<s := by
      apply lt_of_not_ge
      intro hle
      exact hx.2 ((unscaled_interval (B i) x).mpr ⟨s,⟨hs.1,hle⟩,z,hz,eq⟩)
    subst x
    have y : s • z ∈ Y := by
      have mem := Y.convex.smul_mem_of_zero_mem origin (outer i z hz) ⟨div_nonneg hs.1 (rp i).le,
        (div_le_one (rp i)).mpr hs.2⟩
      rwa [smul_smul,div_mul_cancel₀ _ (rp i).ne'] at mem
    have maxrow : L i (s • z)=s := by rw [map_smul,smul_eq_mul,(bp i i z hz).1 rfl,mul_one]
    refine ⟨y,by rwa [maxrow],?_⟩
    intro j ne
    rw [maxrow,map_smul,smul_eq_mul]
    exact mul_lt_of_lt_one_right (zero_lt_one.trans s1) ((bp i j z hz).2 ne)
  have disj : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x xi xj
    exact ((shell xi).2.2 j ne.symm).asymm ((shell xj).2.2 i ne)
  have sub : (⋃ i,S i) ⊆ (Y : Set (Point (n+1))) \ (P : Set (Point (n+1))) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    refine ⟨(shell hi).1,fun xp => ?_⟩
    have flip : dot (u i).val x=dot x (u i).val := by simp only [dot,mul_comm]
    have le : L i x≤1 := by rw [value,div_le_one (pos i)]; exact flip.trans_le (point_le_support P x xp (u i))
    exact (not_lt_of_ge le) (shell hi).2.1
  have bound := measureReal_mono (μ := volume) sub (measure_ne_top_of_subset diff_subset Y.isCompact.measure_ne_top)
  rw [measureReal_iUnion_fintype disj (fun i => (E i).isCompact.measurableSet.diff (K i).isCompact.measurableSet)
    (fun i => measure_ne_top_of_subset diff_subset (E i).isCompact.measure_ne_top),
    measureReal_diff inside P.isCompact.measurableSet Y.isCompact.measure_ne_top] at bound
  apply le_trans (le_of_eq _) bound
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have level (z) (hz : z ∈ B i) : dot (u i).val z=h i := by
    have top := (bp i i z hz).1 rfl
    rwa [value,div_eq_one_iff_eq (pos i).ne'] at top
  have pyr := facet_pyramid_volume (euclideanFacetFrame (u i)) (B i) (pos i) level
  change _=volume.real ((E i : Set (Point (n+1))) \ (K i : Set (Point (n+1))))
  rw [measureReal_diff (nesting i) (K i).isCompact.measurableSet (E i).isCompact.measure_ne_top]
  change _=realVolume (r i • K i)-realVolume (K i)
  rw [realVolume_nonneg_smul _ (rp i).le]
  change _=_*realVolume (pyramid (B i))-realVolume (pyramid (B i))
  rw [show realVolume (pyramid (B i))=_ from pyr,projected_contraction_volume _ _ _ e1]
  dsimp only [F,h]; ring

end AFEquality
