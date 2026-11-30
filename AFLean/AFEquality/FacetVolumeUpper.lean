import AFEquality.FacetAreaBalance

open MeasureTheory Set
open scoped BigOperators Pointwise
noncomputable section
namespace AFEquality

/-- A nonzero ray intersects a facet of the polytope. The parameter of its
endpoint is the reciprocal of the maximal normalized half-space functional. -/
theorem radial_facet_parameter {n d : ℕ} (W : Body n) (u : Fin d → Dir n)
    (rows : (W : Set (Point n))=halfspaceRegion u (fun i => supportFn W (u i)))
    (pos : ∀ i, 0<supportFn W (u i)) {x : Point n} (hx : x≠0) :
    ∃ (i : Fin d) (s : ℝ) (p : Point n), 0<s ∧ p ∈ exposedFaceBody (u i) W ∧
      s • p=x ∧ s=dot (u i).val x / supportFn W (u i) := by
  classical
  let L (i : Fin d) := (supportFn W (u i))⁻¹ • normalLinear (u i).val
  have eval (i y) : L i y=dot (u i).val y/supportFn W (u i) := by
    simp [L,normalLinear_apply,div_eq_inv_mul]
  have desc (y : Point n) : y ∈ W ↔ ∀ i, L i y≤1 := by
    change y ∈ (W : Set (Point n)) ↔ _
    rw [rows]; simp only [halfspaceRegion,mem_setOf_eq,eval,div_le_one (pos _)]
  have positive : ∃ k,0<L k x := by
    by_contra! none
    obtain ⟨R,bound⟩ := W.isCompact.isBounded.exists_norm_le
    let r := (|R|+1)/‖x‖
    have pr : 0<r := div_pos (by positivity) (norm_pos_iff.mpr hx)
    have mem : r • x ∈ W := (desc _).mpr (fun i => by
      rw [map_smul,smul_eq_mul]; exact (mul_nonpos_of_nonneg_of_nonpos pr.le (none i)).trans zero_le_one)
    have bad := bound _ mem
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pr,show r*‖x‖=|R|+1 from
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)] at bad
    linarith only [le_abs_self R,bad]
  obtain ⟨k,hk⟩ := positive
  haveI : Nonempty (Fin d) := ⟨k⟩
  obtain ⟨i,_,best⟩ := Finset.exists_max_image Finset.univ (fun j => L j x) Finset.univ_nonempty
  have pi := hk.trans_le (best k (Finset.mem_univ _))
  let y := (L i x)⁻¹ • x
  have inside : y ∈ W := (desc _).mpr (fun j => by
    change L j ((L i x)⁻¹ • x) ≤ 1
    rw [map_smul,smul_eq_mul,←div_eq_inv_mul,div_le_one pi]; exact best j (Finset.mem_univ _))
  have tight : L i y=1 := by
    change L i ((L i x)⁻¹ • x)=1
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ pi.ne']
  refine ⟨i,L i x,y,pi,(mem_exposedFaceBody ..).mpr ⟨inside,?_⟩,?_,eval i x⟩
  · rw [eval,div_eq_one_iff_eq (pos i).ne'] at tight; exact tight
  · change L i x • ((L i x)⁻¹ • x)=x
    rw [smul_smul,mul_inv_cancel₀ pi.ne',one_smul]

/-- An upper bound for the volume of an arbitrary test body from its
half-space bounds at the fixed normals of a reference polytope. -/
theorem facet_volume_majorant {n d : ℕ} (P Y : Body (n+1)) (u : Fin d → Dir (n+1))
    (rows : (P : Set (Point (n+1)))=halfspaceRegion u (fun i => supportFn P (u i)))
    (pos : ∀ i, 0<supportFn P (u i)) (r : Fin d → ℝ) (pr : ∀ i, 0<r i)
    (bounds : ∀ i, supportFn Y (u i)≤r i*supportFn P (u i)) :
    realVolume Y ≤ ∑ i, (r i)^(n+1)*(supportFn P (u i)/(n+1))*
      realVolume (chartBody (euclideanFacetFrame (u i)).projection (exposedFaceBody (u i) P)) := by
  classical
  let K (i : Fin d) := bodyHull (pointBody 0) (exposedFaceBody (u i) P)
  haveI : Nonempty (Fin d) := by
    obtain ⟨i,_⟩ := radial_facet_parameter P u rows pos (x := Pi.single (0 : Fin (n+1)) (1:ℝ)) (by simp)
    exact ⟨i⟩
  have sub : (Y : Set (Point (n+1))) ⊆ ⋃ i, (r i • K i : Body (n+1)) := by
    intro x hx
    apply mem_iUnion.mpr
    by_cases zero : x=0
    · subst x
      let i : Fin d := Classical.choice inferInstance
      obtain ⟨p,hp⟩ := (exposedFaceBody (u i) P).nonempty
      refine ⟨i,0,?_,smul_zero _⟩
      change (0 : Point (n+1)) ∈ (bodyHull (pointBody 0) (exposedFaceBody (u i) P) : Set (Point (n+1)))
      rw [origin_pyramid_description]; exact ⟨(0,p),⟨⟨le_rfl,zero_le_one⟩,hp⟩,zero_smul _ _⟩
    obtain ⟨i,s,p,ps,hp,sp,hs⟩ := radial_facet_parameter P u rows pos zero
    have bound : s ≤ r i := by
      rw [hs,div_le_iff₀ (pos i)]
      have h := point_le_support Y x hx (u i)
      have flip : dot (u i).val x=dot x (u i).val := by simp only [dot,mul_comm]
      exact (flip.trans_le h).trans (bounds i)
    refine ⟨i,(s/r i) • p,?_,?_⟩
    · change (s/r i) • p ∈ (bodyHull (pointBody 0) (exposedFaceBody (u i) P) : Set (Point (n+1)))
      rw [origin_pyramid_description]
      exact ⟨(s/r i,p),⟨⟨div_nonneg ps.le (pr i).le,(div_le_one (pr i)).mpr bound⟩,hp⟩,rfl⟩
    · change r i • ((s/r i) • p)=x; rw [smul_smul,mul_comm (r i) (s/r i),div_mul_cancel₀ _ (pr i).ne',sp]
  let A (i : Fin d) : Set (Point (n+1)) := (r i • K i : Body (n+1))
  have bound : realVolume Y ≤ ∑ i,volume.real (A i) :=
    (measureReal_mono (μ := volume) sub (isCompact_iUnion (fun i => (r i • K i).isCompact)).measure_ne_top).trans
      (measureReal_iUnion_fintype_le _)
  apply bound.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  have pyr := facet_pyramid_volume (euclideanFacetFrame (u i)) (exposedFaceBody (u i) P) (pos i)
    (fun p hp => ((mem_exposedFaceBody ..).mp hp).2)
  change (volume ((r i) • (K i : Set (Point (n+1))))).toReal=_
  rw [Measure.addHaar_smul_of_nonneg volume (pr i).le,Module.finrank_fin_fun,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (pr i).le _)]
  change _*realVolume (bodyHull (pointBody 0) (exposedFaceBody (u i) P))=_
  rw [pyr]; ring

end AFEquality
