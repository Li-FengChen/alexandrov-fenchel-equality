import AFEquality.FacetPyramidVolume
import AFEquality.IrredundantFacets

open MeasureTheory Set
open scoped BigOperators Pointwise
noncomputable section
namespace AFEquality

/-- Decomposition into pyramids from the origin to the facets of a polytope
given by irredundant half-spaces. The rows may occur in any order. -/
theorem polytope_pyramid_sum {n d : ℕ} (W : Body (n+1)) (u : Fin d → Dir (n+1))
    (rows : (W : Set (Point (n+1)))=halfspaceRegion u (fun i => supportFn W (u i)))
    (positive : ∀ i, 0 < supportFn W (u i))
    (witness : ∀ i, ∃ x : Point (n+1), dot (u i).val x=supportFn W (u i) ∧
      ∀ j, j≠i → dot (u j).val x<supportFn W (u j)) :
    ((n+1 : ℕ):ℝ)*realVolume W =
      ∑ i,supportFn W (u i)*realVolume (chartBody (euclideanFacetFrame (u i)).projection
          (exposedFaceBody (u i) W)) := by
  classical
  let h (i : Fin d) := supportFn W (u i)
  let L (i : Fin d) := (h i)⁻¹ • normalLinear (u i).val
  let T (i : Fin d) := exposedFaceBody (u i) W
  let K (i : Fin d) := bodyHull (pointBody 0) (T i)
  have eval (i) (x : Point (n+1)) : L i x=dot (u i).val x/h i := by
    simp [L,normalLinear_apply,div_eq_inv_mul]
  have desc (x : Point (n+1)) : x ∈ W ↔ ∀ i, L i x ≤ 1 := by
    change x ∈ (W : Set (Point (n+1))) ↔ _
    rw [rows]
    simp only [halfspaceRegion,mem_setOf_eq,eval,div_le_one (positive _),h]
  have face (i) (x : Point (n+1)) : x ∈ T i ↔ x ∈ W ∧ L i x=1 := by
    rw [mem_exposedFaceBody,eval,div_eq_one_iff_eq (positive i).ne']
  have radial {x : Point (n+1)} (hx : x≠0) : ∃ i, 0<L i x := by
    by_contra! none
    obtain ⟨R,bound⟩ := W.isCompact.isBounded.exists_norm_le
    let r := (|R|+1)/‖x‖
    have pos : 0<r := div_pos (by positivity) (norm_pos_iff.mpr hx)
    have inW : r • x ∈ W := (desc _).mpr (fun i => by
      rw [map_smul,smul_eq_mul]; exact (mul_nonpos_of_nonneg_of_nonpos pos.le (none i)).trans zero_le_one)
    have bad := bound _ inW
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos,show r*‖x‖=|R|+1 from
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)] at bad
    linarith only [le_abs_self R,bad]
  haveI : Nonempty (Fin d) := by
    obtain ⟨i,_⟩ := radial (x := Pi.single (0 : Fin (n+1)) (1:ℝ)) (by simp)
    exact ⟨i⟩
  have in_pyramid (i) (x : Point (n+1)) : x ∈ K i ↔
      ∃ (s : ℝ) (p : Point (n+1)), s ∈ Icc 0 1 ∧ p ∈ T i ∧ s • p=x := by
    change x ∈ (bodyHull (pointBody 0) (T i) : Set (Point (n+1))) ↔ _
    rw [origin_pyramid_description]
    constructor
    · rintro ⟨⟨s,p⟩,hs,rfl⟩
      exact ⟨s,p,hs.1,hs.2,rfl⟩
    · rintro ⟨s,p,hs,hp,rfl⟩
      exact ⟨(s,p),⟨hs,hp⟩,rfl⟩
  have maxrow {i x} (mem : x ∈ K i) : ∀ j, L j x ≤ L i x := by
    obtain ⟨s,p,hs,hp,rfl⟩ := (in_pyramid i x).mp mem
    obtain ⟨pw,top⟩ := (face i p).mp hp
    intro j
    simpa only [map_smul,smul_eq_mul,top] using
      (mul_le_mul_of_nonneg_left ((desc p).mp pw j) hs.1)
  have partition : (W : Set (Point (n+1)))=⋃ i,(K i : Set (Point (n+1))) := by
    ext x
    simp only [mem_iUnion]
    constructor
    · intro wx
      by_cases zero : x=0
      · subst x
        let i : Fin d := Classical.choice inferInstance
        obtain ⟨p,hp⟩ := (T i).nonempty
        exact ⟨i,(in_pyramid i 0).mpr ⟨0,p,⟨le_rfl,zero_le_one⟩,hp,zero_smul _ _⟩⟩
      obtain ⟨k,hk⟩ := radial zero
      obtain ⟨i,_,best⟩ := Finset.exists_max_image Finset.univ (fun j => L j x) Finset.univ_nonempty
      have pi := hk.trans_le (best k (Finset.mem_univ _))
      have scaled (j) : L j ((L i x)⁻¹ • x) ≤ 1 := by
        rw [map_smul,smul_eq_mul,←div_eq_inv_mul,div_le_one pi]
        exact best j (Finset.mem_univ _)
      have tight : L i ((L i x)⁻¹ • x)=1 := by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ pi.ne']
      exact ⟨i,(in_pyramid i x).mpr ⟨L i x,_,⟨pi.le,(desc x).mp wx i⟩,
        (face i _).mpr ⟨(desc _).mpr scaled,tight⟩,by rw [smul_smul,mul_inv_cancel₀ pi.ne',one_smul]⟩⟩
    · rintro ⟨i,mem⟩
      obtain ⟨s,p,hs,hp,rfl⟩ := (in_pyramid i x).mp mem
      apply (desc _).mpr
      intro j
      rw [map_smul,smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left ((desc _).mp ((face _ _).mp hp).1 j) hs.1).trans
        (by simpa only [mul_one] using hs.2)
  have disj : Pairwise (fun i j => AEDisjoint volume (K i : Set (Point (n+1))) (K j : Set (Point (n+1)))) := by
    intro i j ne
    let A := L i-L j
    have nz : A≠0 := by
      obtain ⟨p,hit,miss⟩ := witness i
      have hi : L i p=1 := by rw [eval,hit,div_self (positive i).ne']
      have hj : L j p<1 := by rw [eval,div_lt_one (positive j)]; exact miss _ ne.symm
      intro z
      have e := LinearMap.congr_fun z p
      change L i p-L j p=0 at e
      linarith only [hi,hj,e]
    apply measure_mono_null (t := (LinearMap.ker A : Set (Point (n+1)))) _ (Measure.addHaar_submodule
      volume (LinearMap.ker A) (fun eq => nz (LinearMap.ker_eq_top.mp eq)))
    intro x hx
    exact sub_eq_zero.mpr ((maxrow hx.2 i).antisymm (maxrow hx.1 j))
  have sumvol : realVolume W=∑ i,realVolume (K i) := by
    unfold realVolume
    rw [partition,measure_iUnion₀ disj (fun i => (K i).isCompact.measurableSet.nullMeasurableSet),
      tsum_fintype,ENNReal.toReal_sum (fun i _ => (K i).isCompact.measure_ne_top)]
  rw [sumvol,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have pyramid := facet_pyramid_volume (euclideanFacetFrame (u i)) (T i) (positive i)
    (fun p hp => ((mem_exposedFaceBody (u i) W p).mp hp).2)
  change _*realVolume (bodyHull (pointBody 0) (T i))=_
  rw [pyramid,Nat.cast_add,Nat.cast_one]
  change _=h i*realVolume (chartBody (euclideanFacetFrame (u i)).projection (T i))
  dsimp only [h]
  field_simp

/-- Every finite convex hull with the origin in its interior admits an actual
facet formula for Euclidean volume, with the Euclidean measures of its bases. -/
theorem finite_hull_diagonal_facets {n : ℕ} (W : Body (n+1)) (fw : FiniteHull W)
    (zero : (0 : Point (n+1)) ∈ interior (W : Set (Point (n+1)))) :
    ∃ (d : ℕ) (u : Fin d → Dir (n+1)),
      (W : Set (Point (n+1)))=halfspaceRegion u (fun i => supportFn W (u i)) ∧
      ((n+1 : ℕ):ℝ)*realVolume W=∑ i,supportFn W (u i)*realVolume
        (chartBody (euclideanFacetFrame (u i)).projection (exposedFaceBody (u i) W)) := by
  obtain ⟨d,u,rows,pos,unique⟩ := irredundant_finite_hull W fw zero
  exact ⟨d,u,rows,polytope_pyramid_sum W u rows pos unique⟩

end AFEquality
