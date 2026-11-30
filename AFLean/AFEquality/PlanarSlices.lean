import AFEquality.AreaFaceFormula

open MeasureTheory Set
open scoped Pointwise
noncomputable section
namespace AFEquality
namespace PlanarSlices

private def pair (x y : ℝ) : Point 2 := MeasurableEquiv.finTwoArrow.symm (x,y)
private def fiber (K : Body 2) (x : ℝ) : Set ℝ := {y | pair x y ∈ K}
private def spanX (K : Body 2) : Set ℝ := (fun p : Point 2 => p 0) '' (K : Set (Point 2))
private def lengthAt (K : Body 2) (x : ℝ) := volume (fiber K x)

private theorem pair_coords (p : Point 2) : pair (p 0) (p 1)=p := by
  funext i; fin_cases i <;> rfl

private theorem fiber_exists (K : Body 2) (x : ℝ) : (fiber K x).Nonempty ↔ x ∈ spanX K := by
  constructor
  · rintro ⟨y,hy⟩; exact ⟨pair x y,hy,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z 1,show pair (z 0) (z 1) ∈ K from (pair_coords z).symm ▸ hz⟩

private theorem interval_of_compact_convex {s : Set ℝ} (co : IsCompact s) (cv : Convex ℝ s)
    (ne : s.Nonempty) : ∃ a b : ℝ, a ≤ b ∧ s=Icc a b :=
  ⟨_,_,csInf_le_csSup co.bddBelow co.bddAbove ne,eq_Icc_of_connected_compact (cv.isConnected ne) co⟩

private theorem span_interval (K : Body 2) : ∃ a b : ℝ, a ≤ b ∧ spanX K=Icc a b :=
  interval_of_compact_convex (K.isCompact.image (continuous_apply 0))
    (K.convex.linear_image (LinearMap.proj (R := ℝ) 0)) (K.nonempty.image _)

private theorem fiber_interval (K : Body 2) (x : ℝ) (ne : (fiber K x).Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ fiber K x=Icc a b := by
  have cont : Continuous (pair x) := continuous_pi (fun i => by
    fin_cases i
    · exact continuous_const
    · exact continuous_id)
  have sub : fiber K x ⊆ (fun p : Point 2 => p 1) '' (K : Set (Point 2)) :=
    fun y hy => ⟨pair x y,hy,rfl⟩
  have compact := (K.isCompact.image (continuous_apply 1)).of_isClosed_subset (K.isCompact.isClosed.preimage cont) sub
  apply interval_of_compact_convex compact _ ne
  intro y hy z hz a b ha hb hab
  have h := K.convex hy hz ha hb hab
  have eq : a • (pair x y)+b • (pair x z)=pair x (a • y+b • z) := by
    funext i; fin_cases i
    · change a*x+b*x=x
      rw [←add_mul,hab,one_mul]
    · rfl
  exact (eq ▸ h : pair x (a • y+b • z) ∈ K)

private theorem slice_volume (K : Body 2) :
    Measurable (lengthAt K) ∧ (∫⁻ x, lengthAt K x)=volume (K : Set (Point 2)) := by
  let T := MeasurableEquiv.finTwoArrow.symm ⁻¹' (K : Set (Point 2))
  have measurable : MeasurableSet T := MeasurableEquiv.finTwoArrow.symm.measurable K.isCompact.measurableSet
  have mp := (volume_preserving_finTwoArrow ℝ).symm
  refine ⟨measurable_measure_prodMk_left measurable,?_⟩
  calc
    _ = ((volume : Measure ℝ).prod volume) T := (Measure.prod_apply measurable).symm
    _ = _ := mp.measure_preimage K.isCompact.measurableSet.nullMeasurableSet

private theorem normalized_volume (K : Body 2) (a w : ℝ) (pos : 0 < w) :
    (∫⁻ t : ℝ, lengthAt K (a+w*t))=ENNReal.ofReal w⁻¹ * volume (K : Set (Point 2)) := by
  let f := lengthAt K
  have mf := (slice_volume K).1
  have add (s : ℝ) := measurePreserving_add_left (volume : Measure ℝ) s
  calc
    _ = ∫⁻ x, f (a+x) ∂Measure.map (fun t : ℝ => w*t) volume :=
      (lintegral_map (mf.comp (add a).measurable) (measurable_const.mul measurable_id)).symm
    _ = ENNReal.ofReal w⁻¹ * ∫⁻ x, f (a+x) := by
      rw [Real.map_volume_mul_left pos.ne',abs_of_pos (inv_pos.mpr pos),lintegral_smul_measure]; rfl
    _ = _ := by rw [←lintegral_map mf (add a).measurable,(add a).map_eq,(slice_volume K).2]

private theorem fiber_add (K L : Body 2) (x y : ℝ) (hk : (fiber K x).Nonempty)
    (hl : (fiber L y).Nonempty) : lengthAt K x + lengthAt L y ≤ lengthAt (K+L) (x+y) := by
  obtain ⟨a,b,ab,ek⟩ := fiber_interval K x hk
  obtain ⟨c,d,cd,el⟩ := fiber_interval L y hl
  have inc : fiber K x + fiber L y ⊆ fiber (K+L) (x+y) := by
    rintro _ ⟨v,hv,z,hz,rfl⟩
    exact ⟨pair x v,hv,pair y z,hz,by funext i; fin_cases i <;> rfl⟩
  have le := measure_mono (μ := (volume : Measure ℝ)) inc
  unfold lengthAt
  rw [ek,el]
  rw [ek,el,Icc_add_Icc ab cd,Real.volume_Icc] at le
  rw [Real.volume_Icc,Real.volume_Icc,←ENNReal.ofReal_add (sub_nonneg.mpr ab) (sub_nonneg.mpr cd)]
  convert le using 2
  ring

/-- The normalized slice bound, including unmatched heights and boundary
sections. Both horizontal projections have positive length. -/
theorem area_div_width (K L : Body 2) (a b w v : ℝ) (hw : 0 < w) (hv : 0 < v)
    (hk : (fun p : Point 2 => p 0) '' (K : Set (Point 2))=Icc a (a+w))
    (hl : (fun p : Point 2 => p 0) '' (L : Set (Point 2))=Icc b (b+v)) :
    realVolume K/w+realVolume L/v ≤ realVolume (K+L)/(w+v) := by
  have hasFiber (B : Body 2) (c r t : ℝ) (pr : 0 < r) (proj : spanX B=Icc c (c+r)) :
      (fiber B (c+r*t)).Nonempty ↔ t ∈ Icc (0:ℝ) 1 := by
    rw [fiber_exists,proj,mem_Icc,mem_Icc]
    constructor
    · rintro ⟨lo,hi⟩
      constructor <;> nlinarith only [lo,hi,pr]
    · rintro ⟨lo,hi⟩
      exact ⟨by nlinarith only [mul_nonneg pr.le lo],
        by nlinarith only [mul_nonneg pr.le (sub_nonneg.mpr hi)]⟩
  have slice (t : ℝ) : lengthAt K (a+w*t)+lengthAt L (b+v*t) ≤ lengthAt (K+L) ((a+b)+(w+v)*t) := by
    by_cases inside : t ∈ Icc (0:ℝ) 1
    · rw [show (a+b)+(w+v)*t=(a+w*t)+(b+v*t) by ring]
      exact fiber_add K L _ _ ((hasFiber K a w t hw hk).mpr inside) ((hasFiber L b v t hv hl).mpr inside)
    · have ek := not_nonempty_iff_eq_empty.mp (mt (hasFiber K a w t hw hk).mp inside)
      have el := not_nonempty_iff_eq_empty.mp (mt (hasFiber L b v t hv hl).mp inside)
      simp [lengthAt,ek,el]
  have le := lintegral_mono (μ := (volume : Measure ℝ)) slice
  have measurable : Measurable (fun t : ℝ => lengthAt K (a+w*t)) :=
    (slice_volume K).1.comp (measurable_const.add (measurable_const.mul measurable_id))
  rw [lintegral_add_left measurable,
    normalized_volume K a w hw,normalized_volume L b v hv,normalized_volume (K+L) (a+b) (w+v) (add_pos hw hv)] at le
  have fin (B : Body 2) (r : ℝ) : ENNReal.ofReal r * volume (B : Set (Point 2)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top B.isCompact.measure_ne_top
  have realLe := ENNReal.toReal_mono (fin _ _) le
  rw [ENNReal.toReal_add (fin _ _) (fin _ _)] at realLe
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr hw.le),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hv.le),ENNReal.toReal_ofReal (inv_nonneg.mpr (add_nonneg hw.le hv.le))] at realLe
  simpa only [realVolume,div_eq_inv_mul] using realLe

private theorem zero_area_of_span_point (K : Body 2) (a : ℝ) (proj : spanX K=Icc a a) : realVolume K=0 := by
  have sub : (K : Set (Point 2)) ⊆ (fun x : Point 2 => x 0) ⁻¹' {a} := by
    intro x hx
    have mem : x 0 ∈ spanX K := ⟨x,hx,rfl⟩
    rw [proj,mem_Icc] at mem
    exact le_antisymm mem.2 mem.1
  have null := measure_mono_null sub (Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) 0 a)
  exact (congrArg ENNReal.toReal null).trans ENNReal.toReal_zero

theorem planar_self (C : Fin 0 → Body 2) (K : Body 2) : mixedQ C K K=realVolume K := by
  have body : (↑(K+K) : Set (Point 2)) = (2:ℝ) • (K : Set (Point 2)) := by
    simpa only [one_add_one_eq_two,one_smul] using
      (K.convex.add_smul (zero_le_one : (0:ℝ) ≤ 1) zero_le_one).symm
  have vol : realVolume (K+K)=4*realVolume K := by
    unfold realVolume
    rw [body,Measure.addHaar_smul_of_nonneg _ (by norm_num : (0:ℝ) ≤ 2),Module.finrank_fin_fun,ENNReal.toReal_mul]
    norm_num
  rw [planar_polarization,vol]; ring

/-- Ordinary planar AF for arbitrary nonempty compact convex sets, including
lower dimensional sets, proved by integrating matched vertical slices. -/
theorem ordinary_planar_AF (C : Fin 0 → Body 2) : OrdinaryAF C := by
  intro K L
  rw [planar_self,planar_self]
  obtain ⟨a,b,ab,ek⟩ := span_interval K
  obtain ⟨c,d,cd,el⟩ := span_interval L
  rcases ab.eq_or_lt with e|hk
  · subst b; rw [zero_area_of_span_point K a ek,zero_mul]; exact sq_nonneg _
  rcases cd.eq_or_lt with e|hl
  · subst d; rw [zero_area_of_span_point L c el,mul_zero]; exact sq_nonneg _
  let w := b-a
  let v := d-c
  have hw : 0 < w := sub_pos.mpr hk
  have hv : 0 < v := sub_pos.mpr hl
  have ek' : spanX K=Icc a (a+w) := by rw [ek]; dsimp [w]; ring_nf
  have el' : spanX L=Icc c (c+v) := by rw [el]; dsimp [v]; ring_nf
  have bonn := (le_div_iff₀ (add_pos hw hv)).mp (area_div_width K L a c w v hw hv ek' el')
  let A := realVolume K/w*v
  let B := realVolume L/v*w
  have product : A*B=realVolume K*realVolume L := by dsimp [A,B]; field_simp; ring
  have k : realVolume K/w*w=realVolume K := div_mul_cancel₀ _ hw.ne'
  have l : realVolume L/v*v=realVolume L := div_mul_cancel₀ _ hv.ne'
  have bound : A+B ≤ 2*mixedQ C K L := by
    rw [planar_polarization]
    dsimp only [A,B]
    linarith only [show realVolume K/w*w+realVolume K/w*v+(realVolume L/v*w+realVolume L/v*v)
      ≤ realVolume (K+L) by simpa only [add_mul,mul_add,add_assoc,add_left_comm,add_comm] using bonn,k,l]
  have pos : 0 ≤ A+B := add_nonneg (mul_nonneg (div_nonneg ENNReal.toReal_nonneg hw.le) hv.le)
    (mul_nonneg (div_nonneg ENNReal.toReal_nonneg hv.le) hw.le)
  have sq := pow_le_pow_left₀ pos bound 2
  nlinarith only [sq,sq_nonneg (A-B),product]

end PlanarSlices

/-- Closed two-dimensional instance of the same geometric equality statement
as PaperTheorem, with no AF, facet or integration premise supplied externally. -/
theorem loritz_planar_unconditional (C : Fin 0 → Body 2) (B K L : Body 2) (μ : Measure (Dir 2))
    (ball : isUnitBall B) (rep : representsArea C B μ) (pos : 0 < mixedQ C K L) :
    (mixedQ C K L)^2=mixedQ C K K*mixedQ C L L ↔
    ∃ (a : ℝ) (v : Point 2), 0 < a ∧ fits K L μ a v := by
  let area := planar_area_unconditional
  let af := PlanarSlices.ordinary_planar_AF C
  exact planar_loritz_of_polygon_normals C K L B μ ball rep area af
    (positive_diagonal_of_mixed area C K L pos) (polygonNormals_of_area area)
    (area_support_subset_ball C (area C) af B ball) pos

end AFEquality
