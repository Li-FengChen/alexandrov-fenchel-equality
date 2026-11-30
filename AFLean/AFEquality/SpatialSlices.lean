import AFEquality.FiniteAreaCriterion
import Mathlib.MeasureTheory.Integral.Layercake

open MeasureTheory Set Filter
open scoped Pointwise ENNReal
noncomputable section
namespace AFEquality
namespace SpatialSlices

private abbrev plane := Point 2
private abbrev stack (x : ℝ) (y : plane) : Point 3 := Fin.cons x y
private def sheet (K : Body 3) (x : ℝ) : Set plane := (fun y => stack x y) ⁻¹' (K : Set (Point 3))
private def floorImage (K : Body 3) : Set plane := (fun p : Point 3 => fun i : Fin 2 => p i.succ) '' (K : Set (Point 3))
private def sectionArea (K : Body 3) (x : ℝ) := volume.real (sheet K x)

private theorem compact_floor (K : Body 3) : IsCompact (floorImage K) :=
  K.isCompact.image (continuous_pi (fun i => continuous_apply i.succ))
private theorem sheet_sub (K : Body 3) (x : ℝ) : sheet K x ⊆ floorImage K :=
  fun y hy => ⟨stack x y,hy,rfl⟩

private theorem sheet_compact (K : Body 3) (x : ℝ) : IsCompact (sheet K x) := by
  have cont : Continuous (fun y : plane => stack x y) := continuous_pi (fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const
    · exact continuous_apply j)
  exact (compact_floor K).of_isClosed_subset (K.isCompact.isClosed.preimage cont) (sheet_sub K x)

private theorem sheet_convex (K : Body 3) (x : ℝ) : Convex ℝ (sheet K x) := by
  intro y hy z hz a b ha hb hab
  have h := K.convex hy hz ha hb hab
  have eq : a • (stack x y)+b • (stack x z)=stack x (a • y+b • z) := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    change a*x+b*x=x
    rw [←add_mul,hab,one_mul]
  exact (eq ▸ h : stack x (a • y+b • z) ∈ K)

private def sliceBody (K : Body 3) (x : ℝ) (ne : (sheet K x).Nonempty) : Body 2 :=
  ⟨sheet K x,sheet_convex K x,sheet_compact K x,ne⟩

private theorem section_fubini (K : Body 3) :
    Measurable (sectionArea K) ∧ (∫⁻ x, ENNReal.ofReal (sectionArea K x))=volume (K : Set (Point 3)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let T := e.symm ⁻¹' (K : Set (Point 3))
  have mt : MeasurableSet T := e.symm.measurable K.isCompact.measurableSet
  have eq (x : ℝ) : (Prod.mk x ⁻¹' T) = sheet K x := by
    ext y
    change e.symm (x,y) ∈ K ↔ stack x y ∈ K
    have pe : e.symm (x,y)=stack x y := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · change (0 : Fin 3).insertNth (α := fun _ => ℝ) x y j.succ=_
        rw [←Fin.zero_succAbove j,Fin.insertNth_apply_succAbove]
        rfl
    rw [pe]
  have count (x : ℝ) : volume (sheet K x) ≠ ⊤ := (sheet_compact K x).measure_ne_top
  have ms := measurable_measure_prodMk_left (ν := (volume : Measure plane)) mt
  simp_rw [eq] at ms
  refine ⟨ms.ennreal_toReal,?_⟩
  simp only [sectionArea,measureReal_def,ENNReal.ofReal_toReal (count _)]
  have reverse : MeasurePreserving e.symm volume volume := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have vol := reverse.measure_preimage
    K.isCompact.measurableSet.nullMeasurableSet
  change ((volume : Measure ℝ).prod volume) T=_ at vol
  rw [Measure.prod_apply mt] at vol
  simpa only [eq] using vol

private theorem planar_sqrt (K L : Body 2) :
    Real.sqrt (realVolume K)+Real.sqrt (realVolume L) ≤ Real.sqrt (realVolume (K+L)) := by
  let G : Fin 0 → Body 2 := Fin.elim0
  have af := PlanarSlices.ordinary_planar_AF G K L
  rw [PlanarSlices.planar_self,PlanarSlices.planar_self] at af
  have q := planar_mixed_nonnegative G K L
  have k := Real.sq_sqrt (show 0 ≤ realVolume K from ENNReal.toReal_nonneg)
  have l := Real.sq_sqrt (show 0 ≤ realVolume L from ENNReal.toReal_nonneg)
  have z := Real.sq_sqrt (show 0 ≤ realVolume (K+L) from ENNReal.toReal_nonneg)
  have prod : (Real.sqrt (realVolume K)*Real.sqrt (realVolume L))^2 = realVolume K*realVolume L := by
    rw [mul_pow,k,l]
  have low : Real.sqrt (realVolume K)*Real.sqrt (realVolume L) ≤ mixedQ G K L := by nlinarith only [af,prod,q]
  rw [planar_polarization] at low
  nlinarith only [k,l,z,low,Real.sqrt_nonneg (realVolume (K+L)),Real.sqrt_nonneg (realVolume K),
    Real.sqrt_nonneg (realVolume L)]

private theorem sqrt_scaled (B : Body 2) (a : ℝ) (ha : 0 ≤ a) :
    Real.sqrt (realVolume (a • B))=a*Real.sqrt (realVolume B) := by
  have vol : realVolume (a • B)=a^2*realVolume B := by
    unfold realVolume
    rw [ConvexBody.coe_smul,Measure.addHaar_smul_of_nonneg _ ha,Module.finrank_fin_fun,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg a)]
  rw [vol,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]

private theorem area_mono {B : Body 2} {K : Body 3} {t : ℝ} (inc : (B : Set plane) ⊆ sheet K t) :
    Real.sqrt (realVolume B) ≤ Real.sqrt (sectionArea K t) :=
  Real.sqrt_le_sqrt (measureReal_mono inc (sheet_compact K t).measure_ne_top)

private theorem nonempty_of_area {K : Body 3} {x : ℝ} (pos : 0 < sectionArea K x) : (sheet K x).Nonempty := by
  by_contra! empty
  simp [sectionArea,empty] at pos

private theorem sqrt_add (K L : Body 3) (x y : ℝ) (kx : 0 < sectionArea K x) (ly : 0 < sectionArea L y) :
    Real.sqrt (sectionArea K x)+Real.sqrt (sectionArea L y) ≤ Real.sqrt (sectionArea (K+L) (x+y)) := by
  let A := sliceBody K x (nonempty_of_area kx)
  let B := sliceBody L y (nonempty_of_area ly)
  apply (planar_sqrt A B).trans (area_mono ?_)
  rintro _ ⟨p,hp,q,hq,rfl⟩
  exact ⟨stack x p,hp,stack y q,hq,funext (Fin.cases rfl (fun _ => rfl))⟩

private theorem superlevel_convex (K : Body 3) (r : ℝ) (hr : 0 ≤ r) :
    Convex ℝ {x | r < sectionArea K x} := by
  intro x hx y hy a b ha hb hab
  have sx : Real.sqrt r < Real.sqrt (sectionArea K x) := Real.sqrt_lt_sqrt hr hx
  have sy : Real.sqrt r < Real.sqrt (sectionArea K y) := Real.sqrt_lt_sqrt hr hy
  let A := sliceBody K x (nonempty_of_area (hr.trans_lt hx))
  let B := sliceBody K y (nonempty_of_area (hr.trans_lt hy))
  have inc : (↑(a • A + b • B) : Set plane) ⊆ sheet K (a*x+b*y) := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
    have h := K.convex (x := stack x p) (y := stack y q) hp hq ha hb hab
    have eq : a • (stack x p)+b • (stack y q)=stack (a*x+b*y) (a • p+b • q) :=
      funext (Fin.cases rfl (fun _ => rfl))
    change stack (a*x+b*y) (a • p+b • q) ∈ K
    rw [←eq]; exact h
  have mixed := (planar_sqrt (a • A) (b • B)).trans (area_mono inc)
  rw [sqrt_scaled _ _ ha,sqrt_scaled _ _ hb] at mixed
  change a*Real.sqrt (sectionArea K x)+b*Real.sqrt (sectionArea K y) ≤ _ at mixed
  have gt : Real.sqrt r < a*Real.sqrt (sectionArea K x)+b*Real.sqrt (sectionArea K y) := by
    have one : 0 < a ∨ 0 < b := by
      rcases ha.eq_or_lt with e|p
      · right; linarith
      · exact Or.inl p
    rcases one with p|p
    · nlinarith only [mul_pos p (sub_pos.mpr sx),mul_nonneg hb (sub_nonneg.mpr sy.le),
        congrArg (fun t : ℝ => t*Real.sqrt r) hab]
    · nlinarith only [mul_pos p (sub_pos.mpr sy),mul_nonneg ha (sub_nonneg.mpr sx.le),
        congrArg (fun t : ℝ => t*Real.sqrt r) hab]
  exact lt_of_not_ge (fun bad => (not_lt_of_ge (Real.sqrt_le_sqrt bad)) (gt.trans_le mixed))

private def height (K : Body 3) := sSup (range (sectionArea K))
private theorem height_bdd (K : Body 3) : BddAbove (range (sectionArea K)) := by
  refine ⟨volume.real (floorImage K),?_⟩
  rintro _ ⟨x,rfl⟩
  exact measureReal_mono (sheet_sub K x) (compact_floor K).measure_ne_top

private theorem le_height (K : Body 3) (x : ℝ) : sectionArea K x ≤ height K :=
  le_csSup (height_bdd K) (mem_range_self x)

private theorem height_pos (K : Body 3) (pos : 0 < realVolume K) : 0 < height K := by
  by_contra! zero
  have kill (x) : sectionArea K x=0 := ((le_height K x).trans zero).antisymm ENNReal.toReal_nonneg
  have integral := (section_fubini K).2
  simp only [kill,ENNReal.ofReal_zero,lintegral_zero] at integral
  change 0 < (volume (K : Set (Point 3))).toReal at pos
  rw [←integral] at pos
  exact (lt_irrefl 0 pos)

private theorem level_nonempty (K : Body 3) {s : ℝ} (lt : s < height K) :
    {x | s < sectionArea K x}.Nonempty := by
  by_contra! h
  apply lt_irrefl s (lt.trans_le (csSup_le (range_nonempty _) ?_))
  rintro _ ⟨x,rfl⟩
  exact le_of_not_gt (fun g => by have mem : x ∈ {x | s < sectionArea K x} := g; simp [h] at mem)

private theorem level_bounded (K : Body 3) {s : ℝ} (nonneg : 0 ≤ s) :
    BddBelow {x | s < sectionArea K x} ∧ BddAbove {x | s < sectionArea K x} := by
  have compact := K.isCompact.image (continuous_apply (0:Fin 3))
  have sub : {x | s < sectionArea K x} ⊆ (fun p : Point 3 => p 0) '' (K : Set (Point 3)) := by
    intro x hx
    obtain ⟨p,hp⟩ := nonempty_of_area (K := K) (x := x) (nonneg.trans_lt hx)
    exact ⟨stack x p,hp,rfl⟩
  exact ⟨compact.bddBelow.mono sub,compact.bddAbove.mono sub⟩

private theorem width_eq {A : Set ℝ} (ne : A.Nonempty) (lo : BddBelow A) (hi : BddAbove A) (cv : Convex ℝ A) :
    volume A=ENNReal.ofReal (sSup A-sInf A) := by
  have lower := measure_mono (μ := (volume : Measure ℝ)) ((cv.isConnected ne).Ioo_csInf_csSup_subset lo hi)
  have upper := measure_mono (μ := (volume : Measure ℝ)) (subset_Icc_csInf_csSup lo hi)
  exact ((Real.volume_Icc ▸ upper) : _).antisymm (Real.volume_Ioo ▸ lower)

private theorem level_width {A B R : Set ℝ} (a : A.Nonempty) (b : B.Nonempty)
    (la : BddBelow A) (ha : BddAbove A) (lb : BddBelow B) (hb : BddAbove B)
    (lr : BddBelow R) (hr : BddAbove R) (ca : Convex ℝ A) (cb : Convex ℝ B) (cr : Convex ℝ R)
    (inc : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ R) : volume A+volume B ≤ volume R := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  have r : R.Nonempty := ⟨i+j,inc i hi j hj⟩
  have top (x) (hx : x ∈ A) : sSup B ≤ sSup R-x := csSup_le ⟨j,hj⟩
    (fun y hy => by linarith only [le_csSup hr (inc x hx y hy)])
  have htop : sSup A ≤ sSup R - sSup B := csSup_le ⟨i,hi⟩ (fun x hx => by linarith only [top x hx])
  have bot (x) (hx : x ∈ A) : sInf R-x ≤ sInf B := le_csInf ⟨j,hj⟩
    (fun y hy => by linarith only [csInf_le lr (inc x hx y hy)])
  have hbot : sInf R-sInf B ≤ sInf A := le_csInf ⟨i,hi⟩ (fun x hx => by linarith only [bot x hx])
  rw [width_eq ⟨i,hi⟩ la ha ca,width_eq ⟨j,hj⟩ lb hb cb,width_eq r lr hr cr,
    ←ENNReal.ofReal_add (sub_nonneg.mpr (csInf_le_csSup la ha ⟨i,hi⟩)) (sub_nonneg.mpr (csInf_le_csSup lb hb ⟨j,hj⟩))]
  exact ENNReal.ofReal_le_ofReal (by linarith only [htop,hbot])

private def layers (K : Body 3) (h t : ℝ) := volume {x | t*h<sectionArea K x}

private theorem normalized_layers (K : Body 3) {h : ℝ} (pos : 0 < h) :
    (∫⁻ t in Ioi (0:ℝ), layers K h t)=ENNReal.ofReal h⁻¹*volume (K : Set (Point 3)) := by
  let f (x : ℝ) := sectionArea K x/h
  have layer := lintegral_eq_lintegral_meas_lt (volume : Measure ℝ)
    (f := f) (Eventually.of_forall fun _ => div_nonneg ENNReal.toReal_nonneg pos.le)
    ((section_fubini K).1.div_const h).aemeasurable
  have lvl (t) : {x | t<f x}={x | t*h<sectionArea K x} := by ext x; exact lt_div_iff₀ pos
  simp_rw [lvl] at layer
  rw [←show (∫⁻ t in Ioi (0:ℝ), volume {x | t*h < sectionArea K x})=∫⁻ t in Ioi (0:ℝ), layers K h t from rfl,←layer]
  simp_rw [f,div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr pos.le)]
  rw [lintegral_const_mul _ ((section_fubini K).1.ennreal_ofReal), (section_fubini K).2]

private theorem area_layers_add (K L : Body 3) (u v : ℝ) (pu : 0 < u) (pv : 0 < v)
    (uk : u^2=height K) (vl : v^2=height L) :
    realVolume K / u^2 + realVolume L / v^2 ≤ realVolume (K+L)/(u+v)^2 := by
  have bound {t : ℝ} (ht : 0 < t) : layers K (u^2) t+layers L (v^2) t ≤ layers (K+L) ((u+v)^2) t := by
    by_cases small : t < 1
    · let A := {x | t*u^2<sectionArea K x}
      let B := {y | t*v^2<sectionArea L y}
      let R := {z | t*(u+v)^2<sectionArea (K+L) z}
      have k := level_bounded K (mul_nonneg ht.le (sq_nonneg u))
      have l := level_bounded L (mul_nonneg ht.le (sq_nonneg v))
      have kl := level_bounded (K+L) (mul_nonneg ht.le (sq_nonneg (u+v)))
      have kpos := sq_pos_of_pos pu
      have lpos := sq_pos_of_pos pv
      apply level_width (R := R) (A := A) (B := B)
        (level_nonempty K (by rw [←uk]; exact (mul_lt_iff_lt_one_left kpos).mpr small))
        (level_nonempty L (by rw [←vl]; exact (mul_lt_iff_lt_one_left lpos).mpr small))
        k.1 k.2 l.1 l.2 kl.1 kl.2 (superlevel_convex _ _ (mul_nonneg ht.le kpos.le))
        (superlevel_convex _ _ (mul_nonneg ht.le lpos.le)) (superlevel_convex _ _ (mul_nonneg ht.le (sq_nonneg _)))
      intro x hx y hy
      have left := Real.sqrt_lt_sqrt (mul_nonneg ht.le kpos.le) hx
      have right := Real.sqrt_lt_sqrt (mul_nonneg ht.le lpos.le) hy
      rw [Real.sqrt_mul ht.le,Real.sqrt_sq pu.le] at left
      rw [Real.sqrt_mul ht.le,Real.sqrt_sq pv.le] at right
      have both := sqrt_add K L x y ((mul_nonneg ht.le kpos.le).trans_lt hx) ((mul_nonneg ht.le lpos.le).trans_lt hy)
      have h : Real.sqrt (t*(u+v)^2) < Real.sqrt (sectionArea (K+L) (x+y)) := by
        rw [Real.sqrt_mul ht.le,Real.sqrt_sq (add_nonneg pu.le pv.le),mul_add]
        exact (add_lt_add left right).trans_le both
      exact lt_of_not_ge (fun no => (not_lt_of_ge (Real.sqrt_le_sqrt no)) h)
    · have empty (P : Body 3) (a : ℝ) (pa : 0 ≤ a) (eq : a=height P) : layers P a t=0 := by
        have e : {x | t*a < sectionArea P x} = ∅ := by
          apply Set.eq_empty_iff_forall_not_mem.mpr
          intro x
          exact not_lt_of_ge ((le_height P x).trans (by rw [←eq]; exact le_mul_of_one_le_left pa (le_of_not_gt small)))
        simp [layers,e]
      simp [empty K (u^2) (sq_nonneg _) uk,empty L (v^2) (sq_nonneg _) vl]
  have total := lintegral_mono_ae (μ := (volume : Measure ℝ).restrict (Ioi 0))
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => bound ht)
  have meas : Measurable (layers K (u^2)) := Antitone.measurable
    (fun s t st => measure_mono (fun x h => lt_of_le_of_lt (mul_le_mul_of_nonneg_right st (sq_nonneg _)) h))
  rw [lintegral_add_left meas,normalized_layers K (sq_pos_of_pos pu),normalized_layers L (sq_pos_of_pos pv),
    normalized_layers (K+L) (sq_pos_of_pos (add_pos pu pv))] at total
  have fin (B : Body 3) (r : ℝ) : ENNReal.ofReal r * volume (B : Set (Point 3)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top B.isCompact.measure_ne_top
  have le := ENNReal.toReal_mono (fin _ _) total
  rw [ENNReal.toReal_add (fin _ _) (fin _ _)] at le
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _)),realVolume,div_eq_inv_mul] using le


/-- The equal-weight, quasiconcave form of the three-dimensional
Brunn–Minkowski inequality. Works also for sets of zero volume. -/
theorem spatial_midpoint_volume (K L : Body 3) :
    8*min (realVolume K) (realVolume L) ≤ realVolume (K+L) := by
  by_cases pk : 0 < realVolume K
  swap
  · have z := le_antisymm (le_of_not_gt pk) ENNReal.toReal_nonneg
    rw [z,min_eq_left (show 0 ≤ realVolume L from ENNReal.toReal_nonneg),mul_zero]; exact ENNReal.toReal_nonneg
  by_cases pl : 0 < realVolume L
  swap
  · have z := le_antisymm (le_of_not_gt pl) ENNReal.toReal_nonneg
    rw [z,min_eq_right (show 0 ≤ realVolume K from ENNReal.toReal_nonneg),mul_zero]; exact ENNReal.toReal_nonneg
  let u := Real.sqrt (height K)
  let v := Real.sqrt (height L)
  have pu : 0 < u := Real.sqrt_pos.mpr (height_pos K pk)
  have pv : 0 < v := Real.sqrt_pos.mpr (height_pos L pl)
  have comp := (le_div_iff₀ (sq_pos_of_pos (add_pos pu pv))).mp
    (area_layers_add K L u v pu pv (Real.sq_sqrt (height_pos K pk).le) (Real.sq_sqrt (height_pos L pl).le))
  let M := min (realVolume K) (realVolume L)
  have geom : 8 ≤ ((1:ℝ)/u^2+1/v^2)*(u+v)^2 := by
    field_simp
    apply (le_div_iff₀ (mul_pos (sq_pos_of_pos pu) (sq_pos_of_pos pv))).mpr
    nlinarith only [mul_nonneg (sq_nonneg (u-v)) (show 0 ≤ u^2+4*u*v+v^2 by positivity)]
  have minPos : 0 ≤ M := le_min pk.le pl.le
  have le : M*(1/u^2+1/v^2) ≤ realVolume K/u^2+realVolume L/v^2 := by
    rw [mul_add,mul_one_div,mul_one_div]
    exact add_le_add (div_le_div_of_nonneg_right (min_le_left ..) (sq_nonneg _))
      (div_le_div_of_nonneg_right (min_le_right ..) (sq_nonneg _))
  calc
    _ = M*8 := mul_comm .. 
    _ ≤ M*((1/u^2+1/v^2)*(u+v)^2) := mul_le_mul_of_nonneg_left geom minPos
    _ = (M*(1/u^2+1/v^2))*(u+v)^2 := (mul_assoc ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right le (sq_nonneg _)).trans comp

end SpatialSlices
end AFEquality
