import AFEquality.FacetPrismVolume
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Convex.Join

open MeasureTheory Set Filter
open scoped Pointwise ENNReal Topology
noncomputable section
namespace AFEquality

/-- A pyramid with apex at the origin is the union of the radial segments to its base. -/
theorem origin_pyramid_description {n : ℕ} (T : Body n) :
    (bodyHull (pointBody 0) T : Set (Point n)) =
      (fun p : ℝ × Point n => p.1 • p.2) '' (Icc 0 1 ×ˢ (T : Set (Point n))) := by
  let f : ℝ × Point n → Point n := fun p => p.1 • p.2
  have compact : IsCompact (f '' (Icc 0 1 ×ˢ (T : Set (Point n)))) :=
    (isCompact_Icc.prod T.isCompact).image (continuous_fst.smul continuous_snd)
  change closure (convexHull ℝ (({0} : Set (Point n)) ∪ (T : Set _)))=_
  rw [singleton_union,convexHull_insert T.nonempty,T.convex.convexHull_eq,convexJoin_singleton_left]
  suffices h : (⋃ y ∈ (T : Set (Point n)), segment ℝ 0 y) = f '' (Icc 0 1 ×ˢ (T : Set _)) by
    rw [h,compact.isClosed.closure_eq]
  ext x
  simp only [mem_iUnion,segment_eq_image,smul_zero,zero_add,mem_image]
  constructor
  · rintro ⟨y,hy,t,ht,rfl⟩
    exact ⟨(t,y),⟨ht,hy⟩,rfl⟩
  · rintro ⟨⟨t,y⟩,h,rfl⟩
    exact ⟨y,h.2,t,h.1,rfl⟩

private theorem sheet_membership {n : ℕ} {w : Dir (n+1)} (F : FacetFrame w)
    (T : Body (n+1)) {b : ℝ} (hb : 0 < b) (level : ∀ p ∈ T, dot w.val p=b)
    (x : ℝ) (y : Point n) :
    x • w.val+F.lift y ∈ bodyHull (pointBody 0) T ↔
      x ∈ Icc 0 b ∧ y ∈ (x/b) • (chartBody F.projection T : Set (Point n)) := by
  have rec (p : Point (n+1)) (hp : p ∈ T) :
      p=b • w.val+F.lift (F.projection p) := by rw [F.reconstruct,level p hp]; abel
  change (x • w.val+F.lift y) ∈ (bodyHull (pointBody 0) T : Set (Point (n+1))) ↔ _
  rw [origin_pyramid_description]
  constructor
  · rintro ⟨⟨s,p⟩,⟨hs,hp⟩,eq⟩
    change s • p=x • w.val+F.lift y at eq
    have h := congrArg (normalLinear w.val) eq
    simp only [map_smul,map_add,normalLinear_apply,smul_eq_mul,level p hp,w.property,
      F.tangent,mul_one,add_zero] at h
    have rat : x/b=s := (div_eq_iff hb.ne').mpr (by linarith only [h])
    refine ⟨⟨by nlinarith only [mul_nonneg hs.1 hb.le,h],by nlinarith only [hs.2,h,hb]⟩,?_⟩
    rw [rat]
    refine ⟨F.projection p,⟨p,hp,rfl⟩,?_⟩
    have proj : F.lift (s • F.projection p)=F.lift y := by
      rw [rec p hp,smul_add,smul_smul,h] at eq
      simpa only [map_smul] using add_left_cancel eq
    simpa only [F.rightInv] using congrArg F.projection proj
  · rintro ⟨hx,q,⟨p,hp,rfl⟩,rfl⟩
    refine ⟨(x/b,p),⟨⟨div_nonneg hx.1 hb.le,(div_le_one hb).mpr hx.2⟩,hp⟩,?_⟩
    change (x/b) • p=x • w.val+F.lift ((x/b) • F.projection p)
    conv_lhs => rw [rec p hp]
    rw [smul_add,smul_smul,div_mul_cancel₀ _ hb.ne',map_smul]


private theorem section_power_integral (n : ℕ) {b : ℝ} (hb : 0<b) :
    (∫⁻ x in Icc 0 b, ENNReal.ofReal ((x/b)^n))=ENNReal.ofReal (b/(n+1)) := by
  have con : Continuous (fun x : ℝ => (x/b)^n) := (continuous_id.div_const b).pow n
  rw [←ofReal_integral_eq_lintegral_ofReal (con.continuousOn.integrableOn_compact isCompact_Icc)]
  · congr 1
    simp_rw [div_pow]
    rw [integral_div,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hb.le,integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,pow_succ]
    field_simp
    ring
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
    exact pow_nonneg (div_nonneg hx.1 hb.le) n

/-- Euclidean volume of the convex hull of the origin and a compact convex base
in a hyperplane at positive distance. The base may have empty relative interior. -/
theorem facet_pyramid_volume {n : ℕ} {w : Dir (n+1)} (F : FacetFrame w) (T : Body (n+1))
    {b : ℝ} (hb : 0 < b) (level : ∀ p ∈ T, dot w.val p=b) :
    realVolume (bodyHull (pointBody 0) T) = (b/(n+1))*realVolume (chartBody F.projection T) := by
  classical
  let K := bodyHull (pointBody 0) T
  let P := chartBody F.projection T
  let g (p : ℝ × Point n) := p.1 • w.val+F.lift p.2
  let S := g ⁻¹' (K : Set (Point (n+1)))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have mp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have split : g = (fun z : Point (n+1) => z 0 • w.val+F.lift (fun i => z i.succ)) ∘ e.symm := by
    funext p
    have he (i : Fin n) : (e.symm p) i.succ=p.2 i := by
      change (0 : Fin (n+1)).insertNth (α := fun _ => ℝ) p.1 p.2 i.succ=_
      rw [←Fin.zero_succAbove i,Fin.insertNth_apply_succAbove]
    change p.1 • w.val+F.lift p.2=(e.symm p) 0 • w.val+F.lift (fun i => (e.symm p) i.succ)
    exact congrArg (fun y => p.1 • w.val+F.lift y) (funext he).symm
  have m : MeasurePreserving g volume volume := split ▸ (facet_frame_measurePreserving F).comp mp
  have sm : MeasurableSet S := m.measurable K.isCompact.measurableSet
  have vol := m.measure_preimage K.isCompact.measurableSet.nullMeasurableSet
  change ((volume : Measure ℝ).prod volume) S=volume (K : Set (Point (n+1))) at vol
  rw [Measure.prod_apply sm] at vol
  let density (x : ℝ) := ENNReal.ofReal ((x/b)^n)*volume (P : Set (Point n))
  have fiber (x : ℝ) : volume (Prod.mk x ⁻¹' S)=(Icc 0 b).indicator density x := by
    by_cases hx : x ∈ Icc 0 b
    · have seteq : Prod.mk x ⁻¹' S=(x/b) • (P : Set (Point n)) := by
        ext y
        exact (sheet_membership F T hb level x y).trans (and_iff_right hx)
      rw [seteq,indicator_of_mem hx,Measure.addHaar_smul_of_nonneg volume (div_nonneg hx.1 hb.le),
        Module.finrank_fin_fun]
    · have seteq : Prod.mk x ⁻¹' S=∅ := by
        ext y
        exact (sheet_membership F T hb level x y).trans (by simp [hx])
      rw [seteq,measure_empty,indicator_of_not_mem hx]
  simp_rw [fiber] at vol
  rw [lintegral_indicator measurableSet_Icc] at vol
  change (∫⁻ x in Icc 0 b, ENNReal.ofReal ((x/b)^n)*volume (P : Set (Point n)))=_ at vol
  rw [lintegral_mul_const' _ _ P.isCompact.measure_ne_top,section_power_integral n hb] at vol
  change (volume (K : Set (Point (n+1)))).toReal=_ 
  rw [←vol,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ b/(n+1))]
  rfl

end AFEquality
