import AFEquality.PlanarMixedPositive
import AFEquality.AreaFromFacets
import AFEquality.PolygonSupportLocality

open MeasureTheory Set Filter
open scoped Topology BigOperators NNReal ENNReal Pointwise
noncomputable section
namespace AFEquality

private def stack : ℝ × Point 2 →ₗ[ℝ] Point 3 :=
  LinearMap.pi (Fin.cons (LinearMap.fst ℝ ℝ (Point 2))
    (fun i => (LinearMap.proj i).comp (LinearMap.snd ℝ ℝ (Point 2))))

private theorem stack_apply (a : ℝ) (x : Point 2) : stack (a,x)=Fin.cons a x := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- The cylinder [0,t] times X in the original coordinate volume model. -/
def planarCylinder (t : ℝ≥0) (X : Body 2) : Body 3 where
  carrier := stack '' (Icc 0 (t:ℝ) ×ˢ (X : Set (Point 2)))
  convex' := ((convex_Icc _ _).prod X.convex).linear_image stack
  isCompact' := (isCompact_Icc.prod X.isCompact).image stack.continuous_of_finiteDimensional
  nonempty' := ((nonempty_Icc.mpr t.property).prod X.nonempty).image _

private theorem cylinder_mem (t : ℝ≥0) (X : Body 2) (z : Point 3) :
    z ∈ planarCylinder t X ↔ z 0 ∈ Icc 0 (t:ℝ) ∧ (fun i => z i.succ) ∈ X := by
  constructor
  · rintro ⟨⟨a,x⟩,⟨ha,hx⟩,rfl⟩
    simpa only [stack_apply,Fin.cons_zero,Fin.cons_succ] using And.intro ha hx
  · rintro ⟨h0,ht⟩
    refine ⟨(z 0,fun i => z i.succ),⟨h0,ht⟩,?_⟩
    rw [stack_apply]
    funext i; exact Fin.cases rfl (fun _ => rfl) i

private theorem cylinder_add_flat (t : ℝ≥0) (X Y : Body 2) :
    planarCylinder t X + planarCylinder 0 Y = planarCylinder t (X+Y) := by
  ext z
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨h0,hx⟩ := (cylinder_mem ..).mp ha
    obtain ⟨b0,hy⟩ := (cylinder_mem ..).mp hb
    have zero : b 0=0 := b0.2.antisymm b0.1
    apply (cylinder_mem ..).mpr
    exact ⟨by simpa [zero] using h0,_,hx,_,hy,rfl⟩
  · intro hz
    obtain ⟨h0,x,hx,y,hy,eq⟩ := (cylinder_mem ..).mp hz
    refine ⟨stack (z 0,x),⟨_,⟨h0,hx⟩,rfl⟩,stack (0,y),⟨_,⟨by simp,hy⟩,rfl⟩,?_⟩
    simp only [stack_apply]
    funext i
    refine Fin.cases (by simp) (fun j => ?_) i
    exact congrFun eq j

theorem planarCylinder_volume (t : ℝ≥0) (X : Body 2) :
    realVolume (planarCylinder t X) = (t:ℝ)*realVolume X := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have desc : (planarCylinder t X : Set (Point 3)) = e ⁻¹' (Icc 0 (t:ℝ) ×ˢ (X : Set (Point 2))) := by
    ext z
    change z ∈ planarCylinder t X ↔ _
    rw [cylinder_mem]
    change _ ↔ z 0 ∈ _ ∧ (fun i => z ((0 : Fin 3).succAbove i)) ∈ X
    simp only [Fin.zero_succAbove]
  have mp := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  unfold realVolume
  rw [desc,mp.measure_preimage ((measurableSet_Icc.prod X.isCompact.measurableSet).nullMeasurableSet)]
  change ((volume.prod volume) (_ ×ˢ _)).toReal=_
  rw [Measure.prod_prod,ENNReal.toReal_mul]
  change volume.real (Icc 0 (t:ℝ))*_=_
  exact congrArg (fun x : ℝ => x*(volume (X : Set (Point 2))).toReal)
    (by simp)

/-- The three-dimensional polarization with a perpendicular unit segment is
one third of the planar mixed area, including degenerate planar bodies. -/
theorem vertical_segment_mixed (C : Fin 0 → Body 2) (X Z : Body 2) :
    3*mixedQ (m := 1) (fun _ => planarCylinder 1 0) (planarCylinder 0 X) (planarCylinder 0 Z)
      = mixedQ C X Z := by
  have z3 : realVolume (0 : Body 3)=0 := by change (volume ({0}:Set (Point 3))).toReal=0; simp
  have z2 : realVolume (0 : Body 2)=0 := by change (volume ({0}:Set (Point 2))).toReal=0; simp
  rw [planar_polarization C]
  conv_lhs => unfold mixedQ
  rw [show (Finset.univ : Finset (Fin 1))={0} by decide]
  rw [show ({0} : Finset (Fin 1)).powerset={∅,{0}} by decide]
  rw [Finset.sum_insert (show (∅ : Finset (Fin 1)) ∉ ({ {0} } : Finset (Finset (Fin 1))) by decide),Finset.sum_singleton]
  simp only [Finset.sum_empty,Finset.sum_singleton,Finset.card_empty,Finset.card_singleton,zero_add]
  simp [cylinder_add_flat,planarCylinder_volume,z2,z3,Nat.factorial]
  ring

private def horiz (u : Dir 3) : Point 2 := fun i => u.val i.succ
private def radius (u : Dir 3) : ℝ := Real.sqrt (dot (horiz u) (horiz u))
private theorem radius_sq (u : Dir 3) : (radius u)^2=dot (horiz u) (horiz u) :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
private theorem radius_cont : Continuous radius := by
  apply Real.continuous_sqrt.comp
  exact continuous_finset_sum _ (fun i _ => ((continuous_apply i.succ).comp continuous_subtype_val).mul
    ((continuous_apply i.succ).comp continuous_subtype_val))
private def projected (u : Dir 3) : Dir 2 :=
  if z : radius u=0 then axisRay 0 else
    ⟨(radius u)⁻¹ • horiz u,by
      have hp := radius_sq u
      calc
        _ = (radius u)⁻¹ * (radius u)⁻¹ * dot (horiz u) (horiz u) := by
          simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = 1 := by rw [←hp]; field_simp; ring⟩

private theorem projected_measurable : Measurable projected := by
  apply Measurable.subtype_mk
  have fn (u) : (projected u).val =
      if radius u=0 then (axisRay (0 : Fin 2)).val else (radius u)⁻¹ • horiz u := by
    by_cases z : radius u=0 <;> simp [projected,z]
  change Measurable (fun u => (projected u).val)
  simp_rw [fn]
  apply Measurable.ite (isClosed_eq radius_cont continuous_const).measurableSet measurable_const
  apply radius_cont.measurable.inv.smul
  exact measurable_pi_lambda _ (fun i => (measurable_pi_apply i.succ).comp measurable_subtype_coe)

private theorem horizontal_factor (u : Dir 3) : horiz u = radius u • (projected u).val := by
  by_cases z : radius u=0
  · rw [z,zero_smul]
    have hs := radius_sq u
    rw [z,zero_pow (by decide : 2 ≠ 0)] at hs
    funext i
    have le : horiz u i * horiz u i ≤ dot (horiz u) (horiz u) :=
      Finset.single_le_sum (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    change horiz u i=0
    nlinarith only [hs,le,sq_nonneg (horiz u i)]
  · simp [projected,z,smul_smul]

private theorem flat_support (X : Body 2) (u : Dir 3) :
    supportFn (planarCylinder 0 X) u=radius u*supportFn X (projected u) := by
  have eval (x : Point 2) : dot u.val (stack (0,x)) = radius u * dot (projected u).val x := by
    rw [stack_apply]
    change (∑ i : Fin 3, u.val i*(Fin.cons (α := fun _ : Fin 3 => ℝ) (0:ℝ) x i))=_
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,mul_zero,zero_add]
    change dot (horiz u) x=_
    rw [horizontal_factor]
    simp [dot,Finset.mul_sum,mul_assoc]
    ring
  have flip (v : Dir 2) (x : Point 2) : dot v.val x=dot x v.val := by simp only [dot,mul_comm]
  apply le_antisymm
  · apply csSup_le ((planarCylinder 0 X).nonempty.image _)
    rintro _ ⟨_,⟨⟨s,x⟩,⟨hs,hx⟩,rfl⟩,rfl⟩
    have eq : s=0 := hs.2.antisymm hs.1
    change dot u.val (stack (s,x)) ≤ _
    rw [eq,eval,flip]
    exact mul_le_mul_of_nonneg_left (point_le_support X x hx _) (Real.sqrt_nonneg _)
  · obtain ⟨x,hx⟩ := (exposedFaceBody (projected u) X).nonempty
    obtain ⟨inside,eq⟩ := (mem_exposedFaceBody ..).mp hx
    have high := point_le_support (planarCylinder 0 X) (stack (0,x)) ⟨_,⟨by simp,inside⟩,rfl⟩ u
    rw [show dot (stack (0,x)) u.val=dot u.val (stack (0,x)) by simp only [dot,mul_comm],eval,eq] at high
    exact high

/-- Project the three-dimensional measure with a perpendicular unit segment.
The horizontal length weight kills the poles, where the fallback direction is arbitrary. -/
theorem planar_area_of_spatial (spatial : areaFamily (m := 1) (fun _ => planarCylinder 1 0))
    (C : Fin 0 → Body 2) : areaFamily C := by
  intro Z
  let μ := (spatial (planarCylinder 0 Z)).choose
  have rep : representsArea (m := 1) (fun _ => planarCylinder 1 0) (planarCylinder 0 Z) μ :=
    (spatial (planarCylinder 0 Z)).choose_spec
  letI := rep.1
  let r (u : Dir 3) : ℝ≥0 := ⟨radius u,Real.sqrt_nonneg _⟩
  have mr : Measurable r := radius_cont.measurable.subtype_mk
  let ν := μ.withDensity (fun u => (r u : ℝ≥0∞))
  have finite : IsFiniteMeasure ν := by
    have bound (u : Dir 3) : r u ≤ 1 := by
      have e := u.property
      change (∑ i, u.val i*u.val i)=1 at e
      rw [Fin.sum_univ_succ] at e
      change radius u ≤ 1
      nlinarith only [show u.val 0*u.val 0+dot (horiz u) (horiz u)=1 from e,
        radius_sq u,mul_self_nonneg (u.val 0),sq_nonneg (radius u-1)]
    have le : ν ≤ μ := (withDensity_mono (μ := μ) (g := 1)
      (Eventually.of_forall (fun u => (show (r u : ℝ≥0∞) ≤ 1 from by exact_mod_cast bound u)))).trans_eq withDensity_one
    exact ⟨(le univ).trans_lt (measure_lt_top μ univ)⟩
  letI := finite
  refine ⟨(2:ℝ≥0) • Measure.map projected ν,inferInstance,fun X => ?_⟩
  change (∫ v, supportFn X v ∂(((2:ℝ≥0):ℝ≥0∞) • Measure.map projected ν))=_
  rw [integral_smul_measure,integral_map projected_measurable.aemeasurable
    (supportFn_continuous X).aestronglyMeasurable]
  change (2:ℝ) * (∫ u, supportFn X (projected u) ∂μ.withDensity (fun u => (r u : ℝ≥0∞)))=_
  rw [integral_withDensity_eq_integral_smul mr]
  change 2*(∫ u, radius u*supportFn X (projected u) ∂μ)=_
  simp_rw [←flat_support]
  rw [rep.2,←vertical_segment_mixed C X Z]
  norm_num

end AFEquality
