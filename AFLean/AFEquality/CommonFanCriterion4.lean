import AFEquality.TwoFacetSteps4

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AFEquality
open supportDifferences

/-- Input for a fixed terminal body: its actual area is concentrated on a
basis of directions and one further direction. A four-simplex has this property. -/
structure FacetTerminal4 (T : Body 4) where
  normals : Fin 4 → Dir 4
  extra : Dir 4
  basis : Basis (Fin 4) ℝ (Point 4)
  basisNormals : ∀ i, basis i = (normals i).val
  carried : ∀ u ∈ measureSupport (actualMixedArea4 T T T), u=extra ∨ ∃ i, u=normals i
  positive : 0 < mixedQ (m := 2) ![T,T] T T

/-- Raw finite geometric data. The number of facet normals and interpolation
operator are allowed to change at every Hausdorff approximation index. -/
structure CommonFacetData4 (P : BodyTuple4) (T : Body 4) where
  count : ℕ
  normals : Fin count → Dir 4
  interp : (Fin count → ℝ) →ₗ[ℝ] supportDifferences 4
  first : FacetInputs4 P.1 P.2.1 T normals interp
  second : FacetInputs4 P.2.1 T T normals interp
  testK : first.good P.2.2.1
  testL : first.good P.2.2.2

theorem CommonFacetData4.estimate {P : BodyTuple4} {T : Body 4} (s : CommonFacetData4 P T)
    (term : FacetTerminal4 T) (af : ∀ A G, ordinaryAF4 A G) (a : ℝ) :
    ∃ v, axisFit4 P a T v ≤ (476 / mixedQ (m := 2) ![T,T] T T) *
      mixedQ (tupleRefs4 P) T T * Real.sqrt (axisDefect4 P a T) := by
  let k := fun i => supportFn P.2.2.1 (s.normals i)
  let l := fun i => supportFn P.2.2.2 (s.normals i)
  have exactFit : s.interp (k-a • l) = tupleSupportDiff4 P a := by
    rw [map_sub,map_smul,s.first.realize _ s.testK,s.first.realize _ s.testL]
  have pos := term.positive.trans_le (mixedQ_references_mono4 T T s.first.geometry.nested s.second.geometry.nested)
  change 0 < mixedQ (tupleRefs4 P) T T at pos
  have axis : pairForm4 P.1 P.2.1 (tupleSupportDiff4 P a) (ofBody T) =
      mixedQ (tupleRefs4 P) P.2.2.1 T - a*mixedQ (tupleRefs4 P) P.2.2.2 T := by
    simp only [tupleSupportDiff4,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,areaFamily.form_body_body]
  have energy : facetEnergy4 P.1 P.2.1 T (tupleSupportDiff4 P a) = Real.sqrt (axisDefect4 P a T) := by
    unfold facetEnergy4 energySq axisDefect4
    congr 1
    dsimp only
    rw [axis,tuple_form_diagonal4,areaFamily.form_body_body]
    change mixedQ (tupleRefs4 P) T T * _ = _
    field_simp [pos.ne']
  obtain ⟨v,hv⟩ := two_facet_steps4 P.1 P.2.1 T s.normals s.interp s.first s.second af
    term.positive term.normals term.extra term.basis term.basisNormals term.carried (k-a • l)
  rw [exactFit,energy] at hv
  refine ⟨v,?_⟩
  rw [axisFit4_eq_moment]
  exact hv.trans_eq (by ring)

theorem common_fan_radical_fit4 {P : BodyTuple4} {Pj : ℕ → BodyTuple4} (T : Body 4)
    (term : FacetTerminal4 T) (af : ∀ A G, ordinaryAF4 A G)
    (lim : Tendsto Pj atTop (𝓝 P)) (s : ∀ j, CommonFacetData4 (Pj j) T)
    (hc : (interior (P.1 : Set (Point 4))).Nonempty)
    (hd : (interior (P.2.1 : Set (Point 4))).Nonempty)
    (a : ℝ) (rad : ∀ Z, mixedQ (tupleRefs4 P) P.2.2.1 Z = a*mixedQ (tupleRefs4 P) P.2.2.2 Z) :
    ∃ w, fits P.2.2.1 P.2.2.2 (actualMixedArea4 P.1 P.2.1 standardBall4.val) a w := by
  have qlim := ((tupleMixedQ_continuous4 (continuous_const (y := T))
    (continuous_const (y := T))).tendsto P).comp lim
  have low : mixedQ (m := 2) ![T,T] T T ≤ mixedQ (tupleRefs4 P) T T :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds qlim (fun j =>
      mixedQ_references_mono4 T T (s j).first.geometry.nested (s j).second.geometry.nested)
  choose v small using fun j => (s j).estimate term af a
  obtain ⟨w,hw,_⟩ := fixed_axis_radical_limit4 lim hc hd a rad T (term.positive.trans_le low)
    _ v (Eventually.of_forall fun j => af (Pj j).1 (Pj j).2.1) (Eventually.of_forall small)
  exact ⟨w,hw⟩

/-- Positive mixed-volume branch of the four-dimensional conjecture, reduced
to ordinary AF plus a common-fan approximation with classical face identities.
The premises do not include a near-equality bound, a resolvent or a fitted translation. -/
theorem loritz4_of_common_fan_data {P : BodyTuple4} {Pj : ℕ → BodyTuple4} (T : Body 4)
    (term : FacetTerminal4 T) (af : ∀ A G, ordinaryAF4 A G)
    (lim : Tendsto Pj atTop (𝓝 P)) (s : ∀ j, CommonFacetData4 (Pj j) T)
    (hc : (interior (P.1 : Set (Point 4))).Nonempty)
    (hd : (interior (P.2.1 : Set (Point 4))).Nonempty)
    (pos : 0 < mixedQ (tupleRefs4 P) P.2.2.1 P.2.2.2) :
    let q := mixedQ (tupleRefs4 P)
    let K := P.2.2.1
    let L := P.2.2.2
    q K L^2 = q K K*q L L ↔ ∃ (a : ℝ) (v : Point 4), 0 < a ∧
      fits K L (actualMixedArea4 P.1 P.2.1 standardBall4.val) a v := by
  intro q K L
  constructor
  · intro eq
    have ll : 0 < q L L := by
      rcases eq_or_lt_of_le (areaFamily.nonneg_body _ (pairArea4 P.1 P.2.1) L L) with h|h
      · change 0=q L L at h
        rw [←h,mul_zero] at eq
        exact False.elim ((sq_pos_of_pos pos).ne' eq)
      · exact h
    let a := q K L/q L L
    obtain ⟨ha,h₁,h₂⟩ := normalizeEquality _ _ _ pos ll eq
    let Q := pairForm4 P.1 P.2.1
    let z := tupleSupportDiff4 P a
    have pr : 0 < Q (ofBody L) (ofBody L) := by simpa only [Q,areaFamily.form_body_body] using ll
    have ortho : Q z (ofBody L) = 0 := by
      change pairForm4 P.1 P.2.1 (ofBody K - a • ofBody L) (ofBody L) = 0
      simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,areaFamily.form_body_body]
      exact h₁
    have null : Q z z = 0 := (tuple_form_diagonal4 P a).trans h₂
    have rad (Z : Body 4) : mixedQ (tupleRefs4 P) K Z = a*mixedQ (tupleRefs4 P) L Z := by
      have zero := radical_of_normalized Q (areaFamily.form_sym _ _) (ofBody L) pr
        (areaFamily.primitive_of_AF _ _ (af P.1 P.2.1) L ll) z ortho null (ofBody Z)
      apply sub_eq_zero.mp
      simpa only [z,Q,tupleSupportDiff4,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
        smul_eq_mul,areaFamily.form_body_body] using zero
    obtain ⟨w,fit⟩ := common_fan_radical_fit4 T term af lim s hc hd a rad
    exact ⟨a,w,ha,fit⟩
  · rintro ⟨a,v,_,fit⟩
    exact equality_of_fit4 _ _ _ _ a v fit

end AFEquality
