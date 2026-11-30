import AFEquality.PolytopeFaceSum4

open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal NNReal
noncomputable section
namespace AFEquality

private def axis4 : Dir 4 := axisRay 0
private abbrev frame := euclideanFacetFrame axis4
private abbrev lifted (K : Body 3) := chartBody frame.lift K
private abbrev vertical := normalSegment axis4.val

private theorem lower_back (K : Body 3) : chartBody frame.projection (lifted K)=K := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,eq⟩; rw [frame.rightInv] at eq; exact eq ▸ hy
  · intro hx; exact ⟨_,⟨x,hx,rfl⟩,frame.rightInv x⟩

private theorem mixed_lift (R X Y : Body 3) :
    4*mixedQ (m := 2) ![vertical,lifted R] (lifted X) (lifted Y)=
      mixedQ (m := 1) (fun _ => R) X Y := by
  have level (K : Body 3) : ∃ b : ℝ, ∀ x ∈ lifted K, dot axis4.val x=b :=
    ⟨0,fun _ ⟨y,_,e⟩ => e ▸ frame.tangent y⟩
  have prism := mixed_normal_prism4 axis4 (lifted Y) (lifted R) (lifted X) (level Y) (level R) (level X)
  simp only [lower_back] at prism
  have rows : Function.update ![vertical,lifted R] (0 : Fin 2) (lifted Y)=![lifted Y,lifted R] := by
    funext i; fin_cases i <;> simp
  rw [mixedQ_comm (m := 2) ![vertical,lifted R] (lifted X) (lifted Y),
    mixedQ_swap_slot (m := 2) ![vertical,lifted R] 0 (lifted Y) (lifted X),rows]
  exact prism

private def horizontal (u : Dir 4) : Point 3 := frame.projection u.val
private def weight (u : Dir 4) := Real.sqrt (dot (horizontal u) (horizontal u))
private theorem weight_sq (u : Dir 4) : (weight u)^2=dot (horizontal u) (horizontal u) :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
private theorem horizontal_cont : Continuous horizontal := frame.projection.continuous.comp continuous_subtype_val
private theorem weight_cont : Continuous weight := Real.continuous_sqrt.comp (continuous_finset_sum _ (fun i _ =>
  ((continuous_apply i).comp horizontal_cont).mul ((continuous_apply i).comp horizontal_cont)))
private def sphereProjection (u : Dir 4) : Dir 3 :=
  if z : weight u=0 then axisRay 0 else
    ⟨(weight u)⁻¹ • horizontal u,by
      calc
        _ = (weight u)⁻¹ * (weight u)⁻¹ * dot (horizontal u) (horizontal u) := by
          simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = 1 := by rw [←weight_sq u]; field_simp; ring⟩
private theorem projection_measurable : Measurable sphereProjection := by
  apply Measurable.subtype_mk
  have val (u) : (sphereProjection u).val =
      if weight u=0 then (axisRay (0 : Fin 3)).val else (weight u)⁻¹ • horizontal u := by
    by_cases z : weight u=0 <;> simp [sphereProjection,z]
  change Measurable (fun u => (sphereProjection u).val)
  simp_rw [val]
  exact Measurable.ite (isClosed_eq weight_cont continuous_const).measurableSet measurable_const
    (weight_cont.measurable.inv.smul horizontal_cont.measurable)

private theorem split_horizontal (u : Dir 4) : horizontal u=weight u • (sphereProjection u).val := by
  by_cases z : weight u=0
  · rw [z,zero_smul]
    have hs := weight_sq u
    rw [z,zero_pow (by decide : 2 ≠ 0)] at hs
    funext i
    have le : horizontal u i*horizontal u i ≤ dot (horizontal u) (horizontal u) :=
      Finset.single_le_sum (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    change horizontal u i=0
    nlinarith only [hs,le,sq_nonneg (horizontal u i)]
  · simp [sphereProjection,z,smul_smul]

private theorem flat_dot (u : Dir 4) (x : Point 3) : dot u.val (frame.lift x)=dot (horizontal u) x := by
  have flip (a b : Point 4) : dot a b=dot b a := by simp only [dot,mul_comm]
  rw [←frame.isometry]
  change dot u.val (frame.lift x)=dot (frame.lift (frame.projection u.val)) (frame.lift x)
  have ortho : normalLinear (frame.lift x) axis4.val=0 := by
    rw [normalLinear_apply,flip]; exact frame.tangent x
  rw [frame.reconstruct,flip (u.val-_) (frame.lift x),←normalLinear_apply (frame.lift x) (u.val-_),
    map_sub,map_smul,ortho,smul_zero,sub_zero,normalLinear_apply]
  exact flip ..

private theorem lift_support (X : Body 3) (u : Dir 4) :
    supportFn (lifted X) u=weight u*supportFn X (sphereProjection u) := by
  have eval (x : Point 3) : dot u.val (frame.lift x)=weight u*dot (sphereProjection u).val x := by
    rw [flat_dot,split_horizontal]; simp [dot,Finset.mul_sum,mul_assoc]
  have flip {n : ℕ} (a b : Point n) : dot a b=dot b a := by simp only [dot,mul_comm]
  apply le_antisymm
  · apply csSup_le ((lifted X).nonempty.image _)
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change dot u.val (frame.lift x) ≤ _
    rw [eval,flip (sphereProjection u).val x]
    exact mul_le_mul_of_nonneg_left (point_le_support X _ hx _) (Real.sqrt_nonneg _)
  · obtain ⟨x,hx⟩ := (exposedFaceBody (sphereProjection u) X).nonempty
    obtain ⟨inside,eq⟩ := (mem_exposedFaceBody ..).mp hx
    have h := point_le_support (lifted X) (frame.lift x) ⟨x,inside,rfl⟩ u
    rw [flip,eval,eq] at h
    exact h

/-- Unconditional positive area representation in three dimensions,
obtained from the constructed four-dimensional measure by projection. -/
theorem spatial_area_unconditional (C : Fin 1 → Body 3) : areaFamily C := by
  intro Z
  let R := C 0
  have rows : C=fun _ => R := by funext i; exact Subsingleton.elim i 0 ▸ rfl
  let μ := actualMixedArea4 vertical (lifted R) (lifted Z)
  have rep : representsArea (m := 2) ![vertical,lifted R] (lifted Z) μ := actualMixedArea4_represents ..
  letI := rep.1
  let r (u : Dir 4) : ℝ≥0 := ⟨weight u,Real.sqrt_nonneg _⟩
  have mr : Measurable r := weight_cont.measurable.subtype_mk
  let ν := μ.withDensity (fun u => (r u : ℝ≥0∞))
  have finite : IsFiniteMeasure ν := by
    obtain ⟨k,upper⟩ := (isCompact_range weight_cont).bddAbove
    let K : ℝ≥0 := ⟨max k 0,le_max_right ..⟩
    have le (u : Dir 4) : r u ≤ K := (upper (mem_range_self u)).trans (le_max_left ..)
    have dom : ν ≤ μ.withDensity (fun _ => (K : ℝ≥0∞)) :=
      withDensity_mono (Eventually.of_forall fun u => (show (r u:ℝ≥0∞) ≤ K from by exact_mod_cast le u))
    have finiteBound : IsFiniteMeasure (μ.withDensity (fun _ => (K : ℝ≥0∞))) := by
      rw [withDensity_const]
      change IsFiniteMeasure (K • μ)
      infer_instance
    exact ⟨(dom univ).trans_lt (measure_lt_top _ univ)⟩
  letI := finite
  refine ⟨(3:ℝ≥0) • Measure.map sphereProjection ν,inferInstance,fun X => ?_⟩
  change (∫ v, supportFn X v ∂(((3:ℝ≥0):ℝ≥0∞) • Measure.map sphereProjection ν))=_
  rw [integral_smul_measure,integral_map projection_measurable.aemeasurable (supportFn_continuous X).aestronglyMeasurable]
  change (3:ℝ)*(∫ u, supportFn X (sphereProjection u) ∂μ.withDensity (fun u => (r u : ℝ≥0∞)))=_
  rw [integral_withDensity_eq_integral_smul mr]
  change 3*(∫ u, weight u*supportFn X (sphereProjection u) ∂μ)=_
  simp_rw [←lift_support]
  rw [rep.2,rows]
  change 3*(4*mixedQ (m := 2) ![vertical,lifted R] (lifted X) (lifted Z))=3*mixedQ (fun _ => R) X Z
  rw [mixed_lift]

theorem planar_area_unconditional (C : Fin 0 → Body 2) : areaFamily C :=
  planar_area_of_spatial (spatial_area_unconditional _) C

private theorem spatial_AF_of_four (af : ∀ G : Fin 2 → Body 4, OrdinaryAF G)
    (C : Fin 1 → Body 3) : OrdinaryAF C := by
  have rows : C=fun _ => C 0 := by funext i; exact Subsingleton.elim i 0 ▸ rfl
  intro X Y
  conv_lhs => rw [rows]
  conv_rhs => rw [rows]
  rw [←mixed_lift (C 0) X X,←mixed_lift (C 0) Y Y,←mixed_lift (C 0) X Y]
  nlinarith only [af ![vertical,lifted (C 0)] (lifted X) (lifted Y)]

/-- For arbitrary full-dimensional reference bodies in R^4, the sole
external theorem is the numerical AF inequality for four finite polytopes. -/
theorem loritz_four_of_finite_AF
    (afFinite : ∀ (G : Fin 2 → Body 4) (X Y : Body 4),
      (∀ i, FiniteHull (G i)) → FiniteHull X → FiniteHull Y →
      mixedQ G X X*mixedQ G Y Y ≤ (mixedQ G X Y)^2)
    (C : Fin 2 → Body 4) (B K L : Body 4) (μ : Measure (Dir 4))
    (full : ∀ i, (interior (C i : Set (Point 4))).Nonempty)
    (ball : isUnitBall B) (rep : representsArea C B μ) (pos : 0 < mixedQ C K L) :
    mixedQ C K L^2=mixedQ C K K*mixedQ C L L ↔
      ∃ (a : ℝ) (v : Point 4), 0 < a ∧ fits K L μ a v := by
  have area (G : Fin 2 → Body 4) : areaFamily G := by
    have eq : G=![G 0,G 1] := by funext i; fin_cases i <;> rfl
    rw [eq]; exact fun X => ⟨_,actualMixedArea4_represents _ _ X⟩
  let af := ordinaryAF_of_finite_hulls afFinite
  have high := positive_diagonal_of_mixed area C K L pos
  have low := positive_diagonal_of_upper_facet spatial_area_unconditional
    (fan_face_sum_of_polytopes polytopeFaceSum_four_unconditional) high
  exact loritz_of_classical_formulas C K L B μ ball rep full area af spatial_area_unconditional
    (spatial_AF_of_four af) polytopeFaceSum_four_unconditional high low (area_support_subset_ball C (area C) (af C) B ball) pos

end AFEquality
