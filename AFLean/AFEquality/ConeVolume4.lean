import AFEquality.HomogeneousCone4
import Mathlib.Analysis.Convex.Gauge
import Mathlib.MeasureTheory.Function.Jacobian

open MeasureTheory Metric Set Filter Matrix
open scoped Topology Pointwise ENNReal
noncomputable section
namespace AFEquality

private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev coords := EuclideanSpace.equiv (Fin 4) ℝ

/-- Domain for radial change of variables in coordinate Lebesgue measure. -/
def puncturedBall4 : Set (Point 4) := coords.symm ⁻¹' (ball 0 1 \ ({0} : Set E))

theorem puncturedBall4_measurable : MeasurableSet puncturedBall4 :=
  (measurableSet_ball.diff (measurableSet_singleton _)).preimage coords.symm.continuous.measurable

theorem mem_puncturedBall4 {x : Point 4} :
    x ∈ puncturedBall4 ↔ ∃ u : Dir 4, ∃ r ∈ Ioo (0:ℝ) 1, x = r • u.val := by
  constructor
  · intro hx
    obtain ⟨hb,hn⟩ := hx
    let z : ({0}ᶜ : Set E) := ⟨coords.symm x,hn⟩
    let p := homeomorphUnitSphereProd E z
    refine ⟨dirHomeomorph 4 p.1,p.2.val,⟨p.2.property,?_⟩,?_⟩
    · exact (mem_ball_zero_iff.mp hb)
    · have h := congrArg (fun y : ({0}ᶜ : Set E) => coords y.val)
        ((homeomorphUnitSphereProd E).symm_apply_apply z)
      change coords (p.2.val • p.1.val) = x at h
      exact ((coords.map_smul _ _).symm.trans h).symm
  · rintro ⟨u,r,hr,rfl⟩
    let y := (dirHomeomorph 4).symm u
    have h : ‖coords.symm u.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
    change coords.symm (r • u.val) ∈ ball 0 1 \ ({0} : Set E)
    rw [map_smul]
    constructor
    · rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,h,mul_one]
      exact hr.2
    · exact smul_ne_zero hr.1.ne' (fun he => by simp [he] at h)

theorem supportCone_unit (K : Body 4) (u : Dir 4) : supportCone K u.val = supportGradient K u.val := by
  unfold supportCone
  rw [show ambientSupport (euclideanBall 4) u.val = 1 from unitBall_support (euclideanBall_isUnit 4) u,
    one_smul]

/-- The image is the punctured interior for any C² support function and a body
containing the origin in its interior; no injectivity is asserted here. -/
theorem supportCone_image {K : Body 4} (h₀ : (K : Set (Point 4)) ∈ 𝓝 0)
    (hc : SphereC2 (ambientSupport K)) :
    supportCone K '' puncturedBall4 = interior (K : Set (Point 4)) \ {0} := by
  let g := gauge (K : Set (Point 4))
  have positive (y : Point 4) : 0 < g y ↔ y ≠ 0 :=
    gauge_pos (absorbent_nhds_zero h₀) (NormedSpace.isVonNBounded_of_isBounded ℝ K.isBounded)
  have front (y : Point 4) : g y = 1 ↔ y ∈ frontier (K : Set (Point 4)) :=
    gauge_eq_one_iff_mem_frontier K.convex h₀
  have inner (y : Point 4) : g y < 1 ↔ y ∈ interior (K : Set (Point 4)) :=
    Set.ext_iff.mp (gauge_lt_one_eq_interior K.convex h₀) y
  have range_eq := supportGradient_range K ⟨0,mem_interior_iff_mem_nhds.mpr h₀⟩
    (fun u => (hc u).differentiableAt (by norm_num))
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨u,r,hr,rfl⟩ := mem_puncturedBall4.mp hx
    rw [supportCone_homogeneous _ _ hr.1,supportCone_unit]
    have p : supportGradient K u.val ∈ frontier (K : Set (Point 4)) :=
      range_eq ▸ Set.mem_range_self u
    have e : g (r • supportGradient K u.val) = r := by
      change gauge _ _ = _
      rw [gauge_smul_of_nonneg hr.1.le,show gauge (K : Set (Point 4)) _ = 1 from (front _).mpr p]
      simp
    exact ⟨(inner _).mp (e.trans_lt hr.2),(positive _).mp (hr.1.trans_eq e.symm)⟩
  · rintro ⟨hy,hn⟩
    have hpos := (positive y).mpr hn
    let p := (g y)⁻¹ • y
    have bp : p ∈ frontier (K : Set (Point 4)) := by
      apply (front _).mp
      change gauge _ ((g y)⁻¹ • y) = 1
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact inv_mul_cancel₀ hpos.ne'
    obtain ⟨u,hu⟩ := range_eq.symm ▸ bp
    refine ⟨g y • u.val,mem_puncturedBall4.mpr ⟨u,g y,⟨hpos,(inner _).mpr hy⟩,rfl⟩,?_⟩
    change supportGradient K u.val = p at hu
    rw [supportCone_homogeneous _ _ hpos,supportCone_unit,hu]
    exact smul_inv_smul₀ hpos.ne' y

/-- Change of variables for the actual Lebesgue volume. Injectivity is
isolated here from the computation of the set image and Jacobian. -/
theorem realVolume_cone_integral {K : Body 4} (h₀ : (K : Set (Point 4)) ∈ 𝓝 0)
    (hc : SphereC2 (ambientSupport K)) (hi : InjOn (supportCone K) puncturedBall4) :
    realVolume K = ∫ x in puncturedBall4, |LinearMap.det (fderiv ℝ (supportCone K) x).toLinearMap| := by
  have hd (x : Point 4) (hx : x ∈ puncturedBall4) : DifferentiableAt ℝ (supportCone K) x := by
    obtain ⟨u,r,hr,rfl⟩ := mem_puncturedBall4.mp hx
    exact (supportCone_deriv_ray (hc u) hr.1).differentiableAt
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Point 4))
    puncturedBall4_measurable (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt) hi (fun _ => (1:ℝ))
  rw [supportCone_image h₀ hc] at h
  have he : volume (interior (K : Set (Point 4)) \ {0}) = volume (K : Set (Point 4)) := by
    rw [measure_diff_null (measure_singleton _)]
    apply measure_congr
    filter_upwards [show ∀ᵐ x ∂(volume : Measure (Point 4)), x ∉ frontier (K : Set (Point 4)) by
      simpa only [ae_iff,not_not] using K.convex.addHaar_frontier volume] with x hx
    apply propext
    exact ⟨fun hi => interior_subset hi, fun hk => by_contra fun hn => hx ⟨subset_closure hk,hn⟩⟩
  simpa [setIntegral_const,Measure.real,he,realVolume] using h

end AFEquality
