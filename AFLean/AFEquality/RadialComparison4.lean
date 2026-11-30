import AFEquality.RadialCutoff4

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
noncomputable section
namespace AFEquality

private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev coords := EuclideanSpace.equiv (Fin 4) ℝ

private theorem positive_polar {x : Point 4} (hx : x ≠ 0) :
    ∃ u : Dir 4, ∃ r : ℝ, 0 < r ∧ x = r • u.val := by
  let z : ({0}ᶜ : Set E) := ⟨coords.symm x,fun h => hx (by simpa using congrArg coords h)⟩
  let p := homeomorphUnitSphereProd E z
  refine ⟨dirHomeomorph 4 p.1,p.2.val,p.2.property,?_⟩
  have e := congrArg (fun w : ({0}ᶜ : Set E) => coords w.val)
    ((homeomorphUnitSphereProd E).symm_apply_apply z)
  exact (e.symm.trans (coords.map_smul _ _))

private theorem dir_nonzero (u : Dir 4) : u.val ≠ 0 := by
  intro e
  have h := u.property
  simp [e,dot] at h

private theorem gauge_positive {K : Body 4} (h : (K : Set (Point 4)) ∈ 𝓝 0) {x : Point 4} :
    0 < gauge (K : Set (Point 4)) x ↔ x ≠ 0 :=
  gauge_pos (absorbent_nhds_zero h) (NormedSpace.isVonNBounded_of_isBounded ℝ K.isBounded)

private theorem contact_gauge {K : Body 4} (h : (K : Set (Point 4)) ∈ 𝓝 0)
    (hc : SphereC2 (ambientSupport K)) (u : Dir 4) :
    gauge (K : Set (Point 4)) (supportGradient K u.val) = 1 := by
  apply (gauge_eq_one_iff_mem_frontier K.convex h).mpr
  rw [←supportGradient_range K ⟨0,mem_interior_iff_mem_nhds.mpr h⟩
    (fun v => (hc v).differentiableAt (by norm_num))]
  exact mem_range_self u

private theorem cone_punctured {K : Body 4} (h : (K : Set (Point 4)) ∈ 𝓝 0)
    (hc : SphereC2 (ambientSupport K))
    (normals : Function.Injective (fun u : Dir 4 => supportGradient K u.val)) :
    BijOn (supportCone K) ({0}ᶜ) ({0}ᶜ) := by
  let γ := gauge (K : Set (Point 4))
  have ray (u : Dir 4) (r : ℝ) (hr : 0 < r) : γ (supportCone K (r • u.val)) = r := by
    rw [supportCone_homogeneous _ _ hr,supportCone_unit]
    change gauge _ _ = _
    rw [gauge_smul_of_nonneg hr.le,contact_gauge h hc]; simp
  constructor
  · intro x hx
    obtain ⟨u,r,hr,rfl⟩ := positive_polar hx
    exact (gauge_positive h).mp (hr.trans_eq (ray u r hr).symm)
  constructor
  · intro x hx y hy e
    obtain ⟨u,r,hr,rfl⟩ := positive_polar hx
    obtain ⟨v,s,hs,rfl⟩ := positive_polar hy
    have rs := congrArg γ e
    rw [ray _ _ hr,ray _ _ hs] at rs
    subst s
    simp only [supportCone_homogeneous _ _ hr,supportCone_unit] at e
    have eq := congrArg (fun z : Point 4 => r⁻¹ • z) e
    simp only [inv_smul_smul₀ hr.ne'] at eq
    rw [normals eq]
  · intro y hy
    have hg := (gauge_positive h).mpr hy
    let z := (γ y)⁻¹ • y
    have bz : z ∈ frontier (K : Set (Point 4)) := by
      apply (gauge_eq_one_iff_mem_frontier K.convex h).mp
      change gauge _ ((γ y)⁻¹ • y) = 1
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hg.le)]
      exact inv_mul_cancel₀ hg.ne'
    rw [←supportGradient_range K ⟨0,mem_interior_iff_mem_nhds.mpr h⟩
      (fun v => (hc v).differentiableAt (by norm_num))] at bz
    obtain ⟨u,hu⟩ := bz
    refine ⟨γ y • u.val,smul_ne_zero hg.ne' (dir_nonzero _),?_⟩
    rw [supportCone_homogeneous _ _ hg,supportCone_unit]
    change supportGradient K u.val = z at hu
    rw [hu]
    exact smul_inv_smul₀ hg.ne' y

private theorem interior_realVolume (L : Body 4) :
    (volume : Measure (Point 4)).real (interior (L : Set (Point 4))) = realVolume L := by
  unfold Measure.real realVolume
  congr 1
  apply measure_congr
  filter_upwards [show ∀ᵐ x ∂(volume : Measure (Point 4)), x ∉ frontier (L : Set (Point 4)) by
    simpa only [ae_iff,not_not] using L.convex.addHaar_frontier volume] with x hx
  exact propext ⟨fun hi => interior_subset hi, fun hl => by_contra fun hn => hx ⟨subset_closure hl,hn⟩⟩

/-- Express the volume of another body through the normals of K. Only K
needs regularity; the target L can have an arbitrary nonsmooth boundary. -/
theorem relative_radial_volume4 {K L : Body 4} (hk : (K : Set (Point 4)) ∈ 𝓝 0)
    (hl : (L : Set (Point 4)) ∈ 𝓝 0) (hc : SphereC2 (ambientSupport K))
    (normals : Function.Injective (fun u : Dir 4 => supportGradient K u.val)) :
    4 * realVolume L = ∫ u, (gauge (L : Set (Point 4)) (supportGradient K u.val))⁻¹^4 *
      (supportFn K u * (tangentHessian (ambientSupport K) u).det) ∂sphereArea 4 := by
  let ρ := fun u : Dir 4 => (gauge (L : Set (Point 4)) (supportGradient K u.val))⁻¹
  let f := fun u : Dir 4 => supportFn K u * (tangentHessian (ambientSupport K) u).det
  let χ := (interior (L : Set (Point 4))).indicator (1 : Point 4 → ℝ)
  let F := fun x => |LinearMap.det (fderiv ℝ (supportCone K) x).toLinearMap| • χ (supportCone K x)
  have hgp (u : Dir 4) : 0 < gauge (L : Set (Point 4)) (supportGradient K u.val) := by
    apply (gauge_positive hl).mpr
    intro h0
    have h := contact_gauge hk hc u
    simp [h0] at h
  have hgcont : Continuous (fun u : Dir 4 => supportGradient K u.val) :=
    continuous_iff_continuousAt.mpr fun u => (supportGradient_differentiableAt (hc u)).continuousAt.comp
      continuous_subtype_val.continuousAt
  have cr : Continuous ρ := ((continuous_gauge L.convex hl).comp hgcont).inv₀ (fun u => (hgp u).ne')
  have cf : Continuous f := (supportFn_continuous _).mul (tangentHessian_continuous hc).matrix_det
  have hp (u : Dir 4) : 0 ≤ f u := by
    apply mul_nonneg
    · simpa [dot] using point_le_support K 0 (mem_of_mem_nhds hk) u
    · have h := tangentHessian_support_posSemidef (hc u)
      rw [←h.sqrt_mul_self,Matrix.det_mul]; exact mul_self_nonneg _
  have along (u : Dir 4) (r : ℝ) (hr : 0 < r) : F (r • u.val) = if r < ρ u then f u else 0 := by
    have memiff : r • supportGradient K u.val ∈ interior (L : Set (Point 4)) ↔ r < ρ u := by
      rw [←gauge_lt_one_iff_mem_interior L.convex hl,gauge_smul_of_nonneg hr.le]
      change r * _ < 1 ↔ r < _⁻¹
      rw [←one_div,lt_div_iff₀ (hgp u)]
    unfold F χ
    rw [supportCone_jacobian_ray (hc u) hr,abs_of_nonneg (hp u),supportCone_homogeneous _ _ hr,supportCone_unit]
    by_cases h : r < ρ u
    · simp [indicator_of_mem (memiff.mpr h),h,f]
    · simp [indicator_of_not_mem (fun hh => h (memiff.mp hh)),h]
  have bij := cone_punctured hk hc normals
  have deriv (x : Point 4) (hx : x ∈ ({0}ᶜ : Set (Point 4))) : DifferentiableAt ℝ (supportCone K) x := by
    obtain ⟨u,r,hr,rfl⟩ := positive_polar hx
    exact (supportCone_deriv_ray (hc u) hr).differentiableAt
  have cov := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Point 4))
    (measurableSet_singleton (0 : Point 4)).compl (fun x hx => (deriv x hx).hasFDerivAt.hasFDerivWithinAt)
    bij.injOn χ
  rw [bij.image_eq,restrict_compl_singleton] at cov
  have mass : (∫ x, χ x) = realVolume L := (integral_indicator_one isOpen_interior.measurableSet).trans (interior_realVolume L)
  change (∫ x, χ x) = ∫ x, F x at cov
  rw [mass,integrate_radial_cutoff4 F f ρ cf cr (fun u => inv_pos.mpr (hgp u)) along] at cov
  linarith only [cov]

end AFEquality
