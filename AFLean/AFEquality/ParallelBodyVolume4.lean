import AFEquality.SphericalVolume4
import AFEquality.VolumePolarization4

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AFEquality

theorem ambientSupport_scale (K : Body 4) {r : ℝ} (hr : 0 ≤ r) :
    ambientSupport (r • K) = fun y => r • ambientSupport K y := by
  funext y
  obtain ⟨p,hp,ep⟩ := ambient_support_attained K y
  obtain ⟨_,⟨q,hq,rfl⟩,eq⟩ := ambient_support_attained (r • K) y
  have val (z : Point 4) : dot y (r • z) = r * dot y z := by
    simp [dot,Finset.mul_sum,smul_eq_mul,mul_left_comm]
  have h := ambient_support_ge (r • K) (Set.smul_mem_smul_set (a := r) hp) y
  rw [pointFunctional_apply,val,ep] at h
  rw [←eq,val] at h ⊢
  exact le_antisymm
    (mul_le_mul_of_nonneg_left ((pointFunctional_apply q y) ▸ ambient_support_ge K hq y) hr) h

def parallelBody (K : Body 4) (t : ℝ) : Body 4 := K + t • euclideanBall 4

theorem parallel_support (K : Body 4) {t : ℝ} (ht : 0 ≤ t) :
    ambientSupport (parallelBody K t) = fun x => ambientSupport K x + t • ambientSupport (euclideanBall 4) x := by
  rw [parallelBody,ambientSupport_add,ambientSupport_scale _ ht]

theorem parallel_smooth (K : Body 4) {t : ℝ} (ht : 0 ≤ t) (h : SphereC2 (ambientSupport K)) :
    SphereC2 (ambientSupport (parallelBody K t)) := by
  intro u
  rw [parallel_support _ ht]
  exact (h u).add ((ballSupport_C2 (euclideanBall_isUnit 4) u).const_smul t)

theorem parallel_gradient (K : Body 4) {t : ℝ} (ht : 0 ≤ t) (u : Dir 4)
    (hc : DifferentiableAt ℝ (ambientSupport K) u.val) :
    supportGradient (parallelBody K t) u.val = supportGradient K u.val + t • u.val := by
  have hd := (ballSupport_C2 (euclideanBall_isUnit 4) u).differentiableAt (by norm_num)
  have hm : u.val ∈ euclideanBall 4 := (euclideanBall_isUnit _ _).2 u.property.le
  have he : dot u.val u.val = ambientSupport (euclideanBall 4) u.val :=
    u.property.trans (unitBall_support (euclideanBall_isUnit 4) u).symm
  unfold supportGradient
  rw [parallel_support _ ht,(hc.hasFDerivAt.add (hd.hasFDerivAt.const_smul t)).fderiv,
    support_derivative_at_contact hm he hd]
  ext i
  change _ + t • pointFunctional u.val (Pi.single i 1) = _
  rw [show pointFunctional u.val (Pi.single i 1) = u.val i from congrFun (dualPoint_pointFunctional _) i]
  rfl

private theorem unit_dot (u v : Dir 4) : dot u.val v.val ≤ 1 := by
  have hu := u.property
  have hv := v.property
  have h : 0 ≤ dot u.val u.val + dot v.val v.val - 2 * dot u.val v.val := by
    unfold dot
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun i _ => by nlinarith [sq_nonneg (u.val i-v.val i)]
  linarith

private theorem unit_eq (u v : Dir 4) (he : 1 ≤ dot u.val v.val) : u = v := by
  have zero : ∑ i, (u.val i - v.val i)^2 = 0 := by
    have e : ∑ i, (u.val i-v.val i)^2 = dot u.val u.val + dot v.val v.val - 2*dot u.val v.val := by
      unfold dot
      rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e,u.property,v.property,(unit_dot u v).antisymm he]
    norm_num
  apply Subtype.ext
  ext i
  have b := Finset.single_le_sum (fun j _ => sq_nonneg (u.val j-v.val j)) (Finset.mem_univ i)
  rw [zero] at b
  nlinarith [sq_nonneg (u.val i-v.val i)]

/-- Adding a positive ball forces uniqueness of the outer normal of every
contact point. This does not require a curvature lower bound on K. -/
theorem parallel_gradient_injective (K : Body 4) {t : ℝ} (ht : 0 < t)
    (hc : SphereC2 (ambientSupport K)) :
    Function.Injective (fun u : Dir 4 => supportGradient (parallelBody K t) u.val) := by
  intro u v e
  obtain ⟨hv,_⟩ := (contact_iff_gradient ((hc v).differentiableAt (by norm_num))
    (supportGradient K v.val)).2 rfl
  obtain ⟨_,hu⟩ := (contact_iff_gradient ((hc u).differentiableAt (by norm_num))
    (supportGradient K u.val)).2 rfl
  have b := ambient_support_ge K hv u.val
  rw [←hu,←pointFunctional_apply] at b
  change supportGradient (parallelBody K t) u.val = supportGradient (parallelBody K t) v.val at e
  rw [parallel_gradient _ ht.le _ ((hc u).differentiableAt (by norm_num)),
      parallel_gradient _ ht.le _ ((hc v).differentiableAt (by norm_num))] at e
  have z := congrArg (pointFunctional u.val) e
  simp only [map_add,map_smul,smul_eq_mul,pointFunctional_apply] at b z
  have comm (x y : Point 4) : dot x y = dot y x := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [comm (supportGradient K u.val),comm (supportGradient K v.val),u.property,comm v.val u.val] at z
  apply unit_eq
  apply (mul_le_mul_left ht).mp
  linarith only [b,z]

theorem cone_injective_of_normals {K : Body 4} (h₀ : (K : Set (Point 4)) ∈ 𝓝 0)
    (hc : SphereC2 (ambientSupport K)) (normals : Function.Injective (fun u : Dir 4 => supportGradient K u.val)) :
    InjOn (supportCone K) puncturedBall4 := by
  intro x hx y hy e
  obtain ⟨u,r,hr,rfl⟩ := mem_puncturedBall4.mp hx
  obtain ⟨v,s,hs,rfl⟩ := mem_puncturedBall4.mp hy
  have gauge_one (w : Dir 4) : gauge (K : Set (Point 4)) (supportGradient K w.val) = 1 := by
    apply (gauge_eq_one_iff_mem_frontier K.convex h₀).mpr
    rw [←supportGradient_range K ⟨0,mem_interior_iff_mem_nhds.mpr h₀⟩
      (fun a => (hc a).differentiableAt (by norm_num))]
    exact mem_range_self w
  rw [supportCone_homogeneous _ _ hr.1,supportCone_homogeneous _ _ hs.1,supportCone_unit,supportCone_unit] at e
  have g := congrArg (gauge (K : Set (Point 4))) e
  simp only [gauge_smul_of_nonneg hr.1.le,gauge_smul_of_nonneg hs.1.le,gauge_one,smul_eq_mul,mul_one] at g
  subst s
  have p := congrArg (fun z : Point 4 => r⁻¹ • z) e
  simp only [inv_smul_smul₀ hr.1.ne'] at p
  rw [normals p]

theorem parallelBody_volume (K : Body 4) (hc : SphereC2 (ambientSupport K)) {t : ℝ} (ht : 0 < t)
    (h₀ : (parallelBody K t : Set (Point 4)) ∈ 𝓝 0) :
    4 * realVolume (parallelBody K t) = ∫ u, supportFn (parallelBody K t) u *
      (tangentHessian (ambientSupport (parallelBody K t)) u).det ∂sphereArea 4 := by
  have smooth := parallel_smooth K ht.le hc
  exact realVolume_support_det_of_inj h₀ smooth
    (cone_injective_of_normals h₀ smooth (parallel_gradient_injective K ht hc))

end AFEquality
