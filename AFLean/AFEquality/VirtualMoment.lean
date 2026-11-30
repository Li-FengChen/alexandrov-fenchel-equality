import AFEquality.HullOrthogonality
import AFEquality.Bilinear
import AFEquality.LoritzCriterion4

open MeasureTheory
open scoped Pointwise
noncomputable section
namespace AFEquality

/-- Virtual supports on the sphere, with arbitrary compact convex representatives. -/
def supportDifferences (n : ℕ) : Submodule ℝ (Dir n → ℝ) where
  carrier := {f | ∃ X Y : Body n, f = supportFn X-supportFn Y}
  zero_mem' := ⟨0,0,(sub_self _).symm⟩
  add_mem' := by
    rintro _ _ ⟨X,Y,rfl⟩ ⟨A,B,rfl⟩
    refine ⟨X+A,Y+B,?_⟩
    funext u; simp only [Pi.sub_apply,Pi.add_apply,support_add_body]; ring
  smul_mem' := by
    rintro a _ ⟨X,Y,rfl⟩
    rcases le_total 0 a with h | h
    · refine ⟨a • X,a • Y,?_⟩
      funext u; simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,support_scale_body _ _ h]; ring
    · refine ⟨(-a) • Y,(-a) • X,?_⟩
      funext u
      simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,support_scale_body _ _ (neg_nonneg.mpr h)]
      ring

namespace supportDifferences
variable {n : ℕ}

def ofBody (X : Body n) : supportDifferences n :=
  ⟨supportFn X,X,pointBody 0,by funext u; simp [point_support,dot]⟩

theorem ofBody_add (X Y : Body n) : ofBody (X+Y) = ofBody X+ofBody Y :=
  Subtype.ext (funext (support_add_body X Y))

theorem ofBody_scale (X : Body n) {a : ℝ} (h : 0 ≤ a) : ofBody (a • X) = a • ofBody X :=
  Subtype.ext (funext (support_scale_body X a h))

theorem write_diff (f : supportDifferences n) : ∃ X Y, f = ofBody X-ofBody Y := by
  obtain ⟨X,Y,h⟩ := f.property
  exact ⟨X,Y,Subtype.ext h⟩

theorem continuous_val (f : supportDifferences n) : Continuous f.val := by
  obtain ⟨X,Y,h⟩ := f.property
  rw [h]; exact (supportFn_continuous X).sub (supportFn_continuous Y)

def absVal (f : supportDifferences n) : supportDifferences n := by
  refine ⟨fun u => |f.val u|,?_⟩
  obtain ⟨X,Y,h⟩ := f.property
  let H := bodyHull X Y
  refine ⟨H+H,X+Y,?_⟩
  funext u
  simp only [h,H,Pi.sub_apply,support_add_body,support_hull_body]
  rcases le_total (supportFn X u) (supportFn Y u) with a | a
  · rw [max_eq_right a,abs_of_nonpos (sub_nonpos.mpr a)]; ring
  · rw [max_eq_left a,abs_of_nonneg (sub_nonneg.mpr a)]; ring

theorem absVal_diff (X Y : Body n) :
    absVal (ofBody X-ofBody Y) = ofBody (bodyHull X Y)+ofBody (bodyHull X Y)-ofBody X-ofBody Y := by
  apply Subtype.ext
  funext u
  change |supportFn X u-supportFn Y u| = supportFn (bodyHull X Y) u + supportFn (bodyHull X Y) u -
    supportFn X u-supportFn Y u
  rw [support_hull_body]
  rcases le_total (supportFn X u) (supportFn Y u) with a | a
  · rw [max_eq_right a,abs_of_nonpos (sub_nonpos.mpr a)]; ring
  · rw [max_eq_left a,abs_of_nonneg (sub_nonneg.mpr a)]; ring

end supportDifferences
open supportDifferences

variable {m : ℕ} (C : Fin m → Body (m+2))
abbrev areaFamily (C : Fin m → Body (m+2)) :=
  ∀ Z : Body (m+2), ∃ μ : Measure (Dir (m+2)), representsArea C Z μ

namespace areaFamily
variable (rep : areaFamily C)

def moment (Z : Body (m+2)) : supportDifferences (m+2) →ₗ[ℝ] ℝ :=
  let μ := (rep Z).choose
  letI := (rep Z).choose_spec.1
  { toFun := fun f => (∫ u, f.val u ∂μ)/(m+2:ℕ)
    map_add' := by
      intro f g
      change (∫ u, (f.val u + g.val u) ∂μ)/_ = _ + _
      rw [integral_add (sphere_integrable _ (continuous_val f)) (sphere_integrable _ (continuous_val g)),add_div]
    map_smul' := by
      intro a f
      change (∫ u, a*f.val u ∂μ)/_ = a*((∫ u, f.val u ∂μ)/_)
      rw [integral_const_mul]; ring }

theorem moment_body (Z X : Body (m+2)) : moment C rep Z (ofBody X) = mixedQ C X Z := by
  change (∫ u, supportFn X u ∂(rep Z).choose)/(m+2:ℕ) = _
  rw [(rep Z).choose_spec.2]
  field_simp

private def rightPair (f g : supportDifferences (m+2)) : ℝ :=
  let X := (write_diff g).choose
  let Y := (write_diff g).choose_spec.choose
  moment C rep X f - moment C rep Y f

private theorem rp_body (X : Body (m+2)) (g : supportDifferences (m+2)) :
    rightPair C rep (ofBody X) g = moment C rep X g := by
  let U := (write_diff g).choose
  let V := (write_diff g).choose_spec.choose
  have h : g = ofBody U - ofBody V := (write_diff g).choose_spec.choose_spec
  change moment C rep U (ofBody X) - moment C rep V (ofBody X) = _
  conv_rhs => rw [h,map_sub]
  simp only [moment_body,mixedQ_comm C X]

private theorem rp_sym (f g : supportDifferences (m+2)) :
    rightPair C rep f g = rightPair C rep g f := by
  let U := (write_diff f).choose
  let V := (write_diff f).choose_spec.choose
  have h : f = ofBody U - ofBody V := (write_diff f).choose_spec.choose_spec
  change _ = moment C rep U g - moment C rep V g
  rw [← rp_body,← rp_body]
  conv_lhs => rw [h]
  simp only [rightPair,map_sub]
  ring

/-- Bilinear mixed volume on actual functions. The defining value is independent
of the choice of a difference of bodies representing the second slot. -/
def form : Form (supportDifferences (m+2)) :=
  LinearMap.mk₂ ℝ (rightPair C rep)
    (by intro a b c; simp only [rightPair,map_add]; ring)
    (by intro a b c; simp only [rightPair,map_smul,smul_eq_mul]; ring)
    (by intro a b c; rw [rp_sym C rep a,rp_sym C rep a b,rp_sym C rep a c]
        simp only [rightPair,map_add]; ring)
    (by intro a b c; rw [rp_sym C rep b,rp_sym C rep b c]
        simp only [rightPair,map_smul,smul_eq_mul]; ring)

theorem form_sym (f g : supportDifferences (m+2)) : form C rep f g = form C rep g f := rp_sym C rep f g

theorem form_body_right (f : supportDifferences (m+2)) (Z : Body (m+2)) :
    form C rep f (ofBody Z) = moment C rep Z f := (rp_sym C rep ..).trans (rp_body C rep ..)

theorem form_body_body (X Y : Body (m+2)) : form C rep (ofBody X) (ofBody Y) = mixedQ C X Y :=
  (form_body_right C rep ..).trans (moment_body C rep ..)

/-- Exact diagonal equality for the absolute value of every virtual support. -/
theorem abs_diagonal (f : supportDifferences (m+2)) :
    form C rep (absVal f) (absVal f) = form C rep f f := by
  obtain ⟨X,Y,rfl⟩ := (write_diff f)
  rw [absVal_diff]
  simp only [map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,form_body_body]
  rw [mixedQ_comm C Y X,mixedQ_comm C X (bodyHull X Y),mixedQ_comm C Y (bodyHull X Y)]
  linarith only [hull_orthogonality C X Y]

include rep in
theorem nonneg_body (X Y : Body (m+2)) : 0 ≤ mixedQ C X Y := by
  let μ := (rep Y).choose
  have hμ : representsArea C Y μ := (rep Y).choose_spec
  letI := hμ.1
  obtain ⟨x,hx⟩ := X.nonempty
  have c : Continuous (fun u : Dir (m+2) => dot x u.val) :=
    (dot_continuous x).comp continuous_subtype_val
  have h := integral_mono (sphere_integrable μ c) (sphere_integrable μ (supportFn_continuous X))
    (point_le_support X x hx)
  rw [centroid_of_representation hμ,hμ.2] at h
  exact nonneg_of_mul_nonneg_right h (by positivity : 0 < ((m+2:ℕ):ℝ))

private theorem inside_homothet {n : ℕ} (R X : Body n)
    (full : (interior (R : Set (Point n))).Nonempty) :
    ∃ (a : ℝ) (p : Point n), 0 < a ∧ (X : Set (Point n)) ⊆ (↑(pointBody p + a • R) : Set (Point n)) := by
  obtain ⟨v,hv⟩ := full
  obtain ⟨r,hr,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hv)
  obtain ⟨s,hs,bound⟩ := X.isBounded.subset_closedBall_lt 0 (0:Point n)
  let a := s/r
  have ha : 0 < a := div_pos hs hr
  refine ⟨a,-(a • v),ha,?_⟩
  intro x hx
  have small : v + a⁻¹ • x ∈ R := by
    apply inc
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha)]
    have h := bound hx
    rw [Metric.mem_closedBall,dist_zero_right] at h
    rw [← div_eq_inv_mul,div_le_iff₀ ha]
    calc
      ‖x‖ ≤ s := h
      _ = r*a := by dsimp [a]; field_simp
  refine ⟨_,rfl,_,⟨_,small,rfl⟩,?_⟩
  change -(a • v)+a • (v+a⁻¹ • x)=x
  rw [smul_add,smul_smul,mul_inv_cancel₀ ha.ne',one_smul,neg_add_cancel_left]

include rep in
theorem body_mono {X Y : Body (m+2)} (T : Body (m+2)) (h : (X : Set (Point (m+2))) ⊆ Y) :
    mixedQ C X T ≤ mixedQ C Y T := by
  let μ := (rep T).choose
  have hr : representsArea C T μ := (rep T).choose_spec
  letI := hr.1
  have mono : ∀ u, supportFn X u ≤ supportFn Y u := by
    intro u
    apply csSup_le (X.nonempty.image _)
    rintro _ ⟨x,hx,rfl⟩
    exact le_csSup (Y.isCompact.bddAbove_image (dot_continuous u.val).continuousOn) ⟨x,h hx,rfl⟩
  have e := integral_mono (sphere_integrable μ (supportFn_continuous X))
    (sphere_integrable μ (supportFn_continuous Y)) mono
  rw [hr.2,hr.2] at e
  exact le_of_mul_le_mul_left e (by positivity)

/-- A zero face mass with a full-dimensional facet axis kills the entire
local mixed form, even if some of its other reference faces are degenerate. -/
theorem zero_of_full_axis (R : Body (m+2)) (full : (interior (R : Set (Point (m+2)))).Nonempty)
    (hR : mixedQ C R R=0) (f g : supportDifferences (m+2)) : form C rep f g = 0 := by
  have bound (X T : Body (m+2)) : ∃ a : ℝ, 0 ≤ a ∧ mixedQ C X T ≤ a*mixedQ C R T := by
    obtain ⟨a,p,ha,inc⟩ := inside_homothet R X full
    refine ⟨a,ha.le,(body_mono C rep T inc).trans_eq ?_⟩
    rw [←form_body_body C rep,ofBody_add,ofBody_scale R ha.le,map_add,map_smul,
      LinearMap.add_apply,LinearMap.smul_apply,form_body_body,form_body_body,mixedQ_point,
      zero_add,smul_eq_mul]
  have axis (X : Body (m+2)) : mixedQ C X R = 0 := by
    obtain ⟨a,_,h⟩ := bound X R
    exact (by simpa only [hR,mul_zero] using h : mixedQ C X R ≤ 0).antisymm (nonneg_body C rep X R)
  have any (X Y : Body (m+2)) : mixedQ C X Y = 0 := by
    obtain ⟨a,_,h⟩ := bound X Y
    rw [mixedQ_comm C R Y,axis,mul_zero] at h
    exact h.antisymm (nonneg_body C rep X Y)
  obtain ⟨X,Y,rfl⟩ := write_diff f
  obtain ⟨U,V,rfl⟩ := write_diff g
  simp only [map_sub,LinearMap.sub_apply,form_body_body,any,sub_self]

/-- The ordinary AF inequality on actual bodies controls the negative subspace
of any positive body axis in the virtual support space. A Minkowski sum
absorbs both signs of all perturbations needed in the argument. -/
theorem primitive_of_AF
    (af : ∀ K L, mixedQ C K K * mixedQ C L L ≤ (mixedQ C K L)^2)
    (T : Body (m+2)) (hT : 0 < mixedQ C T T) (z : supportDifferences (m+2))
    (hz : form C rep z (ofBody T) = 0) : form C rep z z ≤ 0 := by
  obtain ⟨X,Y,hzrep⟩ := write_diff z
  let q := form C rep
  let t := ofBody T
  let x := ofBody X
  let y := ofBody Y
  let W := T+X+Y
  let w := ofBody W
  have wsum : w = t+x+y := by simp only [w,W,ofBody_add,t,x,y]
  have ht : 0 < q t t := by simpa only [q,t,form_body_body] using hT
  have nn (P R : Body (m+2)) : 0 ≤ q (ofBody P) (ofBody R) :=
    (form_body_body C rep P R).symm ▸ nonneg_body C rep P R
  have aw : 0 < q t w := by
    rw [wsum]; simp only [map_add]
    linarith only [ht,show 0 ≤ q t x from nn T X,show 0 ≤ q t y from nn T Y]
  have ww : 0 < q w w := by
    have eq : q w w = q t w + q x w + q y w := by
      conv_lhs => arg 1; rw [wsum]
      simp
    linarith only [eq,aw,show 0 ≤ q x w from nn X W,show 0 ≤ q y w from nn Y W]
  let a := q t w
  let b := q z w
  let r := |a|+|b|
  let v := a • z - b • t
  have sym := form_sym C rep
  have vw : q v w = 0 := by simp [v,a,b,mul_comm,smul_eq_mul]
  have wt : q w v = 0 := (sym _ _).trans vw
  let P := (r-b) • T + (r+a) • X + (r-a) • Y
  have pt : ofBody P = r • w + v := by
    have h1 : 0 ≤ r-b := by dsimp [r]; linarith [abs_nonneg a,le_abs_self b]
    have h2 : 0 ≤ r+a := by dsimp [r]; linarith [abs_nonneg b,neg_le_abs a]
    have h3 : 0 ≤ r-a := by dsimp [r]; linarith [abs_nonneg b,le_abs_self a]
    simp only [P,ofBody_add,ofBody_scale _ h1,ofBody_scale _ h2,ofBody_scale _ h3,
      wsum,v,hzrep,t,x,y]
    apply Subtype.ext
    funext u
    change (r-b)*supportFn T u + (r+a)*supportFn X u + (r-a)*supportFn Y u =
      r*(supportFn T u+supportFn X u+supportFn Y u)+(a*(supportFn X u-supportFn Y u)-b*supportFn T u)
    ring
  have afp := af P W
  simp only [← form_body_body C rep] at afp
  change q (ofBody P) (ofBody P) * q w w ≤ (q (ofBody P) w)^2 at afp
  rw [pt] at afp
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,vw,wt,
    mul_zero,add_zero,zero_add] at afp
  have vneg : q v v ≤ 0 := by
    apply nonpos_of_mul_nonpos_left (b := q w w) _ ww
    nlinarith only [afp]
  change q z t = 0 at hz
  have tz : q t z = 0 := (sym _ _).trans hz
  simp only [v,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hz,tz,
    mul_zero,sub_zero,zero_sub] at vneg
  apply le_of_not_gt
  intro hg
  nlinarith only [vneg,mul_pos (sq_pos_of_pos aw) hg,
    mul_nonneg (sq_nonneg b) ht.le]

/-- (E1) for arbitrary compact bodies, including nonsmooth and degenerate
references. The inputs are the classical area representation and ordinary
AF inequality on bodies. The positive test axis is explicit. -/
theorem absolute_moment_of_AF
    (af : ∀ K L, mixedQ C K K * mixedQ C L L ≤ (mixedQ C K L)^2)
    (T U : Body (m+2)) (hT : 0 < mixedQ C T T) (f : supportDifferences (m+2)) :
    (moment C rep U (absVal f))^2 ≤
      (2*(moment C rep T (absVal f))^2 / mixedQ C T T - form C rep f f) *
      (2*(mixedQ C U T)^2 / mixedQ C T T - mixedQ C U U) := by
  have p : 0 < form C rep (ofBody T) (ofBody T) := by rw [form_body_body]; exact hT
  have h := formSchwarz (form C rep) (form_sym C rep) (ofBody T) p
    (primitive_of_AF C rep af T hT) (absVal f) (ofBody U)
  simpa only [energySq,abs_diagonal,form_body_body,form_body_right,moment_body] using h

end areaFamily

/-- The four-dimensional measure existence input has already been constructed
from Lebesgue volume. Only ordinary AF and positivity of the chosen axis enter. -/
theorem nonsmooth_abs_moment4 (C D : Body 4)
    (af : ∀ K L, mixedQ (m := 2) ![C,D] K K * mixedQ ![C,D] L L ≤ (mixedQ ![C,D] K L)^2)
    (T U : Body 4) (hT : 0 < mixedQ (m := 2) ![C,D] T T) (f : supportDifferences 4) :
    let refs : Fin 2 → Body 4 := ![C,D]
    let rep : areaFamily (m := 2) refs := fun Z => ⟨_,actualMixedArea4_represents C D Z⟩
    (areaFamily.moment refs rep U (absVal f))^2 ≤
      (2*(areaFamily.moment refs rep T (absVal f))^2/mixedQ refs T T -
        areaFamily.form refs rep f f) * (2*(mixedQ refs U T)^2/mixedQ refs T T - mixedQ refs U U) :=
  areaFamily.absolute_moment_of_AF _ _ af T U hT f

end AFEquality
