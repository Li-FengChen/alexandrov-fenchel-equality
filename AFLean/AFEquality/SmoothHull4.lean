import AFEquality.ActualPairing4

open MeasureTheory Set Filter Metric
open scoped Topology Pointwise
noncomputable section
namespace AFEquality

private abbrev interval := Icc (-1:ℝ) 1
private abbrev ball4 := euclideanBall 4
private def capRadius (a : ℝ) := Real.sqrt (1-a^2)
private def generator (z : Point 4) (δ : ℝ) (v : ℝ × Point 4 × Point 4) : Point 4 :=
  ((1+v.1)/2) • v.2.1 + ((1-v.1)/2) • z + (δ*capRadius v.1/2) • v.2.2

private def cloud (A : Body 4) (z : Point 4) (δ : ℝ) : Set (Point 4) :=
  generator z δ '' (interval ×ˢ ((A : Set (Point 4)) ×ˢ (ball4 : Set (Point 4))))

private theorem compactCloud (A : Body 4) (z : Point 4) (δ : ℝ) : IsCompact (cloud A z δ) := by
  apply (isCompact_Icc.prod (A.isCompact.prod ball4.isCompact)).image
  unfold generator capRadius
  fun_prop

private theorem cloud_left (A : Body 4) (z : Point 4) (δ : ℝ) {x : Point 4} (hx : x ∈ A) :
    x ∈ cloud A z δ := by
  refine ⟨(1,x,0),⟨⟨by norm_num,le_rfl⟩,hx,(euclideanBall_isUnit 4 0).mpr (by simp [dot])⟩,?_⟩
  norm_num [generator,capRadius]

private theorem cloud_right (A : Body 4) (z : Point 4) (δ : ℝ) : z ∈ cloud A z δ := by
  obtain ⟨x,hx⟩ := A.nonempty
  refine ⟨(-1,x,0),⟨⟨le_rfl,by norm_num⟩,hx,(euclideanBall_isUnit 4 0).mpr (by simp [dot])⟩,?_⟩
  norm_num [generator,capRadius]

/-- A smooth outer approximation to the convex hull of a body and a point. -/
def roundedHull4 (A : Body 4) (z : Point 4) (δ : ℝ) : Body 4 :=
  let s := cloud A z δ
  ⟨closure (convexHull ℝ s),(convex_convexHull ℝ s).closure,
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (isBounded_convexHull.mpr (compactCloud A z δ).isBounded).closure,
    ⟨z,subset_closure (subset_convexHull ℝ s (cloud_right A z δ))⟩⟩

theorem roundedHull4_contains (A : Body 4) (z : Point 4) (δ : ℝ) :
    (A : Set (Point 4)) ⊆ roundedHull4 A z δ ∧ z ∈ roundedHull4 A z δ :=
  ⟨fun _ hx => subset_closure (subset_convexHull ℝ _ (cloud_left A z δ hx)),
    subset_closure (subset_convexHull ℝ _ (cloud_right A z δ))⟩

private theorem cap_sq {a : ℝ} (ha : a ∈ interval) : (capRadius a)^2 = 1-a^2 :=
  Real.sq_sqrt (by nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ha.1)])

private theorem scalar_max (s t : ℝ) (ht : 0 ≤ t) :
    (∀ a ∈ interval, a*s+capRadius a*t ≤ Real.sqrt (s^2+t^2)) ∧
    ∃ a ∈ interval, a*s+capRadius a*t = Real.sqrt (s^2+t^2) := by
  let d := Real.sqrt (s^2+t^2)
  have ds : d^2 = s^2+t^2 := Real.sq_sqrt (by positivity)
  have upper (a : ℝ) (ha : a ∈ interval) : a*s+capRadius a*t ≤ d := by
    have cross : (a*s+capRadius a*t)^2 + (a*t-capRadius a*s)^2 = s^2+t^2 := by
      linear_combination (s^2+t^2) * cap_sq ha
    nlinarith only [cross,ds,Real.sqrt_nonneg (s^2+t^2),sq_nonneg (a*t-capRadius a*s)]
  refine ⟨upper,?_⟩
  by_cases hh : d = 0
  · obtain ⟨rfl,rfl⟩ : s = 0 ∧ t = 0 := by
      rw [hh] at ds
      constructor <;> nlinarith [sq_nonneg s,sq_nonneg t]
    exact ⟨0,⟨by norm_num,by norm_num⟩,by norm_num⟩
  have hd : 0 < d := (Real.sqrt_nonneg _).lt_of_ne' hh
  have ha : s/d ∈ interval := by
    constructor
    · rw [le_div_iff₀ hd]; nlinarith only [ds,sq_nonneg t,hd]
    · rw [div_le_iff₀ hd]; nlinarith only [ds,sq_nonneg t,hd]
  have cs : capRadius (s/d) = t/d := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg ht hd.le)).mp
    change capRadius (s/d)^2 = (t/d)^2
    rw [cap_sq ha]
    field_simp; nlinarith only [ds]
  refine ⟨_,ha,?_⟩
  rw [cs]
  change s/d*s+t/d*t=d
  field_simp; nlinarith only [ds]

private theorem plane_generator (x z p v : Point 4) (δ a : ℝ) :
    pointFunctional x (generator z δ (a,p,v)) =
      ((1+a)/2)*pointFunctional x p+((1-a)/2)*pointFunctional x z+
        (δ*capRadius a/2)*pointFunctional x v := by
  simp [generator,smul_eq_mul]

private theorem functional_comm (x y : Point 4) : pointFunctional x y = pointFunctional y x := by
  simp only [pointFunctional_apply,dot]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem roundedHull4_support (A : Body 4) (z : Point 4) (δ : ℝ) (hδ : 0 ≤ δ) (x : Point 4) :
    ambientSupport (roundedHull4 A z δ) x =
    (ambientSupport A x + pointFunctional z x +
      Real.sqrt ((ambientSupport A x-pointFunctional z x)^2+(δ*ambientSupport ball4 x)^2))/2 := by
  let s := ambientSupport A x - pointFunctional z x
  let t := δ*ambientSupport ball4 x
  let h := (ambientSupport A x + pointFunctional z x + Real.sqrt (s^2+t^2))/2
  have ballNonneg : 0 ≤ ambientSupport ball4 x := by
    have e := ambient_support_ge ball4 ((euclideanBall_isUnit 4 0).mpr (by simp [dot])) x
    simpa [pointFunctional_apply,dot] using e
  obtain ⟨upper,a,ha,ea⟩ := scalar_max s t (mul_nonneg hδ ballNonneg)
  have bound (y : Point 4) (hy : y ∈ cloud A z δ) : pointFunctional x y ≤ h := by
    rcases hy with ⟨⟨a,p,v⟩,⟨ha,hp,hv⟩,rfl⟩
    rw [plane_generator,functional_comm x p,functional_comm x v,functional_comm x z]
    have pB := mul_le_mul_of_nonneg_left (ambient_support_ge A hp x) (show 0 ≤ (1+a)/2 by linarith [ha.1])
    have vB := mul_le_mul_of_nonneg_left (ambient_support_ge ball4 hv x)
      (show 0 ≤ δ*capRadius a/2 from by dsimp [capRadius]; positivity)
    have hmax := upper a ha
    dsimp only [s,t,h] at hmax ⊢
    linarith only [pB,vB,hmax]
  have half : (roundedHull4 A z δ : Set (Point 4)) ⊆ {y | pointFunctional x y ≤ h} :=
    closure_minimal (convexHull_min bound (convex_halfSpace_le (pointFunctional x).toLinearMap.isLinear h))
      (isClosed_le (pointFunctional x).continuous continuous_const)
  obtain ⟨p,hp,ep⟩ := ambient_support_attained A x
  obtain ⟨v,hv,ev⟩ := ambient_support_attained ball4 x
  have mem : generator z δ (a,p,v) ∈ roundedHull4 A z δ :=
    subset_closure (subset_convexHull ℝ _ ⟨(a,p,v),⟨ha,hp,hv⟩,rfl⟩)
  obtain ⟨y,hy,ey⟩ := ambient_support_attained (roundedHull4 A z δ) x
  have fe (w : Point 4) : pointFunctional x w = dot x w := (functional_comm x w).trans (pointFunctional_apply w x)
  change ambientSupport (roundedHull4 A z δ) x = h
  apply le_antisymm
  · rw [←ey,←fe]
    exact half hy
  · have b := ambient_support_ge (roundedHull4 A z δ) mem x
    rw [functional_comm _ x,plane_generator,fe p,fe v,functional_comm x z,ep,ev] at b
    dsimp only [h,s,t] at ea ⊢
    linarith only [ea,b]

def smoothSupport4 (K : Body 4) : Prop :=
  ∀ (u : Dir 4) (n : ℕ), ContDiffAt ℝ n (ambientSupport K) u.val

theorem ball_all_orders4 : smoothSupport4 (euclideanBall 4) := by
  intro u n
  have e : ambientSupport (euclideanBall 4) u.val = 1 := unitBall_support (euclideanBall_isUnit 4) u
  rw [ambientSupport_ball (euclideanBall_isUnit 4)] at e ⊢
  unfold euclideanRadius at e ⊢
  apply ContDiffAt.sqrt
  · exact (ContinuousLinearMap.contDiff _ |>.clm_apply contDiff_id).contDiffAt
  · intro h
    rw [h,Real.sqrt_zero] at e
    norm_num at e

theorem roundedHull4_contDiff (A : Body 4) (z : Point 4) {δ : ℝ} (hδ : 0 < δ)
    (u : Dir 4) (n : ℕ) (hc : ContDiffAt ℝ n (ambientSupport A) u.val) :
    ContDiffAt ℝ n (ambientSupport (roundedHull4 A z δ)) u.val := by
  rw [funext (roundedHull4_support A z δ hδ.le)]
  have hb := ball_all_orders4 u n
  have hz := (pointFunctional z).contDiff.contDiffAt (x := u.val) (n := n)
  have hs := ((hc.sub hz).pow 2).add ((hb.const_smul δ).pow 2)
  have ep : ambientSupport ball4 u.val = 1 := unitBall_support (euclideanBall_isUnit 4) u
  have ne : (ambientSupport A u.val-pointFunctional z u.val)^2 + (δ*ambientSupport ball4 u.val)^2 ≠ 0 := by
    rw [ep,mul_one]; positivity
  exact ((hc.add hz).add (hs.sqrt ne)).div_const 2

theorem roundedHull4_smooth (A : C2Body4) (z : Point 4) {δ : ℝ} (hδ : 0 < δ) :
    SphereC2 (ambientSupport (roundedHull4 A.val z δ)) :=
  fun u => roundedHull4_contDiff A.val z hδ u 2 (A.smooth u)

/-- Rounding expands a convex outer container by at most one ball of radius δ. -/
theorem roundedHull4_subset (A K : Body 4) (z : Point 4) {δ : ℝ}  
    (hA : (A : Set (Point 4)) ⊆ K) (hz : z ∈ K) :
    (roundedHull4 A z δ : Set (Point 4)) ⊆ K+δ • ball4 := by
  apply closure_minimal _ (K+δ • ball4).isCompact.isClosed
  apply convexHull_min _ (K+δ • ball4).convex
  rintro _ ⟨⟨a,p,v⟩,⟨ha,hp,hv⟩,rfl⟩
  have comb := K.convex (hA hp) hz (a := (1+a)/2) (b := (1-a)/2)
    (by linarith [ha.1]) (by linarith [ha.2]) (by ring)
  have cb : capRadius a/2 ≤ 1 := by
    have sqc := cap_sq ha
    nlinarith only [sqc,sq_nonneg a]
  have bv : (capRadius a/2) • v ∈ ball4 := by
    have zero := (euclideanBall_isUnit 4 0).mpr (by simp [dot])
    have h := ball4.convex hv zero (a := capRadius a/2) (b := 1-capRadius a/2)
      (by dsimp [capRadius]; positivity) (sub_nonneg.mpr cb) (by ring)
    simpa using h
  refine ⟨_,comb,δ • ((capRadius a/2) • v),Set.smul_mem_smul_set bv,?_⟩
  simp only [generator,smul_smul]; rw [mul_div_assoc]

end AFEquality
