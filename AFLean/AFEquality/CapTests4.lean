import AFEquality.FiveTests4

open MeasureTheory Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

/-- A nonnegative continuous cap weight; its integral is positive when the
center belongs to the support and the radius is strictly positive. -/
def capWeight4 (p : Dir 4) (r : ℝ) (u : Dir 4) : ℝ := max 0 (r-dist u p)

theorem capWeight4_continuous (p : Dir 4) (r : ℝ) : Continuous (capWeight4 p r) :=
  continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))

/-- For any prescribed radius bound, centered cap integrals detect a nonzero
continuous residual on the support of an arbitrary finite positive measure. -/
theorem cap_integrals_detect4 (μ : Measure (Dir 4)) [IsFiniteMeasure μ]
    (s : Dir 4 → ℝ) (hs : Continuous s) (ρ : ℝ) (hr : 0 < ρ) :
    (∀ p ∈ measureSupport μ, ∀ r : ℝ, 0 < r → r ≤ ρ →
      (∫ u, capWeight4 p r u*s u ∂μ)=0) ↔ ∀ p ∈ measureSupport μ, s p=0 := by
  constructor
  · intro h p hp
    have nonpos (g : Dir 4 → ℝ) (hg : Continuous g) (hyp : ∀ r : ℝ, 0 < r → r ≤ ρ →
        (∫ u, capWeight4 p r u*g u ∂μ)=0) : g p ≤ 0 := by
      by_contra! pos
      obtain ⟨ε,he,inc⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hg) p pos
      let r := min ρ ε
      have rp : 0 < r := lt_min hr he
      have hrε : r ≤ ε := min_le_right .. 
      have hc := (capWeight4_continuous p r).mul hg
      have nn (u : Dir 4) : 0 ≤ capWeight4 p r u*g u := by
        by_cases hu : dist u p < r
        · exact mul_nonneg (le_max_left ..) (le_of_lt (inc (mem_ball.mpr (hu.trans_le hrε))))
        · simp [capWeight4,max_eq_left (sub_nonpos.mpr (le_of_not_gt hu))]
      have z : (∫ u, |capWeight4 p r u*g u| ∂μ)=0 := by
        simp_rw [abs_of_nonneg (nn _)]
        exact hyp r rp (min_le_left ..)
      have atp := zeroOnSupport μ _ hc (sphere_integrable μ hc.abs) z p hp
      have wp : capWeight4 p r p=r := by simp [capWeight4,rp.le]
      rw [wp] at atp
      exact (mul_pos rp pos).ne' atp
    have upper := nonpos s hs (h p hp)
    have lower := nonpos (-s) hs.neg (by
      intro r h₁ h₂
      simpa only [Pi.neg_apply,mul_neg,integral_neg,neg_zero] using
        congrArg Neg.neg (h p hp r h₁ h₂))
    exact le_antisymm upper (by simpa using lower)
  · intro h p _ r _ _
    exact integral_eq_zero_of_ae ((ae_on_support μ).mono fun u hu => by simp [h u hu])

abbrev CapIndex4 (μ : Measure (Dir 4)) (ρ : ℝ) := measureSupport μ × Set.Ioc (0:ℝ) ρ

def capNormal4 {μ : Measure (Dir 4)} {ρ : ℝ} (t : CapIndex4 μ ρ) : Point 4 :=
  fun i => ∫ u : Dir 4, capWeight4 t.1.val t.2.val u * u.val i ∂μ

def capValue4 {μ : Measure (Dir 4)} {ρ : ℝ} (f : Dir 4 → ℝ) (t : CapIndex4 μ ρ) : ℝ :=
  ∫ u, capWeight4 t.1.val t.2.val u * f u ∂μ

theorem capValue4_linear {μ : Measure (Dir 4)} [IsFiniteMeasure μ] {ρ : ℝ}
    (t : CapIndex4 μ ρ) (v : Point 4) :
    capValue4 (fun u => dot v u.val) t = dot v (capNormal4 t) := by
  let w := capWeight4 t.1.val t.2.val
  have cw : Continuous w := capWeight4_continuous .. 
  have point (u : Dir 4) : w u*dot v u.val = ∑ i, v i*(w u*u.val i) := by
    simp only [dot,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  change (∫ u : Dir 4, w u*dot v u.val ∂μ)=∑ i, v i*(∫ u : Dir 4, w u*u.val i ∂μ)
  simp_rw [point]
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul]
  · intro i _
    exact sphere_integrable μ (continuous_const.mul (cw.mul ((continuous_apply i).comp continuous_subtype_val)))

/-- At each scale rho, one can test the common-translation conclusion by
at most five local, averaged observations. The actual centers are in the support. -/
theorem no_fit_iff_five_caps4 (C D K L : Body 4) (a ρ : ℝ) (hr : 0 < ρ) :
    let μ := actualMixedArea4 C D standardBall4.val
    let f := fun u => supportFn K u-a*supportFn L u
    (¬ ∃ v, fits K L μ a v) ↔
      fiveObstruction4 (capNormal4 (μ := μ) (ρ := ρ)) (capValue4 f) := by
  let μ := actualMixedArea4 C D standardBall4.val
  let f := fun u => supportFn K u-a*supportFn L u
  letI := (actualMixedArea4_represents C D standardBall4.val).1
  change (¬ ∃ v, fits K L μ a v) ↔ fiveObstruction4 _ _
  apply Iff.trans _ (no_fit_iff_five4 ..)
  apply not_congr
  apply exists_congr
  intro v
  have hf : Continuous f := (supportFn_continuous K).sub (continuous_const.mul (supportFn_continuous L))
  have hlin : Continuous (fun u : Dir 4 => dot v u.val) := (dot_continuous v).comp continuous_subtype_val
  have split (t : CapIndex4 μ ρ) :
      (∫ u, capWeight4 t.1.val t.2.val u*residual K L a v u ∂μ)=capValue4 f t-dot v (capNormal4 t) := by
    rw [←capValue4_linear]
    let w := capWeight4 t.1.val t.2.val
    change (∫ u, w u*(f u-dot v u.val) ∂μ)=(∫ u, w u*f u ∂μ)-(∫ u, w u*dot v u.val ∂μ)
    simp_rw [mul_sub]
    exact integral_sub (sphere_integrable μ ((capWeight4_continuous ..).mul hf))
      (sphere_integrable μ ((capWeight4_continuous ..).mul hlin))
  have detect := cap_integrals_detect4 μ (residual K L a v) (residual_continuous ..) ρ hr
  constructor
  · intro fit t
    exact sub_eq_zero.mp ((split t).symm.trans (detect.mpr fit t.1.val t.1.property _ t.2.property.1 t.2.property.2))
  · intro h
    apply detect.mp
    intro p hp r h₁ h₂
    let t : CapIndex4 μ ρ := (⟨p,hp⟩,⟨r,h₁,h₂⟩)
    exact (split t).trans (sub_eq_zero.mpr (h t))

end AFEquality
