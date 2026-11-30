import AFEquality.SegmentBound
import AFEquality.MixedOrder4
import AFEquality.SphereMoment4

open MeasureTheory Metric Set Filter
open scoped Topology Pointwise
noncomputable section
namespace AFEquality

private abbrev B := standardBall4.val

/-- Translating a test and dilating it by t acts on the mixed volume by t. -/
theorem mixedQ_homothet4 (C D Y X : Body 4) (p : Point 4) {t : ℝ} (ht : 0 ≤ t) :
    mixedQ (m := 2) ![C,D] (pointBody p+t • X) Y = t*mixedQ (m := 2) ![C,D] X Y := by
  let μ := actualMixedArea4 C D Y
  have h : representsArea (m := 2) ![C,D] Y μ := actualMixedArea4_represents C D Y
  letI := h.1
  have e := h.2 (pointBody p+t • X)
  simp_rw [support_add_body,point_support,support_scale_body X t ht] at e
  have hi : Integrable (fun u : Dir 4 => dot p u.val) μ := sphere_integrable μ ((dot_continuous p).comp continuous_subtype_val)
  have hj : Integrable (fun u : Dir 4 => t * supportFn X u) μ := sphere_integrable μ (continuous_const.mul (supportFn_continuous X))
  rw [integral_add hi hj,
    centroid_of_representation h p,integral_const_mul,h.2] at e
  norm_num at e
  linarith only [e]

theorem contains_homothetic_ball4 (K : Body 4) (hK : (interior (K : Set (Point 4))).Nonempty) :
    ∃ p : Point 4, ∃ t : ℝ, 0 < t ∧ (pointBody p+t • B : Set (Point 4)) ⊆ K := by
  obtain ⟨p,hp⟩ := hK
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let t := r/2
  have ht : 0 < t := half_pos hr
  refine ⟨p,t,ht,?_⟩
  rintro _ ⟨x,hx,_,⟨z,hz,rfl⟩,rfl⟩
  have xp : x=p := hx
  subst x
  have hq := (euclideanBall_isUnit 4 z).mp hz
  have zn : ‖z‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro i
    have hi : z i*z i ≤ dot z z := Finset.single_le_sum (fun j _ => mul_self_nonneg (z j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith only [hi,hq,sq_nonneg (z i+1),sq_nonneg (z i-1)]
  apply inc
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  exact (mul_le_of_le_one_right ht.le zn).trans_lt (half_lt_self hr)

/-- A quantitative comparison with spherical area for the absolute linear
tests. Inradii may have different centers. -/
theorem mixedArea_translation_lower4 (C D : Body 4) (p z : Point 4) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (incC : (pointBody p+r • B : Set (Point 4)) ⊆ C)
    (incD : (pointBody z+s • B : Set (Point 4)) ⊆ D) (v : Point 4) :
    r*s*translationMoment4 v ≤ ∫ u : Dir 4, |dot v u.val| ∂actualMixedArea4 C D B := by
  let V := symmetricSegment v
  have base := integral_abs_dot (actualMixedArea4_represents B B B) v
  rw [ball_triple_area4] at base
  have target := integral_abs_dot (actualMixedArea4_represents C D B) v
  change translationMoment4 v = 4*mixedQ (m := 2) ![B,B] V B at base
  rw [target]
  have lower := mixedQ_references_mono4 V B (C := pointBody p+r • B) (D := pointBody z+s • B) (C' := C) (D' := D) incC incD
  rw [mixedQ_swap_pairs4 V B, mixedQ_homothet4 _ _ _ _ p hr, mixedQ_comm _ B,
    mixedQ_homothet4 _ _ _ _ z hs, ← mixedQ_swap_pairs4 V B B B] at lower
  change r*s*translationMoment4 v ≤ 4*mixedQ (m := 2) ![C,D] V B
  rw [base]
  linarith only [lower]

/-- One k>0 controls all translations for every pair of references containing
the fixed full-dimensional bodies C,D. -/
theorem uniform_reference_translations4 (C D : Body 4)
    (hc : (interior (C : Set (Point 4))).Nonempty)
    (hd : (interior (D : Set (Point 4))).Nonempty) :
    ∃ k : ℝ, 0 < k ∧ ∀ (C' D' : Body 4),
      (C : Set (Point 4)) ⊆ C' → (D : Set (Point 4)) ⊆ D' → ∀ v : Point 4,
      k*‖v‖ ≤ ∫ u : Dir 4, |dot v u.val| ∂actualMixedArea4 C' D' B := by
  obtain ⟨p,r,hr,ci⟩ := contains_homothetic_ball4 C hc
  obtain ⟨z,s,hs,di⟩ := contains_homothetic_ball4 D hd
  obtain ⟨b,hb,bb⟩ := sphere_uniform_translation4
  refine ⟨r*s*b,by positivity,?_⟩
  intro C' D' hC hD v
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (bb v) (mul_nonneg hr.le hs.le)).trans
    (mixedArea_translation_lower4 C' D' p z hr.le hs.le (ci.trans hC) (di.trans hD) v)

end AFEquality
