import AFEquality.DiagonalPropagation

open MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

private theorem dot_lt_one_of_ne {n : ℕ} {u v : Dir n} (hne : u ≠ v) :
    dot u.val v.val < 1 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, u.val i ≠ v.val i := by
    by_contra! h
    exact hne (Subtype.ext (funext h))
  have pos : 0 < ∑ j, (u.val j-v.val j)^2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
  have e : ∑ j, (u.val j-v.val j)^2 =
      dot u.val u.val + dot v.val v.val - 2*dot u.val v.val := by
    simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [e,u.property,v.property] at pos
  linarith

/-- A single point outside the ball raises its support in direction u and
leaves it unchanged on any prescribed closed set missing u. -/
theorem point_cap_separates {n : ℕ} {S : Set (Dir n)} (closed : IsClosed S)
    {u : Dir n} (out : u ∉ S) :
    ∃ p : Point n, 1 < dot p u.val ∧ ∀ v ∈ S, dot p v.val ≤ 1 := by
  have threshold : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ v ∈ S, dot u.val v.val ≤ t := by
    rcases S.eq_empty_or_nonempty with e | ne
    · exact ⟨1/2,by norm_num,by norm_num,by simp [e]⟩
    obtain ⟨w,hw,high⟩ := closed.isCompact.exists_isMaxOn ne
      ((dot_continuous u.val).comp continuous_subtype_val).continuousOn
    have lt := dot_lt_one_of_ne (show u ≠ w from fun h => out (h ▸ hw))
    refine ⟨max (1/2) (dot u.val w.val),lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left ..),
      max_lt (by norm_num) lt, fun v hv => (high hv).trans (le_max_right ..)⟩
  obtain ⟨t,ht,lt,upper⟩ := threshold
  have scale (v : Dir n) : dot (t⁻¹ • u.val) v.val = dot u.val v.val / t := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, div_eq_inv_mul]
  refine ⟨t⁻¹ • u.val,?_,fun v hv => ?_⟩
  · rw [scale,u.property,lt_div_iff₀ ht,one_mul]; exact lt
  · rw [scale,div_le_iff₀ ht,one_mul]; exact upper v hv

/-- In every dimension, ordinary AF and the area representation already
imply domination of topological supports by the unit-ball test. -/
theorem area_support_subset_ball {m : ℕ} (C : Fin m → Body (m+2))
    (rep : areaFamily C) (af : OrdinaryAF C) (B : Body (m+2)) (ball : isUnitBall B)
    (Z : Body (m+2)) : measureSupport (rep Z).choose ⊆ measureSupport (rep B).choose := by
  intro u hu
  by_contra out
  obtain ⟨p,up,off⟩ := point_cap_separates (support_closed _) out
  let H := bodyHull B (pointBody p)
  let g := ofBody H-ofBody B
  let q := areaFamily.form C rep
  have val (v : Dir (m+2)) : g.val v = max 1 (dot p v.val)-1 := by
    change supportFn (bodyHull B (pointBody p)) v-supportFn B v=_
    rw [support_hull_body,point_support,unitBall_support ball]
  have nn (v) : 0 ≤ g.val v := by rw [val]; exact sub_nonneg.mpr (le_max_left ..)
  have axis : q g (ofBody B)=0 := by
    rw [show q g (ofBody B)=_ from areaFamily.form_body_right C rep g B]
    change (∫ v, g.val v ∂(rep B).choose)/_=0
    apply div_eq_zero_iff.mpr; left
    apply integral_eq_zero_of_ae
    filter_upwards [ae_on_support (rep B).choose] with v hv
    change g.val v = 0
    rw [val,max_eq_left (off v hv),sub_self]
  have allZero (Y : Body (m+2)) : q g (ofBody Y)=0 := by
    rcases (areaFamily.nonneg_body C rep B B).eq_or_lt with z | pos
    · have openBall : IsOpen {x : Point (m+2) | dot x x < 1} := by
        apply isOpen_lt _ continuous_const
        unfold dot
        fun_prop
      have full : (interior (B : Set (Point (m+2)))).Nonempty :=
        ⟨0,interior_mono (fun x (hx : dot x x < 1) => (ball x).mpr hx.le)
          ((openBall.interior_eq.symm) ▸ (by simp [dot] : (0 : Point (m+2)) ∈ {x | dot x x < 1}))⟩
      exact areaFamily.zero_of_full_axis C rep B full z.symm g (ofBody Y)
    · have prim := areaFamily.primitive_of_AF C rep af B pos
      have hH : 0 ≤ q g (ofBody H) := by
        rw [show q g (ofBody H)=_ from areaFamily.form_body_right C rep g H]
        exact div_nonneg (integral_nonneg nn) (by positivity)
      have diag : q g g=0 := by
        apply (prim g axis).antisymm
        change 0 ≤ q g (ofBody H-ofBody B)
        rwa [map_sub,axis,sub_zero]
      exact radical_of_normalized q (areaFamily.form_sym C rep) (ofBody B)
        ((areaFamily.form_body_body C rep B B).symm ▸ pos) prim g axis diag (ofBody Y)
  have moment := (areaFamily.form_body_right C rep g Z).symm.trans (allZero Z)
  change (∫ v, g.val v ∂(rep Z).choose)/((m+2:ℕ):ℝ)=0 at moment
  have iz := (div_eq_zero_iff.mp moment).resolve_right (by positivity)
  letI := (rep Z).choose_spec.1
  have absEq (v) : |g.val v|=g.val v := abs_of_nonneg (nn v)
  have zero := zeroOnSupport (rep Z).choose g.val (continuous_val g)
    (sphere_integrable _ (continuous_val g).abs) (by simpa only [absEq] using iz) u hu
  rw [val,max_eq_right up.le] at zero
  linarith

end AFEquality
