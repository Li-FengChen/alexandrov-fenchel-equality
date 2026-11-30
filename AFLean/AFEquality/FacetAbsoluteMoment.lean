import AFEquality.VirtualMoment
import AFEquality.ReferenceSymmetry
import AFEquality.SmoothStep

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

namespace areaFamily
variable {m : ℕ} (C : Fin m → Body (m+2)) (rep : areaFamily C)

/-- An atomic mixed-volume formula on actual test bodies determines the
absolute moment of an arbitrary virtual test, including its new break cones. -/
theorem atomic_abs_axis_bound {ι : Type*} [Fintype ι] (u : ι → Dir (m+2))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (R : Body (m+2))
    (atom : ∀ X, mixedQ C X R =
      ∑ i, (w i * supportFn R (u i)) * supportFn X (u i))
    (e : supportDifferences (m+2)) :
    (moment C rep R (absVal e))^2 ≤ mixedQ C R R * ∑ i, w i*(e.val (u i))^2 := by
  have evaluation (z : supportDifferences (m+2)) :
      moment C rep R z = ∑ i, (w i * supportFn R (u i)) * z.val (u i) := by
    obtain ⟨X,Y,rfl⟩ := write_diff z
    rw [map_sub,moment_body,moment_body,atom X,atom Y,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    change _ = _ * (supportFn X (u i)-supportFn Y (u i))
    ring
  rw [evaluation,atom R]
  change (∑ i, _ * |e.val (u i)|)^2 ≤ _ * _
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · intro i _; rw [mul_assoc]; exact mul_nonneg (hw i) (mul_self_nonneg _)
  · intro i _; exact mul_nonneg (hw i) (sq_nonneg _)
  · intro i _; rw [mul_pow,sq_abs]; ring

/-- Adding a translation to either slot leaves the virtual diagonal unchanged. -/
theorem diagonal_sub_point (z : supportDifferences (m+2)) (v : Point (m+2)) :
    form C rep (z-ofBody (pointBody v)) (z-ofBody (pointBody v)) = form C rep z z := by
  have zero (x : supportDifferences (m+2)) : form C rep (ofBody (pointBody v)) x=0 := by
    obtain ⟨X,Y,rfl⟩ := write_diff x
    simp only [map_sub,form_body_body,mixedQ_point,sub_self]
  simp only [map_sub,LinearMap.sub_apply,zero,form_sym C rep z (ofBody (pointBody v)),sub_zero,zero_sub]

theorem absolute_moment_triangle (T : Body (m+2)) (x y : supportDifferences (m+2)) :
    moment C rep T (absVal (x+y)) ≤ moment C rep T (absVal x) + moment C rep T (absVal y) := by
  let μ := (rep T).choose
  letI := (rep T).choose_spec.1
  change (∫ u, |x.val u + y.val u| ∂μ) / _ ≤
    (∫ u, |x.val u| ∂μ) / _ + (∫ u, |y.val u| ∂μ) / _
  rw [←add_div,←integral_add (sphere_integrable _ (continuous_val x).abs)
    (sphere_integrable _ (continuous_val y).abs)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact integral_mono (sphere_integrable _ ((continuous_val x).add (continuous_val y)).abs)
    (sphere_integrable _ ((continuous_val x).abs.add (continuous_val y).abs)) (fun u => abs_add_le _ _)

end areaFamily

theorem virtual_moment_swap {m : ℕ} (H : Fin m → Body (m+3)) (R T : Body (m+3))
    (rq : areaFamily (Fin.cons R H)) (rp : areaFamily (Fin.cons T H))
    (z : supportDifferences (m+3)) :
    areaFamily.moment (Fin.cons R H) rq T z = areaFamily.moment (Fin.cons T H) rp R z := by
  have body (X : Body (m+3)) : mixedQ (Fin.cons R H) X T = mixedQ (Fin.cons T H) X R := by
    rw [mixedQ_comm (Fin.cons R H) X T,mixedQ_swap_first_reference,mixedQ_comm (Fin.cons T H) R X]
  obtain ⟨X,Y,rfl⟩ := write_diff z
  simp only [map_sub,areaFamily.moment_body,body]

/-- Forward energy for precisely the correction used by the reverse bound. -/
theorem facet_forward_energy {m : ℕ} (R T : Body (m+3)) (H : Fin m → Body (m+3))
    (rq : areaFamily (Fin.cons R H)) (rp : areaFamily (Fin.cons T H))
    (aq : ∀ X Y, mixedQ (Fin.cons R H) X X * mixedQ (Fin.cons R H) Y Y ≤ (mixedQ (Fin.cons R H) X Y)^2)
    (ap : ∀ X Y, mixedQ (Fin.cons T H) X X * mixedQ (Fin.cons T H) Y Y ≤ (mixedQ (Fin.cons T H) X Y)^2)
    (g : supportDifferences (m+3)) (d₂ : ℝ) :
    let C := Fin.cons R H
    let C' := Fin.cons T H
    let q := areaFamily.form C rq
    let p := areaFamily.form C' rp
    let r := ofBody R
    let t := ofBody T
    0 < mixedQ C R R → 0 < mixedQ C' R R → 0 < mixedQ C' T T →
    q g r=0 → -q g g ≤ d₂ → -p g g ≤ d₂ →
    energySq p t g ≤ (1+2*energySq p r t / p t t) *
      ((1+2*energySq q r t / p r r)*d₂) := by
  intro C C' q p r t hq hr ht orth old fresh
  have pq : 0 < q r r := (areaFamily.form_body_body C rq R R).symm ▸ hq
  have pr : 0 < p r r := (areaFamily.form_body_body C' rp R R).symm ▸ hr
  have pt : 0 < p t t := (areaFamily.form_body_body C' rp T T).symm ▸ ht
  have primQ := areaFamily.primitive_of_AF C rq aq R hq
  have primP := areaFamily.primitive_of_AF C' rp ap R hr
  have eq : energySq q r g ≤ d₂ := by simpa only [energySq,orth,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,mul_zero,zero_div,zero_sub] using old
  have nq := energySq_nonneg q (areaFamily.form_sym C rq) r t pq primQ
  have np := energySq_nonneg p (areaFamily.form_sym C' rp) r t pr primP
  have swap : p g r = q g t := by
    change areaFamily.form C' rp g (ofBody R) = areaFamily.form C rq g (ofBody T)
    rw [areaFamily.form_body_right,areaFamily.form_body_right]; exact (virtual_moment_swap H R T rq rp g).symm
  have pair : (p g r)^2 ≤ d₂*energySq q r t := by
    rw [swap]; exact (formSchwarz q (areaFamily.form_sym C rq) r pq primQ g t).trans
      (mul_le_mul_of_nonneg_right eq nq)
  have first : energySq p r g ≤ (1+2*energySq q r t/p r r)*d₂ := by
    unfold energySq at ⊢
    calc
      _ ≤ 2*(d₂*energySq q r t) / p r r + d₂ :=
        add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left pair (by norm_num)) pr.le) fresh
      _ = _ := by unfold energySq; ring
  have low : -p g g ≤ energySq p r g := by
    unfold energySq; linarith only [div_nonneg (mul_nonneg zero_le_two (sq_nonneg (p g r))) pr.le]
  apply (changeDirection (p g t) (p g g) (energySq p r g) (p t t) (energySq p r t)
    pt (formSchwarz p (areaFamily.form_sym C' rp) r pr primP g t) low).trans
  apply mul_le_mul_of_nonneg_left first
  positivity

/-- Reverse estimate for one fixed correction, uniform in the translation v.
The atomic identity is tested on arbitrary actual bodies, so |f-g| may
subdivide cones. No commutation of absolute value with fan interpolation is used. -/
theorem facet_reverse_absolute_moment {m : ℕ} {ι : Type*} [Fintype ι]
    (R T : Body (m+3)) (H : Fin m → Body (m+3))
    (rq : areaFamily (Fin.cons R H)) (rp : areaFamily (Fin.cons T H))
    (aq : ∀ X Y, mixedQ (Fin.cons R H) X X * mixedQ (Fin.cons R H) Y Y ≤ (mixedQ (Fin.cons R H) X Y)^2)
    (ap : ∀ X Y, mixedQ (Fin.cons T H) X X * mixedQ (Fin.cons T H) Y Y ≤ (mixedQ (Fin.cons T H) X Y)^2)
    (u : ι → Dir (m+3)) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (atom : ∀ X, mixedQ (Fin.cons R H) X R =
      ∑ i, (w i*supportFn R (u i)) * supportFn X (u i))
    (f g : supportDifferences (m+3)) (d₂ : ℝ) :
    let C := Fin.cons R H
    let C' := Fin.cons T H
    let q := areaFamily.form C rq
    let p := areaFamily.form C' rp
    let r := ofBody R
    let t := ofBody T
    let J := fun z => areaFamily.moment C rq T (absVal z)
    let J' := fun z => areaFamily.moment C' rp T (absVal z)
    0 < mixedQ C R R → 0 < mixedQ C' T T →
    (∑ i, w i*((f-g).val (u i))^2) ≤ d₂ →
    |q (f-g) (f-g)| ≤ d₂ → -p g g ≤ d₂ → ∀ v : Point (m+3),
    J (f-ofBody (pointBody v)) ≤ Real.sqrt (3*d₂*energySq q r t) +
      Real.sqrt ((2*(J' (g-ofBody (pointBody v)))^2 / mixedQ C' T T + d₂) * energySq p t r) := by
  intro C C' q p r t J J' hp hp' mass err diag v
  let e := f-g
  let l := ofBody (pointBody v)
  let b := g-l
  have posQ : 0 < q r r := (areaFamily.form_body_body C rq R R).symm ▸ hp
  have posP : 0 < p t t := (areaFamily.form_body_body C' rp T T).symm ▸ hp'
  have nq := energySq_nonneg q (areaFamily.form_sym C rq) r t posQ (areaFamily.primitive_of_AF C rq aq R hp)
  have np := energySq_nonneg p (areaFamily.form_sym C' rp) t r posP (areaFamily.primitive_of_AF C' rp ap T hp')
  have testQ := areaFamily.absolute_moment_of_AF C rq aq R T hp e
  have testP := areaFamily.absolute_moment_of_AF C' rp ap T R hp' b
  have energyQ : energySq q r t = 2*(mixedQ C T R)^2/mixedQ C R R-mixedQ C T T := by
    simp only [energySq,q,r,t,areaFamily.form_body_body]
  have energyP : energySq p t r = 2*(mixedQ C' R T)^2/mixedQ C' T T-mixedQ C' R R := by
    simp only [energySq,p,r,t,areaFamily.form_body_body]
  rw [←energyQ] at testQ
  rw [←energyP,←virtual_moment_swap H R T rq rp (absVal b)] at testP
  have me := (areaFamily.atomic_abs_axis_bound C rq u w hw R atom e).trans
    (mul_le_mul_of_nonneg_left mass hp.le)
  have dv : (areaFamily.moment C rq R (absVal e))^2 / mixedQ C R R ≤ d₂ :=
    (div_le_iff₀ hp).mpr (me.trans_eq (mul_comm _ _))
  have old : (J e)^2 ≤ 3*d₂*energySq q r t := by
    apply testQ.trans
    apply mul_le_mul_of_nonneg_right _ nq
    rw [mul_div_assoc]
    linarith only [dv,(abs_le.mp err).1]
  have same : p b b = p g g := areaFamily.diagonal_sub_point C' rp g v
  have fresh : (J b)^2 ≤ (2*(J' b)^2 / mixedQ C' T T + d₂) * energySq p t r := by
    apply testP.trans
    apply mul_le_mul_of_nonneg_right _ np
    change _ - p b b ≤ _
    rw [same]; linarith only [diag]
  have root (x y : ℝ) (bound : x^2 ≤ y) : x ≤ Real.sqrt y :=
    (le_abs_self x).trans ((Real.sqrt_sq_eq_abs x).symm.trans_le (Real.sqrt_le_sqrt bound))
  have sum : f-l = e+b := by dsimp only [e,b]; abel
  change J (f-l) ≤ _ + _
  rw [sum]
  exact (areaFamily.absolute_moment_triangle C rq T e b).trans (add_le_add (root _ _ old) (root _ _ fresh))

end AFEquality
