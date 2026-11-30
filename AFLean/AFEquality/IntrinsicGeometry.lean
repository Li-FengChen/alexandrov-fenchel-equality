import AFEquality.IntrinsicReplacement
import AFEquality.PolytopeReplacement

open MeasureTheory
noncomputable section
namespace AFEquality
open supportDifferences

/-- Scale-free one-step estimates for actual body forms. The two last hypotheses
are the forward and reverse conclusions of polytope_forward_reverse for one g.
Only the ratio of the old and new T-masses enters the bound on moments. -/
theorem intrinsic_geometric_step {m : ℕ} (R T : Body (m+3)) (H : Fin m → Body (m+3))
    (rq : areaFamily (Fin.cons R H)) (rp : areaFamily (Fin.cons T H))
    (included : (T : Set (Point (m+3))) ⊆ R)
    (aq : ∀ X Y, mixedQ (Fin.cons R H) X X * mixedQ (Fin.cons R H) Y Y ≤
      (mixedQ (Fin.cons R H) X Y)^2)
    (ap : ∀ X Y, mixedQ (Fin.cons T H) X X * mixedQ (Fin.cons T H) Y Y ≤
      (mixedQ (Fin.cons T H) X Y)^2)
    (axisPos : 0 < mixedQ (Fin.cons T H) T T) (f g : supportDifferences (m+3)) :
    let C := Fin.cons R H
    let C' := Fin.cons T H
    let q := areaFamily.form C rq
    let p := areaFamily.form C' rp
    let r := ofBody R
    let t := ofBody T
    let J := fun z => areaFamily.moment C rq T (absVal z)
    let J' := fun z => areaFamily.moment C' rp T (absVal z)
    let d := energySq q r f
    energySq p t g ≤ (1+2*energySq p r t/p t t)*((1+2*energySq q r t/p r r)*d) →
    (∀ v : Point (m+3), let l := ofBody (pointBody v)
       J (f-l) ≤ Real.sqrt (3*d*energySq q r t)+Real.sqrt ((2*(J' (g-l))^2/p t t+d)*energySq p t r)) →
    let U := Real.sqrt (q t t * energySq q t f)
    let U' := Real.sqrt (p t t * energySq p t g)
    let a := q t t / p t t
    U' ≤ 9*U ∧ ∀ v : Point (m+3), let l := ofBody (pointBody v)
                  J (f-l) ≤ 8*a*U + 2*a*J' (g-l) := by
  intro C C' q p r t J J' d go back U U' a
  have link (z) : q z t=p z r := by
    change areaFamily.form C rq z (ofBody T) = areaFamily.form C' rp z (ofBody R)
    rw [areaFamily.form_body_right,areaFamily.form_body_right]; exact virtual_moment_swap H R T rq rp z
  have sq := areaFamily.form_sym C rq
  have sp := areaFamily.form_sym C' rp
  let b₀ := p t t
  let b₁ := q t t
  let b₂ := p r r
  let b₃ := q r r
  have pt₀ : p t t=b₀ := rfl
  have qt₁ : q t t=b₁ := rfl
  have pr₂ : p r r=b₂ := rfl
  have qr₃ : q r r=b₃ := rfl
  have ptr : p t r=b₁ := (link t).symm
  have prt : p r t=b₁ := (sp r t).trans ptr
  have qrt : q r t=b₂ := link r
  have qtr : q t r=b₂ := (sq t r).trans qrt
  have p₀ : 0 < b₀ := by simpa only [b₀,p,t,areaFamily.form_body_body] using axisPos
  have le1 : b₀ ≤ b₁ := by
    rw [←prt,←pt₀]; simp only [p,t,r,areaFamily.form_body_body]
    exact areaFamily.body_mono C' rp T included
  have le2 : b₁ ≤ b₂ := by
    rw [←ptr,←pr₂]; simp only [p,t,r,areaFamily.form_body_body]
    exact areaFamily.body_mono C' rp R included
  have le3 : b₂ ≤ b₃ := by
    rw [←qtr,←qr₃]; simp only [q,t,r,areaFamily.form_body_body]
    exact areaFamily.body_mono C rq R included
  have af₀ : b₀*b₂ ≤ b₁^2 := by
    rw [←pt₀,←pr₂,←ptr]; exact (by simpa only [p,t,r,areaFamily.form_body_body] using ap T R)
  have pos1 : 0 < q t t := p₀.trans_le le1
  have pos3 : 0 < q r r := (pos1.trans_le le2).trans_le le3
  have actual1 : 0 < mixedQ C T T := (areaFamily.form_body_body C rq T T) ▸ pos1
  have actual3 : 0 < mixedQ C R R := (areaFamily.form_body_body C rq R R) ▸ pos3
  have prim := areaFamily.primitive_of_AF C rq aq T actual1
  have ne := energySq_nonneg q sq t f pos1 prim
  have nd := energySq_nonneg q sq r f pos3 (areaFamily.primitive_of_AF C rq aq R actual3)
  have ny := energySq_nonneg p sp t g p₀ (areaFamily.primitive_of_AF C' rp ap T axisPos)
  have low : -q f f ≤ energySq q t f := by
    unfold energySq; linarith only [div_nonneg (mul_nonneg zero_le_two (sq_nonneg (q f t))) pos1.le]
  have change := changeDirection (q f r) (q f f) (energySq q t f) (q r r) (energySq q t r)
    pos3 (formSchwarz q sq t pos1 prim f r) low
  change d ≤ _ at change
  have e₁ : energySq q t r=2*b₂^2/b₁-b₃ := by simp only [energySq,qrt,qt₁,qr₃]
  have e₂ : energySq q r t=2*b₂^2/b₃-b₁ := by simp only [energySq,qtr,qr₃,qt₁]
  have e₃ : energySq p r t=2*b₁^2/b₂-b₀ := by simp only [energySq,ptr,pr₂,pt₀]
  have e₄ : energySq p t r=2*b₁^2/b₀-b₂ := by simp only [energySq,prt,pt₀,pr₂]
  rw [e₁,qr₃] at change
  rw [e₃,e₂,pt₀,pr₂] at go
  have forEach (v : Point (m+3)) :
      U' ≤ 9*U ∧ J (f-ofBody (pointBody v)) ≤ 8*a*U+2*a*J' (g-ofBody (pointBody v)) := by
    let l := ofBody (pointBody v)
    have k0 : 0 ≤ J' (g-l) := by
      change 0 ≤ (∫ u, |(g-l).val u| ∂(rp T).choose) / _
      exact div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (by positivity)
    have rev := back v
    dsimp only at rev
    rw [e₂,e₄,pt₀] at rev
    exact four_mass_replacement b₀ b₁ b₂ b₃ _ d _ _ _ p₀ le1 le2 le3 af₀ ne nd ny k0 change go rev
  exact ⟨(forEach 0).1,fun v => (forEach v).2⟩

end AFEquality
