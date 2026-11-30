import AFEquality.PolytopeFaceFormula
import AFEquality.FacetAbsoluteMoment

open scoped BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

/-- Two reconstructions agreeing on the actual generating polytopes coincide
on the entire sphere for every array. This permits one fixed chart throughout
all replacements, even though the mixed-area weights change. -/
theorem facet_interpolation_unique {n : ℕ} {ι : Type*} (u : ι → Dir n)
    (E E' : (ι → ℝ) →ₗ[ℝ] supportDifferences n) (good : Body n → Prop)
    (ray : ∀ a i, (E a).val (u i)=a i)
    (realize' : ∀ X, good X → E' (fun i => supportFn X (u i))=ofBody X)
    (span : ∀ x, ∃ a b, x=a-b ∧ (∃ A, good A ∧ E a=ofBody A) ∧ (∃ B, good B ∧ E b=ofBody B)) :
    E=E' := by
  have same (a A) (gA : good A) (hA : E a=ofBody A) : E a=E' a := by
    have v : (fun i => supportFn A (u i))=a := funext (fun i =>
      (congrArg (fun z : supportDifferences n => z.val (u i)) hA).symm.trans (ray a i))
    rw [hA,←v,realize' A gA]
  apply LinearMap.ext
  intro x
  obtain ⟨a,b,rfl,⟨A,gA,hA⟩,⟨B,gB,hB⟩⟩ := span x
  rw [map_sub,map_sub,same _ _ gA hA,same _ _ gB hB]

/-- In a fixed fan chart, one correction gives both the forward energy and
the reverse moment for *all* translations. The classical atomic formula allows
an arbitrary test body X, while its other arguments have the fixed fan refinement.
A chart with all three stated properties is constructed by fan_body_generators. -/
theorem polytope_forward_reverse {m : ℕ} {ι : Type*} [Fintype ι]
    (R T : Body (m+3)) (H : Fin m → Body (m+3))
    (u : ι → Dir (m+3)) (P : ι → Point (m+3) →L[ℝ] Point (m+2))
    (good : Body (m+3) → Prop) (gR : good R) (gT : good T)
    (E : (ι → ℝ) →ₗ[ℝ] supportDifferences (m+3))
    (ray : ∀ a i, (E a).val (u i)=a i)
    (realize : ∀ X, good X → E (fun i => supportFn X (u i))=ofBody X)
    (span : ∀ x, ∃ a b, x=a-b ∧ (∃ A, good A ∧ E a=ofBody A) ∧ (∃ B, good B ∧ E b=ofBody B))
    (inner : (0 : Point (m+3)) ∈ T) (included : (T : Set (Point (m+3))) ⊆ R)
    (positive : ∀ i, 0 < supportFn R (u i))
    (full : ∀ i, (interior (chartBody (P i) (exposedFaceBody (u i) R) : Set (Point (m+2)))).Nonempty)
    (rq : areaFamily (Fin.cons R H)) (rp : areaFamily (Fin.cons T H))
    (hrep : ∀ i, areaFamily (fun j => chartBody (P i) (exposedFaceBody (u i) (H j))))
    (qr : 0 < mixedQ (Fin.cons R H) R R) (pr : 0 < mixedQ (Fin.cons T H) R R)
    (pt : 0 < mixedQ (Fin.cons T H) T T)
    (aq : ∀ K L, mixedQ (Fin.cons R H) K K * mixedQ (Fin.cons R H) L L ≤ (mixedQ (Fin.cons R H) K L)^2)
    (ap : ∀ K L, mixedQ (Fin.cons T H) K K * mixedQ (Fin.cons T H) L L ≤ (mixedQ (Fin.cons T H) K L)^2)
    (localAF : ∀ i, let C := fun j => chartBody (P i) (exposedFaceBody (u i) (H j))
                     ∀ K L, mixedQ C K K * mixedQ C L L ≤ (mixedQ C K L)^2) :
    let B := fun i X => chartBody (P i) (exposedFaceBody (u i) X)
    let C := fun i j => B i (H j)
    let q := areaFamily.form (Fin.cons R H) rq
    let p := areaFamily.form (Fin.cons T H) rp
    let r := ofBody R
    let t := ofBody T
    let J := fun z => areaFamily.moment (Fin.cons R H) rq T (absVal z)
    let J' := fun z => areaFamily.moment (Fin.cons T H) rp T (absVal z)
    (∀ X Y Z, good Y → good Z → mixedQ (Fin.cons Z H) X Y =
      ∑ i, supportFn X (u i) * (mixedQ (C i) (B i Y) (B i Z) / (m+3:ℝ))) →
    ∀ f : ι → ℝ, let d₂ := energySq q r (E f)
                  ∃ g : ι → ℝ, (∀ i, mixedQ (C i) (B i R) (B i R)=0 → g i=f i) ∧
                    energySq p t (E g) ≤ (1+2*energySq p r t/p t t)*((1+2*energySq q r t/p r r)*d₂) ∧
                    ∀ v : Point (m+3), let l := ofBody (pointBody v)
                      J (E f-l) ≤ Real.sqrt (3*d₂*energySq q r t) +
                        Real.sqrt ((2*(J' (E g-l))^2/p t t+d₂)*energySq p t r) := by
  intro B C q p r t J J' face f d₂
  let α (i) := mixedQ (C i) (B i R) (B i R)
  let rwgt (i) := supportFn R (u i)
  let w (i) := α i / ((m+3:ℝ)*rwgt i)
  have wnonneg (i) : 0 ≤ w i := div_nonneg (areaFamily.nonneg_body (C i) (hrep i) ..)
    (mul_nonneg (by positivity) (positive i).le)
  have axis : E rwgt=r := realize R gR
  have di : energySq (facetPullback (Fin.cons R H) rq E) rwgt f = d₂ := by
    change 2*(q (E f) (E rwgt))^2 / q (E rwgt) (E rwgt) - q (E f) (E f) = energySq q r (E f)
    rw [axis]; rfl
  obtain ⟨row,diff⟩ := virtual_formulas_from_polytope_formula R T H u P E ray rq rp hrep good gR gT span
    (fun X Y Z _ hY hZ => face X Y Z hY hZ)
  obtain ⟨g,orth,copyNull,fresh,em,ee,old⟩ := exposed_facet_step R T H u P E f axis
    inner included positive full rq rp hrep qr aq localAF row diff
  rw [di] at fresh em ee old
  change q (E g) (E rwgt)=0 at orth
  rw [axis] at orth
  have atom (X) : mixedQ (Fin.cons R H) X R = ∑ i, (w i*supportFn R (u i))*supportFn X (u i) := by
    rw [face X R R gR gR]; apply Finset.sum_congr rfl; intro i _
    change supportFn X (u i)*(α i/(m+3:ℝ)) = (α i/((m+3:ℝ)*rwgt i)*rwgt i)*supportFn X (u i)
    field_simp [(positive i).ne',show rwgt i≠0 from (positive i).ne']; ring
  have mass : ∑ i, w i*((E f-E g).val (u i))^2 ≤ d₂ := by
    change ∑ i, w i*((E f).val (u i)-(E g).val (u i))^2 ≤ d₂
    simpa only [ray] using (show ∑ i, w i*(f i-g i)^2 ≤ d₂ from em)
  have signed : |q (E f-E g) (E f-E g)| ≤ d₂ := by
    simpa only [facetPullback,LinearMap.compl₁₂_apply,map_sub] using ee
  have reverse := facet_reverse_absolute_moment R T H rq rp aq ap u w wnonneg atom
    (E f) (E g) d₂ qr pt mass signed fresh
  refine ⟨g,copyNull,facet_forward_energy R T H rq rp aq ap _ _ qr pr pt orth old fresh,?_⟩
  intro v
  change J (E f-ofBody (pointBody v)) ≤ _ + Real.sqrt ((_ / p t t+d₂)*_)
  have pp : p t t=mixedQ (Fin.cons T H) T T := areaFamily.form_body_body .. 
  rw [pp]
  exact reverse v

end AFEquality
