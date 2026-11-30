import AFEquality.ExposedFacetStep
import AFEquality.ReferenceSymmetry

open scoped BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

private theorem forms_equal_on_generators {V : Type*} [AddCommGroup V] [Module ℝ V]
    (good : V → Prop) (generates : ∀ x, ∃ a b, x=a-b ∧ good a ∧ good b)
    (q p : Form V) (same : ∀ x y, good x → good y → q x y = p x y) : q=p := by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
  obtain ⟨a,b,rfl,ha,hb⟩ := generates x
  obtain ⟨c,d,rfl,hc,hd⟩ := generates y
  simp only [map_sub,LinearMap.sub_apply,same _ _ ha hc,same _ _ ha hd,
    same _ _ hb hc,same _ _ hb hd]

/-- One ordinary face formula on actual generating polytopes implies both
virtual face identities required by the replacement. Symmetry in the outgoing
reference slot is proved directly from volume, including the dimension factor. -/
theorem virtual_formulas_from_polytope_formula {m : ℕ} {ι : Type*} [Fintype ι]
    (R T : Body (m+3)) (H : Fin m → Body (m+3))
    (u : ι → Dir (m+3)) (P : ι → Point (m+3) →L[ℝ] Point (m+2))
    (E : (ι → ℝ) →ₗ[ℝ] supportDifferences (m+3)) (ray : ∀ x i, (E x).val (u i)=x i)
    (rep : areaFamily (Fin.cons R H)) (rep' : areaFamily (Fin.cons T H))
    (hrep : ∀ i, areaFamily (fun j => chartBody (P i) (exposedFaceBody (u i) (H j))))
    (good : Body (m+3) → Prop) (gR : good R) (gT : good T)
    (span : ∀ x, ∃ a b, x=a-b ∧ (∃ A, good A ∧ E a=ofBody A) ∧ (∃ B, good B ∧ E b=ofBody B)) :
    let B := fun i X => chartBody (P i) (exposedFaceBody (u i) X)
    let C := fun i j => B i (H j)
    let Q := fun i => areaFamily.form (C i) (hrep i)
    let F := fun i => (faceRestriction (u i) (P i)).comp E
    let q := facetPullback (Fin.cons R H) rep E
    let p := facetPullback (Fin.cons T H) rep' E
    let r := fun i => supportFn R (u i)
    let t := fun i => supportFn T (u i)
    (∀ X Y Z, good X → good Y → good Z → mixedQ (Fin.cons Z H) X Y =
      ∑ i, supportFn X (u i) * (mixedQ (C i) (B i Y) (B i Z) / (m+3:ℝ))) →
    (∀ x y, q x y = ∑ i, x i * (Q i (ofBody (B i R)) (F i y) / (m+3:ℝ))) ∧
    (∀ x, q x x-p x x = ∑ i, (r i-t i) * (Q i (F i x) (F i x) / (m+3:ℝ))) := by
  intro B C Q F q p r t formula
  let N : ℝ := m+3
  let G (x : ι → ℝ) := ∃ X, good X ∧ E x=ofBody X
  let mapped (i) := (Q i).compl₁₂ (F i) (F i)
  let first : Form (ι → ℝ) := ∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).smulRight
    (N⁻¹ • ((Q i (ofBody (B i R))).comp (F i)))
  let second : Form (ι → ℝ) := ∑ i, ((r i-t i)/N) • mapped i
  have val₁ (x y) : first x y = ∑ i, x i * (Q i (ofBody (B i R)) (F i y) / N) := by
    simp [first,LinearMap.sum_apply,div_eq_inv_mul,smul_eq_mul]
  have val₂ (x y) : second x y = ∑ i, (r i-t i)*(Q i (F i x) (F i y) / N) := by
    simp only [second,mapped,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.compl₁₂_apply,smul_eq_mul]
    apply Finset.sum_congr rfl; intro i _; ring
  have evaluate (x X) (hx : E x = ofBody X) (i) : supportFn X (u i) = x i := by
    exact (congrArg (fun v : supportDifferences (m+3) => v.val (u i)) hx).symm.trans (ray x i)
  have localize (x X) (hx : E x = ofBody X) (i) : F i x = ofBody (B i X) := by
    change faceRestriction _ _ (E x) = _; rw [hx,faceRestriction_body]
  have value (x y X Y) (hx : E x=ofBody X) (hy : E y=ofBody Y) :
      q x y = mixedQ (Fin.cons R H) X Y ∧ p x y = mixedQ (Fin.cons T H) X Y := by
    constructor <;> change areaFamily.form _ _ (E x) (E y) = _ <;> rw [hx,hy,areaFamily.form_body_body]
  have rowEq : q = first := by
    apply forms_equal_on_generators G span
    intro x y ⟨X,hX,hx⟩ ⟨Y,hY,hy⟩
    rw [(value _ _ _ _ hx hy).1,val₁,formula X Y R hX hY gR]
    apply Finset.sum_congr rfl; intro i _
    rw [evaluate _ _ hx,localize _ _ hy]
    simp only [Q,areaFamily.form_body_body]; rw [mixedQ_comm (C i) (B i Y)]
  have diffEq : q-p=second := by
    apply forms_equal_on_generators G span
    intro x y ⟨X,hX,hx⟩ ⟨Y,hY,hy⟩
    change q x y - p x y = second x y
    rw [(value _ _ _ _ hx hy).1,(value _ _ _ _ hx hy).2,
      mixedQ_swap_first_reference H X Y R,mixedQ_swap_first_reference H X Y T,
      formula R Y X gR hY hX,formula T Y X gT hY hX,val₂,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [localize _ _ hx,localize _ _ hy]
    simp only [Q,areaFamily.form_body_body,r,t]
    rw [mixedQ_comm (C i) (B i Y) (B i X)]; dsimp [N]; ring
  constructor
  · intro x y; rw [rowEq]; exact val₁ _ _
  · intro x; change (q-p) x x = _; rw [diffEq]; exact val₂ _ _

/-- The complete signed one-step replacement on a given simple fan.
The sole face summation premise is the ordinary mixed-volume formula on
actual polytopes carried by that fan. The interpolant is chosen before f. -/
theorem classical_face_formula_step {m : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (u : ι → Dir (m+3)) (vertices : κ → Point (m+3)) (h : ι → ℝ)
    (feasible : ∀ v i, dot (u i).val (vertices v) ≤ h i)
    (contact : ∀ i, ∃ v, dot (u i).val (vertices v) = h i)
    (bases : ∀ v, Basis {i // dot (u i).val (vertices v) = h i} ℝ (Point (m+3)))
    (basisRay : ∀ v i, bases v i = (u i.val).val)
    (cover : ∀ w, ∃ v c, facetCone u vertices h v w c)
    (R T : Body (m+3)) (H : Fin m → Body (m+3))
    (gR : bodyOnFan u vertices h R) (gT : bodyOnFan u vertices h T)
    (P : ι → Point (m+3) →L[ℝ] Point (m+2))
    (inner : (0 : Point (m+3)) ∈ T) (included : (T : Set (Point (m+3))) ⊆ R)
    (positive : ∀ i, 0 < supportFn R (u i))
    (full : ∀ i, (interior (chartBody (P i) (exposedFaceBody (u i) R) : Set (Point (m+2)))).Nonempty)
    (rep : areaFamily (Fin.cons R H)) (rep' : areaFamily (Fin.cons T H))
    (hrep : ∀ i, areaFamily (fun j => chartBody (P i) (exposedFaceBody (u i) (H j))))
    (axisPos : 0 < mixedQ (Fin.cons R H) R R)
    (af : ∀ K L, mixedQ (Fin.cons R H) K K * mixedQ (Fin.cons R H) L L ≤
      (mixedQ (Fin.cons R H) K L)^2)
    (localAF : ∀ i, let C := fun j => chartBody (P i) (exposedFaceBody (u i) (H j))
                     ∀ K L, mixedQ C K K * mixedQ C L L ≤ (mixedQ C K L)^2) :
    let B := fun i X => chartBody (P i) (exposedFaceBody (u i) X)
    let C := fun i j => B i (H j)
    let r := fun i => supportFn R (u i)
    let α := fun i => mixedQ (C i) (B i R) (B i R)
    (∀ X Y Z, bodyOnFan u vertices h X → bodyOnFan u vertices h Y → bodyOnFan u vertices h Z →
      mixedQ (Fin.cons Z H) X Y = ∑ i, supportFn X (u i) * (mixedQ (C i) (B i Y) (B i Z) / (m+3:ℝ))) →
    ∃ E : (ι → ℝ) →ₗ[ℝ] supportDifferences (m+3),
      (∀ x i, (E x).val (u i)=x i) ∧
      (∀ X, bodyOnFan u vertices h X → E (fun i => supportFn X (u i))=ofBody X) ∧
      ∀ f : ι → ℝ, let q := facetPullback (Fin.cons R H) rep E
                    let p := facetPullback (Fin.cons T H) rep' E
                    ∃ g : ι → ℝ, q g r=0 ∧ (∀ i, α i=0 → g i=f i) ∧
                      -p g g ≤ energySq q r f ∧
                      (∑ i, α i/((m+3:ℝ)*r i)*(f i-g i)^2) ≤ energySq q r f ∧
                      |q (f-g) (f-g)| ≤ energySq q r f ∧ -q g g ≤ energySq q r f := by
  intro B C r α face
  obtain ⟨E,ray,realize,span⟩ := fan_body_generators u vertices h feasible contact bases basisRay cover
  obtain ⟨row,diff⟩ := virtual_formulas_from_polytope_formula R T H u P E ray rep rep' hrep
    (bodyOnFan u vertices h) gR gT span face
  exact ⟨E,ray,realize,fun f => exposed_facet_step R T H u P E f (realize R gR)
    inner included positive full rep rep' hrep axisPos af localAF row diff⟩

end AFEquality
