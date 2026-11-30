import AFEquality.VirtualFaces
import AFEquality.MixedFacetReplacement

open scoped BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

/-- Replace R by T in the first reference slot, leaving all other bodies fixed.
The local bodies and restriction maps in both face formulas are the actual
projected exposed faces. The formulas are explicit hypotheses, as are ordinary
AF and the integral representations. No null-row implication is an input. -/
theorem exposed_facet_step {m : ℕ} {ι : Type*} [Fintype ι]
    (R T : Body (m+3)) (H : Fin m → Body (m+3))
    (u : ι → Dir (m+3)) (P : ι → Point (m+3) →L[ℝ] Point (m+2))
    (E : (ι → ℝ) →ₗ[ℝ] supportDifferences (m+3)) (f : ι → ℝ)
    (base : E (fun i => supportFn R (u i)) = ofBody R)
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
    let q := facetPullback (Fin.cons R H) rep E
    let p := facetPullback (Fin.cons T H) rep' E
    let B := fun i X => chartBody (P i) (exposedFaceBody (u i) X)
    let Q := fun i => areaFamily.form (fun j => B i (H j)) (hrep i)
    let F := fun i => (faceRestriction (u i) (P i)).comp E
    let r := fun i => supportFn R (u i)
    let t := fun i => supportFn T (u i)
    let α := fun i => mixedQ (fun j => B i (H j)) (B i R) (B i R)
    (∀ x y, q x y = ∑ i, x i * (Q i (ofBody (B i R)) (F i y) / (m+3:ℝ))) →
    (∀ x, q x x - p x x = ∑ i, (r i-t i) * (Q i (F i x) (F i x) / (m+3:ℝ))) →
    ∃ g : ι → ℝ, q g r = 0 ∧ (∀ i, α i=0 → g i=f i) ∧
      -p g g ≤ energySq q r f ∧
      (∑ i, α i / ((m+3:ℝ)*r i) * (f i-g i)^2) ≤ energySq q r f ∧
      |q (f-g) (f-g)| ≤ energySq q r f ∧ -q g g ≤ energySq q r f := by
  dsimp only
  intro rows difference
  have nonneg (i) : 0 ≤ supportFn T (u i) := by
    simpa [dot] using point_le_support T 0 inner (u i)
  have nested (i) : supportFn T (u i) ≤ supportFn R (u i) := by
    apply csSup_le (T.nonempty.image _)
    rintro _ ⟨x,hx,rfl⟩
    apply le_csSup (R.isCompact.bddAbove_image (dot_continuous (u i).val).continuousOn)
    exact ⟨x,included hx,rfl⟩
  apply mixed_facet_replacement (Fin.cons R H) (Fin.cons T H) rep rep'
    (fun i j => chartBody (P i) (exposedFaceBody (u i) (H j))) hrep E
    (fun i => (faceRestriction (u i) (P i)).comp E)
    R (fun i => chartBody (P i) (exposedFaceBody (u i) R))
    _ _ f base _ full positive nonneg nested axisPos af localAF rows difference
  intro i
  rw [LinearMap.comp_apply,base,faceRestriction_body]

end AFEquality
