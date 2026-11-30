import AFEquality.CommonFanCriterion4

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace AFEquality

/-- Recover the actual mixed area directly from a face formula on real bodies.
All weights may vanish and the normals may repeat. -/
theorem actual_area_of_facet_formula4 {ι : Type*} [Fintype ι] (C D Z : Body 4)
    (u : ι → Dir 4) (w : ι → ℝ≥0)
    (face : ∀ X, (4:ℝ)*mixedQ (m := 2) ![C,D] X Z = ∑ i, (w i : ℝ)*supportFn X (u i)) :
    actualMixedArea4 C D Z = ∑ i, (w i) • Measure.dirac (u i) := by
  classical
  let ν := fun i => (w i) • Measure.dirac (u i)
  apply (existsUnique_mixedArea4 C D Z).unique (actualMixedArea4_represents ..)
  change representsArea (m := 2) ![C,D] Z (∑ i, ν i)
  refine ⟨inferInstance,fun X => ?_⟩
  have int (i : ι) : Integrable (supportFn X) (ν i) :=
    sphere_integrable _ (supportFn_continuous X)
  rw [integral_finset_sum_measure (fun i _ => int i)]
  change _ = (4:ℝ)*mixedQ (m := 2) ![C,D] X Z
  rw [face]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ x, supportFn X x ∂((w i : ℝ≥0∞) • Measure.dirac (u i))) = _
  rw [integral_smul_measure,integral_dirac]
  rfl

theorem actual_support_of_facet_formula4 {ι : Type*} [Fintype ι] (C D Z : Body 4)
    (u : ι → Dir 4) (w : ι → ℝ≥0)
    (face : ∀ X, (4:ℝ)*mixedQ (m := 2) ![C,D] X Z = ∑ i, (w i : ℝ)*supportFn X (u i)) :
    measureSupport (actualMixedArea4 C D Z) ⊆ range u := by
  classical
  rw [actual_area_of_facet_formula4 C D Z u w face]
  intro x hx
  by_contra hn
  apply hx (range u)ᶜ (finite_range u).isClosed.isOpen_compl hn
  rw [Measure.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have out : u i ∉ (range u)ᶜ := fun h => h (mem_range_self i)
  simp [Measure.smul_apply,Measure.dirac_apply' _ (finite_range u).isClosed.isOpen_compl.measurableSet,
    Set.indicator_of_not_mem out]

/-- The simplex terminal object follows from its classical facet sum, with no
separate topological-support or optimization assumption. -/
def facetTerminal4_of_face_formula (T : Body 4) (u : Fin 4 → Dir 4) (e : Dir 4)
    (b : Basis (Fin 4) ℝ (Point 4)) (hb : ∀ i, b i = (u i).val)
    (w : Fin 5 → ℝ≥0)
    (face : ∀ X, (4:ℝ)*mixedQ (m := 2) ![T,T] X T =
      ∑ i : Fin 5, (w i : ℝ)*supportFn X (Matrix.vecCons e u i))
    (pos : 0 < mixedQ (m := 2) ![T,T] T T) : FacetTerminal4 T where
  normals := u
  extra := e
  basis := b
  basisNormals := hb
  carried := by
    intro x hx
    obtain ⟨i,rfl⟩ := actual_support_of_facet_formula4 T T T (Matrix.vecCons e u) w face hx
    refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j,rfl⟩) i
  positive := pos

end AFEquality
