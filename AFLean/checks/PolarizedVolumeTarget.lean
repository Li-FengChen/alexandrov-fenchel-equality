import AFEquality.EuclideanLoritz

open MeasureTheory Set AFEquality
open scoped BigOperators

namespace PolarizedVolumeTarget

/-- Polarization convention for Euclidean mixed volume, written directly in
terms of coordinate Lebesgue measure, Minkowski sums and all subsets. -/
noncomputable def V {n : ℕ} (A : Fin n → ConvexBody (Fin n → ℝ)) : ℝ :=
  (∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
    (-1 : ℝ)^(n-s.card) *
      (volume ((∑ i ∈ s,A i : ConvexBody (Fin n → ℝ)) : Set (Fin n → ℝ))).toReal) /
    (n.factorial : ℝ)

private def args {m : ℕ} (C : Fin m → Body (m+2)) (K L : Body (m+2)) :
    Fin (m+2) → Body (m+2) := Fin.cons K (Fin.cons L C)

private theorem normalized {m : ℕ} (C : Fin m → Body (m+2)) (K L : Body (m+2)) :
    V (args C K L)=mixedQ C K L := by
  change bodyDifference (Fin.cons K (Fin.cons L C)) realVolume / ((m+2).factorial:ℝ) = _
  rw [top_difference_mixedQ]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private noncomputable def support {n : ℕ} (K : ConvexBody (Fin n → ℝ))
    (u : {z : Fin n → ℝ // ∑ i,z i*z i=1}) : ℝ :=
  sSup ((fun x : Fin n → ℝ => ∑ i,u.val i*x i) '' (K : Set (Fin n → ℝ)))

-- Independent statement. Every area-measure moment, each of the three
-- volumes and both support functions use the definitions displayed above.
example {m : ℕ} (C : Fin m → Body (m+2)) (B K L : Body (m+2)) (μ : Measure (Dir (m+2)))
    (full : ∀ i, (interior (C i : Set (Fin (m+2) → ℝ))).Nonempty)
    (ball : ∀ x : Fin (m+2) → ℝ, x ∈ B ↔ ∑ i,x i*x i≤1)
    (finite : IsFiniteMeasure μ)
    (moments : ∀ X : Body (m+2), (∫ u, support X u ∂μ)=((m+2:ℕ):ℝ)*V (args C X B))
    (positive : 0<V (args C K L)) :
    (V (args C K L))^2=V (args C K K)*V (args C L L) ↔
      ∃ (a : ℝ) (v : Fin (m+2) → ℝ), 0<a ∧
        ∀ u : Dir (m+2), (∀ O : Set (Dir (m+2)), IsOpen O → u ∈ O → μ O ≠ 0) →
          support K u=a*support L u+∑ i,v i*u.val i := by
  simp only [normalized] at moments positive ⊢
  have main := paper_unconditional m C B K L μ full ball ⟨finite,moments⟩ positive
  refine main.trans ?_
  constructor <;> rintro ⟨a,v,ha,h⟩ <;> refine ⟨a,v,ha,fun u hu => ?_⟩
  · have eq := h u hu
    change support K u-a*support L u-(∑ i,v i*u.val i)=0 at eq
    linarith only [eq]
  · have eq := h u hu
    change support K u-a*support L u-(∑ i,v i*u.val i)=0
    linarith only [eq]

end PolarizedVolumeTarget
