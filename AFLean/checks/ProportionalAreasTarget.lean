import AFEquality.ProportionalAreas

open AFEquality Set MeasureTheory
open scoped BigOperators NNReal

example (C D K L : Body 4) (a : ℝ≥0)
    (c : (interior (C : Set (Fin 4 → ℝ))).Nonempty)
    (d : (interior (D : Set (Fin 4 → ℝ))).Nonempty)
    (e : euclideanMixedArea (m := 2) ![C,D] K = a • euclideanMixedArea (m := 2) ![C,D] L) :
    ∃ v : Fin 4 → ℝ, ∀ u : Dir 4,
      (∀ O : Set (Dir 4), IsOpen O → u ∈ O → euclideanMixedArea (m := 2) ![C,D] (euclideanBall 4) O ≠ 0) →
      supportFn K u = (a:ℝ)*supportFn L u + ∑ i,v i*u.val i := by
  apply proportional_areas_common_translation (m := 2) ![C,D] K L _ a e
  intro i
  fin_cases i
  · exact c
  · exact d

#print axioms AFEquality.proportional_areas_common_translation
