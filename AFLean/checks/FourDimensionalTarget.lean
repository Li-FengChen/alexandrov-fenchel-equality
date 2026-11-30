import AFEquality.SpatialAreaFromFour
open AFEquality Set

example
    (ordinary : ∀ (G : Fin 2 → Body 4) (X Y : Body 4),
      (∀ i, FiniteHull (G i)) → FiniteHull X → FiniteHull Y →
      mixedQ G X X * mixedQ G Y Y ≤ (mixedQ G X Y)^2)
    (C D K L : Body 4) (c : (interior (C : Set (Point 4))).Nonempty)
    (d : (interior (D : Set (Point 4))).Nonempty) (pos : 0 < mixedQ ![C,D] K L) :
    (mixedQ ![C,D] K L)^2 = mixedQ ![C,D] K K * mixedQ ![C,D] L L ↔
    ∃ (a : ℝ) (v : Point 4), 0 < a ∧
      ∀ u ∈ measureSupport (actualMixedArea4 C D (euclideanBall 4)),
        supportFn K u = a * supportFn L u + dot v u.val := by
  have full (i : Fin 2) : (interior ((![C,D] i : Body 4) : Set (Point 4))).Nonempty := by
    fin_cases i
    · exact c
    · exact d
  have eq := loritz_four_of_finite_AF ordinary ![C,D] (euclideanBall 4) K L
    (actualMixedArea4 C D (euclideanBall 4)) full (euclideanBall_isUnit 4)
    (actualMixedArea4_represents C D (euclideanBall 4)) pos
  refine eq.trans ?_
  constructor <;> rintro ⟨a,v,ha,h⟩ <;> refine ⟨a,v,ha,fun u hu => ?_⟩
  · have z := h u hu
    unfold AFEquality.residual at z
    linarith
  · have z := h u hu
    unfold AFEquality.residual
    linarith
