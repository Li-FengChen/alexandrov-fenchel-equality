import AFEquality.FourEqualityClosure

open AFEquality Set MeasureTheory

/-- Audits the statement at the concrete ball and measure. The spheres,
the support of the measure, and fitting are expanded in this test. -/
example (C D K L : Body 4)
    (hc : (interior (C : Set (Fin 4 → ℝ))).Nonempty) (hd : (interior (D : Set (Fin 4 → ℝ))).Nonempty)
    (hp : 0 < mixedQ (m := 2) ![C,D] K L) :
    (mixedQ (m := 2) ![C,D] K L)^2 = mixedQ ![C,D] K K * mixedQ ![C,D] L L ↔
      ∃ (a : ℝ) (v : Fin 4 → ℝ), 0 < a ∧
        ∀ u : {u : Fin 4 → ℝ // ∑ i, u i*u i=1},
          (∀ O : Set (Dir 4), IsOpen O → u ∈ O →
            actualMixedArea4 C D (euclideanBall 4) O ≠ 0) →
          supportFn K u=a*supportFn L u+∑ i, v i*u.val i :=
  loritz_four_actual C D K L hc hd hp

example (C D X Y : Body 4) :
    mixedQ (m := 2) ![C,D] X X * mixedQ ![C,D] Y Y ≤ (mixedQ ![C,D] X Y)^2 :=
  FanBochnerFour.four_ordinary_AF ![C,D] X Y

#print axioms AFEquality.FanBochnerFour.four_ordinary_AF
#print axioms AFEquality.loritz_four_actual
#print axioms AFEquality.loritz_four_unconditional
#print axioms AFEquality.paper_of_finite_AF_and_area_from_five
