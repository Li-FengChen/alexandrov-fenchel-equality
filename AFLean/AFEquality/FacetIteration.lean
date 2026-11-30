import AFEquality.Estimates

open scoped BigOperators

namespace AFEquality

/-- Each step chooses one corrected input before the translation is known.
One terminal witness is valid for the original data, with a coefficient
independent of the intermediate inputs and index sets of facet normals. -/
theorem facet_iteration_common_translation {X V : Type*} (m : ℕ)
    (E : ℕ → X → ℝ) (J : ℕ → X → V → ℝ) (U c D : ℝ)
    (hU : 0 ≤ U) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (step : ∀ i < m, ∀ f, ∃ g, E (i+1) g ≤ U * E i f ∧
      ∀ v, J i f v ≤ c * E i f + D * J (i+1) g v)
    (last : ∀ f, ∃ v, J m f v ≤ E m f) (f : X) :
    ∃ v, J 0 f v ≤ ((D*U)^m + c * ∑ k ∈ Finset.range m, (D*U)^k) * E 0 f := by
  induction m generalizing E J f with
  | zero => simpa using last f
  | succ m ih =>
    obtain ⟨g,hg,hj⟩ := step 0 (Nat.zero_lt_succ _) f
    let z := D*U
    let K := z^m + c * ∑ k ∈ Finset.range m, z^k
    have hz : 0 ≤ z := mul_nonneg hD hU
    have hK : 0 ≤ K := by dsimp [K]; positivity
    obtain ⟨v,fit⟩ := ih (fun i => E (i+1)) (fun i => J (i+1))
      (fun i hi => step (i+1) (Nat.succ_lt_succ hi)) last g
    change J 1 g v ≤ K * E 1 g at fit
    have sumNext : (∑ k ∈ Finset.range (m+1), z^k) =
        z * (∑ k ∈ Finset.range m, z^k) + 1 := by
      rw [Finset.sum_range_succ']; simp only [pow_succ',pow_zero,Finset.mul_sum]
    have constEq : c + D*(K*U) =
        (D*U)^(m+1) + c * ∑ k ∈ Finset.range (m+1), (D*U)^k := by
      change c + D*(K*U) = z^(m+1) + c * ∑ k ∈ Finset.range (m+1), z^k
      rw [sumNext,pow_succ']
      dsimp only [K,z]; ring
    refine ⟨v,?_⟩
    calc
      J 0 f v ≤ c * E 0 f + D * J 1 g v := hj v
      _ ≤ c * E 0 f + D * (K * (U * E 0 f)) := by
        gcongr
        exact fit.trans (mul_le_mul_of_nonneg_left hg hK)
      _ = (c + D*(K*U)) * E 0 f := by ring
      _ = _ := by rw [constEq]

end AFEquality
