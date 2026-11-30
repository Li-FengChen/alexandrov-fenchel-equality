import AFEquality.ResolventReplacement
noncomputable section
namespace AFEquality

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Divide the mixed form by the unit-ball volume. Monotonicity then gives
1 ≤ q(T,U) ≤ M^n for all test axes between B and MB. These three pairings
alone control both axis estimates needed by resolventReplacement. -/
theorem normalized_axis_bounds (q : Form V) (T U : V) (H : ℝ) (hH : 1 ≤ H)
    (ht : 1 ≤ q T T) (hu : 1 ≤ q U U) (hm : |q U T| ≤ H) :
    energySq q T U ≤ (4*H)^2 ∧ 1+2*energySq q T U / q U U ≤ (4*H)^2 := by
  have h := (sq_le_sq₀ (abs_nonneg _) (le_trans zero_le_one hH)).mpr hm
  rw [sq_abs] at h
  have posT : 0 < q T T := lt_of_lt_of_le zero_lt_one ht
  have posU : 0 < q U U := lt_of_lt_of_le zero_lt_one hu
  have bound : energySq q T U ≤ 2*H^2 := by
    unfold energySq
    have d : 2*(q U T)^2 / q T T ≤ 2*H^2 := by
      apply (div_le_iff₀ posT).mpr
      nlinarith only [h, mul_nonneg (sq_nonneg H) (sub_nonneg.mpr ht)]
    linarith only [d,hu]
  have hpow : 1 ≤ H^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hH) (show 0 ≤ H+1 by linarith)]
  constructor
  · nlinarith only [bound,sq_nonneg H]
  · have d : 2*energySq q T U/q U U ≤ 4*H^2 := by
      apply (div_le_iff₀ posU).mpr
      nlinarith only [bound,mul_nonneg (sq_nonneg H) (sub_nonneg.mpr hu)]
    nlinarith only [d,hpow]

end AFEquality
