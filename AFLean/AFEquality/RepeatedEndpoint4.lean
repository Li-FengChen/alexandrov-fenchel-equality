import AFEquality.SmoothAbsolute

noncomputable section
namespace AFEquality

/-- Repeated-reference endpoint for one fixed orthogonal projection.
In the geometric application x is the squared axial component, y is minus
the primitive quadratic form, m is the squared norm after translation,
and J is the absolute moment at an arbitrary positive test body.
The spectral input is the weighted repeated-body gap. -/
theorem repeated_endpoint_moment (gap P x y m j J U : ℝ)
    (hl : 0 < gap) (hP : 0 < P) (hx : 0 ≤ x)
    (spectral : m ≤ x+y/gap) (cs : j^2 ≤ P*m)
    (moment : J^2 ≤ U^2*(2*j^2/P-(x-y))) :
    J^2 ≤ U^2*(x+(1+2/gap)*y) ∧
    J^2 ≤ U^2*(1+2/gap)*(x+y) := by
  have e : 2*j^2/P ≤ 2*m := by
    apply (div_le_iff₀ hP).mpr
    linarith only [cs]
  have b : 2*j^2/P-(x-y) ≤ x+(1+2/gap)*y := by
    calc
      _ ≤ 2*(x+y/gap)-(x-y) := by linarith only [e,spectral]
      _ = _ := by ring
  have first := moment.trans (mul_le_mul_of_nonneg_left b (sq_nonneg U))
  refine ⟨first,first.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg U)
  nlinarith only [mul_nonneg (show 0 ≤ 2/gap by positivity) hx]

end AFEquality
