import AFEquality.SmoothStep

open Filter
open scoped Topology
noncomputable section
namespace AFEquality
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Pass Schwarz on smooth tests to absolute moments using only a one-sided
diagonal bound. No form evaluation on a nonsmooth absolute value occurs. -/
theorem smooth_abs_moment_bound (q : Form V) (sym : ∀ x y, q x y = q y x)
    (T B w : V) (hT : 0 < q T T) (pr : ∀ z, q z T = 0 → q z z ≤ 0)
    (p : ℕ → V) (mt mb : ℝ) (diag : ∀ j, q w w ≤ q (p j) (p j))
    (lt : Tendsto (fun j => q (p j) T) atTop (𝓝 mt))
    (lb : Tendsto (fun j => q (p j) B) atTop (𝓝 mb)) :
    mb^2 ≤ (2*mt^2/q T T-q w w)*energySq q T B := by
  apply le_of_tendsto_of_tendsto' (lb.pow 2)
    (((((tendsto_const_nhds (x := (2:ℝ))).mul (lt.pow 2)).div_const _).sub_const _).mul_const _)
  intro j
  exact (formSchwarz q sym T hT pr (p j) B).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (diag j) _)
      (energySq_nonneg q sym T B hT pr))

/-- Reverse replacement in terms of the two smooth-test moment bounds.
The first is used on f-g, the second on g minus any fixed translation. -/
theorem reverse_from_smooth_moments (C d j mass err trans x y : ℝ)
    (hC : 1 ≤ C) (hd : 0 ≤ d) (hj : 0 ≤ j)
    (hx : x ≤ 3*d^2) (hy : y ≤ 2*j^2+2*d^2)
    (he : err^2 ≤ x*C^2) (ht : trans^2 ≤ y*C^2) (tri : mass ≤ err+trans) :
    mass ≤ 4*C*(j+d) := by
  have hc : 0 ≤ C := by linarith
  have e : err ≤ 2*C*d := by
    apply le_trans (le_abs_self _)
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    nlinarith only [he,mul_le_mul_of_nonneg_right hx (sq_nonneg C),sq_nonneg (C*d)]
  have t : trans ≤ 2*C*(j+d) := by
    apply le_trans (le_abs_self _)
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    nlinarith only [ht,mul_le_mul_of_nonneg_right hy (sq_nonneg C),
      mul_nonneg (sq_nonneg C) (mul_nonneg hj hd),sq_nonneg (C*j),sq_nonneg (C*d)]
  nlinarith only [tri,e,t,mul_nonneg hc hj]

end AFEquality
