import AFEquality.MixedArea4

open MeasureTheory Set Filter Matrix
open scoped Topology ENNReal
noncomputable section
namespace AFEquality

private theorem matrix_upper (T : Mat3) (sym : T.IsHermitian) (k : ℝ)
    (hk : 0 ≤ k) (bound : ∀ i j, |T i j| ≤ k) : ((3*k) • (1 : Mat3)-T).PosSemidef := by
  constructor
  · exact (show ((3*k) • (1 : Mat3)).IsHermitian by simp [Matrix.IsHermitian]).sub sym
  intro x
  have field (i j : Fin 3) : 2*(x i*(T i j*x j)) ≤ k*((x i)^2+(x j)^2) := by
    have h := le_abs_self (x i*(T i j*x j))
    simp only [abs_mul] at h
    have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bound i j) (abs_nonneg (x j)))
      (abs_nonneg (x i))
    have s := mul_nonneg hk (sq_nonneg (|x i|-|x j|))
    rw [sub_sq,sq_abs,sq_abs] at s
    nlinarith only [h,b,s]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => field i j
  simp only [sub_mulVec,smul_mulVec_assoc,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,star_trivial]
  simp only [dotProduct,mulVec,Fin.sum_univ_three] at hh ⊢
  linarith only [hh]

def standardBall4 : C2Body4 := ⟨euclideanBall 4,ballSupport_C2 (euclideanBall_isUnit 4)⟩

/-- Uniform domination for a fixed smooth test Z. Its constant is independent
of both remaining curvature matrices, even when they degenerate. -/
theorem C2Body4.density_dominated (Z : C2Body4) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ (C D : C2Body4) (u : Dir 4),
      Z.mixedDensity C D u ≤ b * standardBall4.mixedDensity C D u := by
  let F := fun p : Dir 4 × (Fin 3 × Fin 3) => |Z.H p.1 p.2.1 p.2.2|
  have cf : Continuous F := by
    have H := tangentHessian_continuous Z.smooth
    apply continuous_prod_of_discrete_right.mpr
    intro j
    exact (((continuous_apply j.2).comp (continuous_apply j.1)).comp H).abs
  obtain ⟨k,bound⟩ := (isCompact_range cf).bddAbove
  let K := max k 0
  have pos : 0 ≤ K := le_max_right _ _
  refine ⟨3*K,by positivity,?_⟩
  intro C D u
  have hp := matrix_upper (Z.H u) (tangentHessian_support_posSemidef (Z.smooth u)).isHermitian K pos
    (fun i j => (bound (mem_range_self (u,i,j))).trans (le_max_left _ _))
  have h := disc3_nonneg_psd _ _ _ hp (tangentHessian_support_posSemidef (C.smooth u))
    (tangentHessian_support_posSemidef (D.smooth u))
  have e := disc3_linear_first (3*K) (-1) 1 (Z.H u) (C.H u) (D.H u)
  simp only [neg_one_smul,←sub_eq_add_neg,neg_one_mul] at e
  rw [e] at h
  have ball (v : Dir 4) : standardBall4.H v = 1 := tangentHessian_unitBall (euclideanBall_isUnit 4) v
  simp only [mixedDensity,ball]
  linarith only [h]

end AFEquality
