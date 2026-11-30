import AFEquality.Estimates
import Mathlib.Analysis.InnerProductSpace.l2Space

open scoped InnerProductSpace
noncomputable section
namespace AFEquality

private theorem window_mode (l x : ℝ) (hl : l = 1 ∨ l ≤ 0) :
    let y := if -1 ≤ l ∧ l ≤ 0 then (1+l/2)*x else 0
    let d := |l| * x^2
    (l*y)*(l*y) - y*(l*y) ≤ d ∧ y*(l*y) ≤ 0 ∧ (x-y)*(x-y) ≤ d ∧
      (x-y)*(l*(x-y)) ≤ d ∧ -((x-y)*(l*(x-y))) ≤ d := by
  dsimp only
  by_cases h : -1 ≤ l ∧ l ≤ 0
  · rw [if_pos h,abs_of_nonpos h.2]
    have h1 : 0 ≤ 3+l := by linarith [h.1]
    have h2 : 0 ≤ 4+l := by linarith [h.1]
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+l by linarith [h.1]) h.2
    have h3 : 0 ≤ 4-l^2 := by nlinarith only [hh,h.1]
    have n := neg_nonneg.mpr h.2
    refine ⟨?_,?_,?_,?_,?_⟩
    · nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg n (sq_nonneg l)) h1) (sq_nonneg x)]
    · nlinarith only [mul_nonpos_of_nonpos_of_nonneg h.2 (sq_nonneg ((1+l/2)*x))]
    · nlinarith only [mul_nonneg (mul_nonneg n h2) (sq_nonneg x)]
    · nlinarith only [mul_nonpos_of_nonpos_of_nonneg h.2 (sq_nonneg (x-(1+l/2)*x)),
        mul_nonneg n (sq_nonneg x)]
    · nlinarith only [mul_nonneg (mul_nonneg n h3) (sq_nonneg x)]
  · rw [if_neg h]
    simp only [mul_zero,zero_mul,sub_zero]
    have m := (modeBounds l (x^2) (sq_nonneg _) hl).2.2.2
    rw [discarded,if_neg h] at m
    refine ⟨mul_nonneg (abs_nonneg l) (sq_nonneg x),le_rfl,?_,?_,?_⟩
    · nlinarith only [m]
    · nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self l) (sq_nonneg x)]
    · nlinarith only [mul_le_mul_of_nonneg_right (neg_le_abs l) (sq_nonneg x)]

/-- With a complete eigenbasis and a finite low spectral window the correction
belongs to the original test space. Both maps are defined only on that space;
no bounded extension of the differential operator on the Hilbert space is required. -/
theorem spectral_window_on_tests {ι V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J A : V →ₗ[ℝ] H) (b : HilbertBasis ι ℝ H) (l : ι → ℝ) (top : ι)
    (one : l top = 1) (neg : ∀ i, i ≠ top → l i ≤ 0)
    (S : Finset ι) (window : ∀ i, i ∈ S ↔ -1 ≤ l i ∧ l i ≤ 0)
    (v : ι → V) (lift : ∀ i ∈ S, J (v i) = b i)
    (diag : ∀ z i, ⟪b i,A z⟫_ℝ = l i * ⟪b i,J z⟫_ℝ) (f : V) :
    let d := 2*⟪b top,J f⟫_ℝ^2 - ⟪J f,A f⟫_ℝ
    ∃ g : V, ⟪b top,J g⟫_ℝ = 0 ∧
      ‖A g‖^2 - ⟪J g,A g⟫_ℝ ≤ d ∧ ⟪J g,A g⟫_ℝ ≤ 0 ∧
      ‖J (f-g)‖^2 ≤ d ∧ |⟪J (f-g),A (f-g)⟫_ℝ| ≤ d := by
  classical
  let c (i : ι) (z : H) := ⟪b i,z⟫_ℝ
  let g : V := ∑ i ∈ S, ((1+l i/2)*c i (J f)) • v i
  have cg (i : ι) : c i (J g) = if -1 ≤ l i ∧ l i ≤ 0 then (1+l i/2)*c i (J f) else 0 := by
    change ⟪b i,J (∑ j ∈ S, ((1+l j/2)*c j (J f)) • v j)⟫_ℝ = _
    rw [map_sum,inner_sum]
    have ident (j : ι) (hj : j ∈ S) :
        ⟪b i,J (((1+l j/2)*c j (J f)) • v j)⟫_ℝ = if i=j then (1+l j/2)*c j (J f) else 0 := by
      rw [map_smul,lift j hj,real_inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
      split <;> simp
    rw [Finset.sum_congr rfl ident]
    simp [window i]
  have ce (i : ι) : c i (J (f-g)) = c i (J f) - c i (J g) := by
    unfold c; rw [map_sub,inner_sub_right]
  have da (z : V) (i : ι) : c i (A z) = l i * c i (J z) := diag z i
  have pair (x y : H) : HasSum (fun i => c i x * c i y) ⟪x,y⟫_ℝ := by
    simpa only [c,real_inner_comm x] using b.hasSum_inner_mul_inner x y
  let t : H := (2*c top (J f)) • b top - J f
  have td : ⟪t,A f⟫_ℝ = 2*c top (J f)^2 - ⟪J f,A f⟫_ℝ := by
    dsimp only [t]
    rw [inner_sub_left,real_inner_smul_left,diag,one,one_mul]
    unfold c; ring
  have dt (i : ι) : c i t * c i (A f) = |l i| * (c i (J f))^2 := by
    rw [da]
    change ⟪b i,(2*c top (J f)) • b top - J f⟫_ℝ * _ = _
    rw [inner_sub_right,real_inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
    by_cases h : i=top
    · subst i; rw [if_pos rfl,one,abs_one]; unfold c; ring
    · rw [if_neg h,abs_of_nonpos (neg _ h)]; unfold c; ring
  have sums : HasSum (fun i => |l i| *(c i (J f))^2)
      (2*c top (J f)^2 - ⟪J f,A f⟫_ℝ) := by
    simpa only [← dt, ← td] using pair t (A f)
  have modes (i : ι) := window_mode (l i) (c i (J f))
    (if h : i=top then Or.inl (h ▸ one) else Or.inr (neg i h))
  simp only [←cg,←ce,←da] at modes
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · change c top (J g) = 0
    simp [cg,one]
  · rw [←real_inner_self_eq_norm_sq]
    exact hasSum_le (fun i => (modes i).1) ((pair (A g) (A g)).sub (pair (J g) (A g))) sums
  · exact hasSum_le (fun i => (modes i).2.1) (pair (J g) (A g)) hasSum_zero
  · rw [←real_inner_self_eq_norm_sq]
    exact hasSum_le (fun i => (modes i).2.2.1) (pair (J (f-g)) (J (f-g))) sums
  · apply abs_le.mpr
    constructor
    · exact neg_le.mp (hasSum_le (fun i => (modes i).2.2.2.2) (pair (J (f-g)) (A (f-g))).neg sums)
    · exact hasSum_le (fun i => (modes i).2.2.2.1) (pair (J (f-g)) (A (f-g))) sums

end AFEquality
