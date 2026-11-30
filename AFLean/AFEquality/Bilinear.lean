import AFEquality.Estimates

/-! Lemma 2 on a real vector space. The sole sign hypothesis is that the
quadratic form is nonpositive on the hyperplane orthogonal to T. -/
noncomputable section
namespace AFEquality

private theorem quadratic_gram (a b c : ℝ) (ha0 : 0 ≤ a) (h : ∀ t : ℝ, 0 ≤ a*t^2 + 2*b*t + c) :
    b^2 ≤ a*c := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · simp [hb]
    · have ht := h (-(c+1)/(2*b))
      have hval : 2*b*(-(c+1)/(2*b)) = -(c+1) := by field_simp
      linarith [hval]
  · have hc := h (-b/a)
    have hp : 0 ≤ a^2*(a*(-b/a)^2 + 2*b*(-b/a) + c) := mul_nonneg (sq_nonneg a) hc
    have hid : a^2*(a*(-b/a)^2+2*b*(-b/a)+c) = a*(a*c-b^2) := by field_simp; ring
    rw [hid] at hp
    have ha' := lt_of_le_of_ne ha0 (Ne.symm ha)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp ha')

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] V →ₗ[ℝ] ℝ

def energySq (q : Form V) (T x : V) : ℝ := 2*(q x T)^2 / q T T - q x x

/-- The Gram inequality is derived by testing all real combinations of two
primitive vectors. In particular, the argument is valid for degenerate forms. -/
theorem primitiveGram (q : Form V) (sym : ∀ x y, q x y = q y x) (T x y : V)
    (primitive : ∀ z, q z T = 0 → q z z ≤ 0) (hx : q x T = 0) (hy : q y T = 0) :
    (q x y)^2 ≤ (-q x x)*(-q y y) := by
  have ht (t : ℝ) := primitive (t • x + y) (by simp [hx,hy])
  have hs (t : ℝ) : 0 ≤ (-q x x)*t^2 + 2*(-q x y)*t + (-q y y) := by
    have hv := ht t
    simp [sym y x, smul_eq_mul] at hv
    nlinarith only [hv]
  simpa using quadratic_gram (-q x x) (-q x y) (-q y y) (neg_nonneg.mpr (primitive x hx)) hs

/-- Cauchy--Schwarz for the original, indefinite bilinear form, as in (4). -/
theorem formSchwarz (q : Form V) (sym : ∀ x y, q x y = q y x) (T : V)
    (hT : 0 < q T T) (primitive : ∀ z, q z T = 0 → q z z ≤ 0) (x y : V) :
    (q x y)^2 ≤ energySq q T x * energySq q T y := by
  let v (z : V) := z - (q z T/q T T) • T
  have hv (z : V) : q (v z) T = 0 := by
    simp [v, smul_eq_mul, ne_of_gt hT]
  have hxy (z w : V) : q (v z) (v w) = q z w - q z T*q w T/q T T := by
    simp [v, smul_eq_mul, sym T w]
    field_simp
    ring
  let a (z : V) := q z T / Real.sqrt (q T T)
  have ha (z w : V) : a z * a w = q z T * q w T / q T T := by
    unfold a
    rw [div_mul_div_comm, Real.mul_self_sqrt hT.le]
  have hpos (z : V) : 0 ≤ -q (v z) (v z) := neg_nonneg.mpr (primitive _ (hv z))
  have hg := primitiveGram q sym T (v x) (v y) primitive (hv x) (hv y)
  have hs := lorentzSchwarz (a x) (a y) (-q (v x) (v x)) (-q (v y) (v y))
    (-q (v x) (v y)) (hpos x) (hpos y) (by simpa using hg)
  simp only [sq, ha, hxy] at hs
  unfold energySq
  convert hs using 1 <;> ring

/-- A null vector perpendicular to a positive vector annihilates the whole form. -/
theorem radical_of_normalized (q : Form V) (sym : ∀ x y, q x y = q y x) (T : V)
    (hT : 0 < q T T) (primitive : ∀ z, q z T = 0 → q z z ≤ 0) (x : V)
    (h1 : q x T = 0) (h2 : q x x = 0) (y : V) : q x y = 0 := by
  have h := formSchwarz q sym T hT primitive x y
  simp [energySq,h1,h2] at h
  exact h

end AFEquality
