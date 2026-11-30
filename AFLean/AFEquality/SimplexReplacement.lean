import AFEquality.ResolventStep
import AFEquality.Geometry
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open scoped BigOperators
noncomputable section
namespace AFEquality

/-- On the active facet coordinates a positive definite mass and the ordinary
AF sign condition already imply existence of the resolvent. -/
theorem finite_resolvent_equation {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (q m : Form V) (A : V →ₗ[ℝ] V) (r f : V)
    (sym : ∀ x y, q x y = q y x) (msym : ∀ x y, m x y = m y x)
    (positive : ∀ x : V, x ≠ 0 → 0 < m x x)
    (pair : ∀ x y, q x y = m x (A y)) (top : A r = r) (hr : 0 < q r r)
    (primitive : ∀ x, q x r = 0 → q x x ≤ 0) :
    ∃ g : V, (2:ℝ) • g - A g = (2:ℝ) • (f - (q f r / q r r) • r) ∧
      q g r = 0 ∧
      m (A g) (A g) - q g g ≤ energySq q r f ∧
      m (f-g) (f-g) ≤ energySq q r f ∧
      |q (f-g) (f-g)| ≤ energySq q r f := by
  have nonneg (x : V) : 0 ≤ m x x := by
    by_cases h : x=0
    · simp [h]
    · exact (positive x h).le
  apply resolvent_joint_equation q m A r f sym msym nonneg pair top hr primitive
  let D : V →ₗ[ℝ] V := (2:ℝ) • LinearMap.id - A
  change Function.Surjective D
  apply LinearMap.surjective_of_injective
  apply (LinearMap.ker_eq_bot).mp
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  have eq : (2:ℝ) • x = A x := sub_eq_zero.mp (show D x=0 from hx)
  have transfer : q (A x) r = q x r := by
    calc
      _ = m (A x) r := by rw [pair,top]
      _ = m r (A x) := msym _ _
      _ = q r x := (pair _ _).symm
      _ = q x r := sym _ _
  have ortho : q x r = 0 := by
    rw [← eq,map_smul,LinearMap.smul_apply,smul_eq_mul] at transfer
    linarith
  have sign := primitive x ortho
  rw [pair,←eq,map_smul,smul_eq_mul] at sign
  by_contra hn
  linarith only [sign,positive x hn]

/-- Joint finite-dimensional estimates. -/
theorem finite_replacement_resolvent {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (q m : Form V) (A : V →ₗ[ℝ] V) (r f : V)
    (sym : ∀ x y, q x y = q y x) (msym : ∀ x y, m x y = m y x)
    (positive : ∀ x : V, x ≠ 0 → 0 < m x x)
    (pair : ∀ x y, q x y = m x (A y)) (top : A r = r) (hr : 0 < q r r)
    (primitive : ∀ x, q x r = 0 → q x x ≤ 0) :
    ∃ g : V, q g r = 0 ∧
      m (A g) (A g) - q g g ≤ energySq q r f ∧
      m (f-g) (f-g) ≤ energySq q r f ∧
      |q (f-g) (f-g)| ≤ energySq q r f := by
  obtain ⟨g,_,pg,joint,me,qe⟩ := finite_resolvent_equation q m A r f sym msym
    positive pair top hr primitive
  exact ⟨g,pg,joint,me,qe⟩

/-- Homogeneous facet coordinates for the simplex with normals e_i and
minus the sum of the e_i. The common residual is uniquely forced by summation. -/
theorem simplex_facet_fit {n : ℕ} (b : Fin n → ℝ) (b₀ : ℝ) :
    ∃ (a : ℝ) (v : Fin n → ℝ), (∀ i, b i-v i=a) ∧
      b₀+∑ i, v i=a ∧ a=(b₀+∑ i, b i)/(n+1) := by
  let a : ℝ := (b₀+∑ i, b i)/(n+1)
  refine ⟨a,fun i => b i-a,fun i => by ring,?_,rfl⟩
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp [a]; field_simp; ring

/-- Symmetry forces the active rows to ignore the choice of extension off the
active coordinates. No lower bound on any nonzero diagonal mass is required. -/
theorem facet_rows_descend {ι : Type*} [Fintype ι] (active : Set ι)
    (row : ι → (ι → ℝ) → ℝ)
    (symm : ∀ x y : ι → ℝ, ∑ j, x j * row j y = ∑ j, y j * row j x)
    (inactive : ∀ j ∉ active, ∀ x, row j x = 0)
    {x y : ι → ℝ} (eq : ∀ j ∈ active, x j = y j) (i : ι) :
    row i x = row i y := by
  classical
  let e : ι → ℝ := Pi.single i 1
  have readRow (z : ι → ℝ) : (∑ j, e j * row j z) = row i z := by
    simp [e,Pi.single_apply,ite_mul]
  rw [←readRow x,←readRow y,symm e x,symm e y]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ∈ active
  · rw [eq j h]
  · rw [inactive j h,mul_zero,mul_zero]

/-- Summation of facewise AF with the inactive directions retained in both sums. -/
theorem facet_signed_comparison {ι : Type*} [Fintype ι] (r t a b c : ι → ℝ)
    (inner : ∀ i, 0 ≤ t i) (nested : ∀ i, t i ≤ r i)
    (mass : ∀ i, 0 ≤ a i) (zero : ∀ i, a i=0 → c i=0)
    (faceAF : ∀ i, 0 < a i → c i*a i ≤ (b i)^2) :
    (∑ i, (r i-t i)*c i) ≤ ∑ i, r i*((b i)^2/a i) := by
  apply Finset.sum_le_sum
  intro i _
  rcases eq_or_lt_of_le (mass i) with h | h
  · simp only [←h,zero i h.symm,div_zero,mul_zero,le_refl]
  · have u := (le_div_iff₀ h).mpr (faceAF i h)
    exact (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr (nested i))).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ (inner i)) (div_nonneg (sq_nonneg _) h.le))

end AFEquality
