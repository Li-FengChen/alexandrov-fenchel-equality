import AFEquality.SmoothAbsolute
import AFEquality.ResolventStep

open Real
noncomputable section
namespace AFEquality
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- One replacement entirely on the smooth test space. J and J' are the
absolute moments. All uses of nonsmooth diagonal evaluations have disappeared.
The two moment hypotheses are scalar consequences of smooth Schwarz. -/
theorem replacement_from_smooth_moments (q q' m : Form V) (A : V →ₗ[ℝ] V)
    (R B U f : V) (C : ℝ) (hC : 1 ≤ C)
    (sym : ∀ x y, q x y = q y x) (sym' : ∀ x y, q' x y = q' y x)
    (msym : ∀ x y, m x y = m y x) (nn : ∀ x, 0 ≤ m x x)
    (pair : ∀ x y, q x y = m x (A y)) (top : A R = R)
    (solve : Function.Surjective (fun x : V => (2:ℝ) • x - A x))
    (rp : 0 < q R R) (rp' : 1 ≤ q' R R) (up : 0 < q' U U)
    (pr : ∀ x, q x R=0 → q x x ≤ 0) (pr' : ∀ x, q' x R=0 → q' x x ≤ 0)
    (testB : energySq q R B ≤ C^2)
    (axis : 1+2*energySq q' R U/q' U U ≤ C^2)
    (bochner : ∀ g, q g g-q' g g ≤ m (A g) (A g))
    (swap : ∀ g, q' g R=q g B)
    (J J' : V → ℝ) (pos : ∀ z, 0 ≤ J' z) (tri : ∀ w z, J (w+z) ≤ J w+J z)
    (oldMom : ∀ z, (J z)^2 ≤ (2*m z z-q z z)*C^2)
    (newMom : ∀ z, (J z)^2 ≤ (2*(J' z)^2-q' z z)*C^2)
    (L : Set V) (lin : ∀ g l, l ∈ L → q' (g-l) (g-l)=q' g g) :
    let d := Real.sqrt (energySq q R f)
    ∃ g, Real.sqrt (energySq q' U g) ≤ 2*C^2*d ∧
      ∀ l ∈ L, J (f-l) ≤ 4*C*(J' (g-l)+d) := by
  let d := Real.sqrt (energySq q R f)
  have hdn : 0 ≤ d := Real.sqrt_nonneg _
  have hd : d^2 = energySq q R f := Real.sq_sqrt (energySq_nonneg q sym R f rp pr)
  have hc : 0 ≤ C := by linarith
  have rpos : 0 < q' R R := by linarith
  obtain ⟨g,orth,ag,low,em,eq⟩ := resolvent_decomposition q m A R f sym msym nn pair top rp pr solve
  rw [←hd] at ag low em eq
  have lower : -(2*d^2) ≤ q' g g := by linarith only [low,ag,bochner g]
  have eg : energySq q R g ≤ d^2 := by simp [energySq,orth]; linarith only [low]
  have proj : (q' g R)^2 ≤ (C*d)^2 := by
    rw [swap,←sq_abs (q g B)]
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hc hdn)).mpr
      (abs_pair_bound q sym R rp pr g B d C hdn hc eg testB)
  have div : (q' g R)^2/q' R R ≤ (C*d)^2 := by
    apply (div_le_iff₀ rpos).mpr
    exact proj.trans (le_mul_of_one_le_right (sq_nonneg _) rp')
  have base : energySq q' R g ≤ 4*C^2*d^2 := by
    unfold energySq; rw [mul_div_assoc]
    have sqc : 1 ≤ C^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hC) (by linarith : 0 ≤ C+1)]
    nlinarith only [div,lower,mul_le_mul_of_nonneg_right sqc (sq_nonneg d)]
  have ed : -q' g g ≤ energySq q' R g := by
    unfold energySq; linarith [div_nonneg (mul_nonneg zero_le_two (sq_nonneg (q' g R))) rpos.le]
  have change := changeDirection (q' g U) (q' g g) (energySq q' R g) (q' U U)
    (energySq q' R U) up (formSchwarz q' sym' R rpos pr' g U) ed
  have bnd : energySq q' U g ≤ (2*C^2*d)^2 := by
    apply change.trans
    calc
      _ ≤ C^2 * energySq q' R g := mul_le_mul_of_nonneg_right axis (energySq_nonneg q' sym' R g rpos pr')
      _ ≤ C^2*(4*C^2*d^2) := mul_le_mul_of_nonneg_left base (sq_nonneg _)
      _ = _ := by ring
  refine ⟨g,(Real.sqrt_le_sqrt bnd).trans_eq (Real.sqrt_sq (by positivity)),?_⟩
  intro l hl
  have lost : 2*m (f-g) (f-g)-q (f-g) (f-g) ≤ 3*d^2 := by
    linarith only [em,(abs_le.mp eq).1]
  have rem : 2*(J' (g-l))^2-q' (g-l) (g-l) ≤ 2*(J' (g-l))^2+2*d^2 := by
    rw [lin _ _ hl]; linarith only [lower]
  apply reverse_from_smooth_moments C d _ _ _ _ _ _ hC hdn (pos _) lost rem (oldMom _) (newMom _)
  simpa only [sub_add_sub_cancel] using tri (f-g) (g-l)

end AFEquality
