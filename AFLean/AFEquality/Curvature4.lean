import AFEquality.Estimates
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The pointwise inequality (10) in tangent dimension three. The mixed
discriminant is defined by polarizing the actual determinant. -/
namespace AFEquality
noncomputable section
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

def disc3 (A B H : Mat3) : ℝ :=
  ((A+B+H).det - (A+B).det - (B+H).det - (A+H).det + A.det + B.det + H.det)/6

theorem disc3_linear_first (a b : ℝ) (A B R H : Mat3) :
    disc3 (a • A + b • B) R H = a*disc3 A R H + b*disc3 B R H := by
  simp only [disc3,Matrix.det_fin_three,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

def sym3 (x y z u v w : ℝ) : Mat3 :=
  ![![x,w,v], ![w,y,u], ![v,u,z]]

def diag3 (a b c : ℝ) := sym3 a b c 0 0 0

private theorem diag_formulas (x y z u v w a b c : ℝ) :
    let A := sym3 x y z u v w
    let H := diag3 a b c
    let I := diag3 1 1 1
    disc3 A I H = ((b+c)*x+(a+c)*y+(a+b)*z)/6 ∧
    disc3 I I H = (a+b+c)/3 ∧
    disc3 A A H = (a*(y*z-u^2)+b*(x*z-v^2)+c*(x*y-w^2))/3 := by
  dsimp only
  simp [disc3, diag3, sym3, Matrix.det_fin_three, Matrix.add_apply]
  constructor
  · ring
  constructor <;> ring

theorem disc3_identity_diagonal (a b c : ℝ) :
    disc3 (diag3 1 1 1) (diag3 1 1 1) (diag3 a b c) = (a+b+c)/3 :=
  (diag_formulas 0 0 0 0 0 0 a b c).2.1

/-- With R=I and H positive diagonal, this holds for every real symmetric
A, with no positivity assumption on A. -/
theorem bochner3_diagonal (x y z u v w a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let A := sym3 x y z u v w
    let H := diag3 a b c
    let I := diag3 1 1 1
    disc3 A A H * disc3 I I H ≤ (disc3 A I H)^2 := by
  dsimp only
  obtain ⟨h1,h2,h3⟩ := diag_formulas x y z u v w a b c
  rw [h1,h2,h3]
  let p := b+c
  let q := a+c
  let s := a+b+c
  let l := (b+c)*x+(a+c)*y+(a+b)*z
  let k := a*(y*z-u^2)+b*(x*z-v^2)+c*(x*y-w^2)
  have hid : p^2*(l^2-4*s*k) =
      (p^2*(x-z)+(p*q-2*s*c)*(y-z))^2 +
      4*s*a*b*c*(y-z)^2 + 4*s*p^2*(a*u^2+b*v^2+c*w^2) := by
    dsimp [p,q,s,l,k]; ring
  have hs : 0 < s := by dsimp [s]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have h : 0 ≤ p^2*(l^2-4*s*k) := by rw [hid]; positivity
  have h' := nonneg_of_mul_nonneg_right h (sq_pos_of_pos hp)
  change k/3*(s/3) ≤ (l/6)^2
  apply sub_nonneg.mp
  rw [show (l/6)^2-k/3*(s/3) = (l^2-4*s*k)/36 by ring]
  exact div_nonneg h' (by norm_num)

def congr3 (P A : Mat3) : Mat3 := P.transpose * A * P

theorem disc3_congr (P A B H : Mat3) :
    disc3 (congr3 P A) (congr3 P B) (congr3 P H) = P.det^2*disc3 A B H := by
  have hadd (X Y : Mat3) : congr3 P X + congr3 P Y = congr3 P (X+Y) := by
    simp [congr3, Matrix.mul_add, Matrix.add_mul]
  have hdet (X : Mat3) : (congr3 P X).det = P.det^2 * X.det := by
    simp [congr3, Matrix.det_mul, Matrix.det_transpose]; ring
  simp only [disc3, hadd, hdet]
  ring

/-- All triples obtained from normal form by simultaneous congruence.
The matrix P need not be orthogonal and may even be singular. -/
theorem bochner3_congruence (P : Mat3) (x y z u v w a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let A := congr3 P (sym3 x y z u v w)
    let H := congr3 P (diag3 a b c)
    let R := congr3 P (diag3 1 1 1)
    disc3 A A H * disc3 R R H ≤ (disc3 A R H)^2 := by
  dsimp only
  rw [disc3_congr, disc3_congr, disc3_congr]
  have h := mul_le_mul_of_nonneg_left (bochner3_diagonal x y z u v w a b c ha hb hc)
    (sq_nonneg (P.det^2))
  nlinarith only [h]
end
end AFEquality
