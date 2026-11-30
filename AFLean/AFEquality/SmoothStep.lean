import AFEquality.Bilinear
import AFEquality.Reduction

noncomputable section
namespace AFEquality
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem energySq_nonneg (q : Form V) (sym : ∀ x y, q x y = q y x)
    (T z : V) (hT : 0 < q T T) (prim : ∀ x, q x T = 0 → q x x ≤ 0) :
    0 ≤ energySq q T z := by
  let w := z - (q z T / q T T) • T
  have ho : q w T = 0 := by simp [w,smul_eq_mul,hT.ne']
  have he : q w w = q z z - (q z T)^2/q T T := by
    simp [w,smul_eq_mul,sym T z]
    field_simp
    ring
  have h := prim w ho
  rw [he] at h
  unfold energySq
  rw [mul_div_assoc]
  linarith only [h,div_nonneg (sq_nonneg (q z T)) hT.le]

/-- Convert the signed pairing to a bound using the actual primitive norms. -/
theorem abs_pair_bound (q : Form V) (sym : ∀ x y, q x y = q y x) (T : V)
    (hT : 0 < q T T) (prim : ∀ z, q z T = 0 → q z z ≤ 0)
    (x y : V) (d k : ℝ) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hx : energySq q T x ≤ d^2) (hy : energySq q T y ≤ k^2) :
    |q x y| ≤ k*d := by
  have h := (formSchwarz q sym T hT prim x y).trans (mul_le_mul hx hy (energySq_nonneg q sym T y hT prim) (sq_nonneg d))
  have hs : |q x y|^2 ≤ (k*d)^2 := by simpa only [sq_abs,mul_pow,mul_comm (k^2)] using h
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hk hd)).mp hs

/-- Equations (4), (5), (7), (13), and the integrated matrix inequality
give (11)--(12) for two genuine bilinear forms on one real vector space.
All test vectors, including the next positive direction U, are shared. -/
theorem oneReplacement (q q' : Form V)
    (sym : ∀ x y, q x y = q y x) (sym' : ∀ x y, q' x y = q' y x)
    (R B U g p eabs : V) (C d mass j : ℝ) (hC : 1 ≤ C) (hd : 0 ≤ d) (hj : 0 ≤ j)
    (rpos : 1 ≤ q R R) (rpos' : 1 ≤ q' R R) (bpos' : 1 ≤ q' B B) (upos' : 1 ≤ q' U U)
    (prim : ∀ x, q x R = 0 → q x x ≤ 0)
    (primR : ∀ x, q' x R = 0 → q' x x ≤ 0) (primB : ∀ x, q' x B = 0 → q' x x ≤ 0)
    (testB : energySq q R B ≤ C^2) (testR : energySq q' B R ≤ C^2)
    (axis : 1+2*energySq q' R U/q' U U ≤ C^2)
    (orth : q g R = 0) (low : -d^2 ≤ q g g)
    (bochner : q g g-q' g g ≤ d^2) (swap : q' g R = q g B)
    (absSelf : q' p p = q' g g) (absBall : q' p B = j)
    (lostDiag : -d^2 ≤ q eabs eabs) (lostPair : (q eabs R)^2 ≤ d^2*q R R)
    (tri : mass ≤ q eabs B+q' p R) :
    Real.sqrt (energySq q' U g) ≤ (2*C*(C+1))*d ∧ mass ≤ 4*C*(j+d) ∧
    Nonempty (StepData (2*C) d (Real.sqrt (energySq q' U g)) mass j) := by
  have hC0 : 0 ≤ C := by linarith
  have posR : 0 < q R R := by linarith
  have posR' : 0 < q' R R := by linarith
  have posB' : 0 < q' B B := by linarith
  have posU' : 0 < q' U U := by linarith
  have eg : energySq q R g ≤ d^2 := by simp [energySq,orth]; linarith
  have hm : |q' g R| ≤ C*d := swap ▸ abs_pair_bound q sym R posR prim g B d C hd hC0 eg testB
  have boundDiv (a t : ℝ) (ht : 1 ≤ t) : 2*a^2/t ≤ 2*a^2 := by
    apply (div_le_iff₀ (by linarith : 0 < t)).mpr
    nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ht)]
  have eR : energySq q' R g ≤ 2*(q' g R)^2-q' g g :=
    sub_le_sub_right (boundDiv _ _ rpos') _
  have eR0 := energySq_nonneg q' sym' R g posR' primR
  have cauchy := formSchwarz q' sym' R posR' primR g U
  have ed : -q' g g ≤ energySq q' R g := by
    unfold energySq; linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (sq_nonneg (q' g R))) posR'.le]
  have change := changeDirection (q' g U) (q' g g) (energySq q' R g) (q' U U)
    (energySq q' R U) posU' cauchy ed
  have ch : Real.sqrt (energySq q' U g) ≤ C*Real.sqrt (2*(q' g R)^2-q' g g) := by
    have p1 := change.trans (mul_le_mul_of_nonneg_right axis eR0)
    have p2 := p1.trans (mul_le_mul_of_nonneg_left eR (sq_nonneg C))
    simpa [Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq hC0,energySq] using Real.sqrt_le_sqrt p2
  have ep : energySq q' B p ≤ 2*j^2-q' g g := by
    unfold energySq; rw [absSelf,absBall]; exact sub_le_sub_right (boundDiv _ _ bpos') _
  have el : energySq q R eabs ≤ (2*d)^2 := by
    have h1 : (q eabs R)^2/q R R ≤ d^2 := (div_le_iff₀ posR).mpr lostPair
    unfold energySq; rw [mul_div_assoc]; nlinarith only [h1,lostDiag,sq_nonneg d]
  have eabsB := (le_abs_self _).trans (abs_pair_bound q sym R posR prim eabs B (2*d) C
    (by positivity) hC0 el testB)
  let P := Real.sqrt (2*j^2-q' g g)
  have pn : energySq q' B p ≤ P^2 := by
    dsimp [P]; rw [Real.sq_sqrt ((energySq_nonneg q' sym' B p posB' primB).trans ep)]; exact ep
  have pR := (le_abs_self _).trans (abs_pair_bound q' sym' B posB' primB p R P C
    (Real.sqrt_nonneg _) hC0 pn testR)
  have h := replacementEstimates C d (q g g) (q' g g) (d^2) (q' g R)
    (Real.sqrt (energySq q' U g)) (mass-C*d) j P (q' p R) hC hd low le_rfl bochner
    hm ch hj le_rfl pR (by linarith only [tri,eabsB])
  refine ⟨h.2.1,by nlinarith only [h.2.2,mul_nonneg hC0 hj],⟨?_⟩⟩
  exact {
    oldQ := q g g, newQ := q' g g, ag := d^2, mix := q' g R, pNorm := P, pR := q' p R
    oldBound := low, spectral := le_rfl, bochner := bochner
    pairing := hm.trans (by nlinarith only [mul_nonneg hC0 hd])
    changeAxis := ch.trans (by nlinarith only [mul_nonneg hC0 (Real.sqrt_nonneg (2*(q' g R)^2-q' g g))])
    nextNonneg := hj, absIdentityBound := le_rfl
    testBound := pR.trans (by nlinarith only [mul_nonneg hC0 (show 0 ≤ P from Real.sqrt_nonneg _)])
    triangle := by nlinarith only [tri,eabsB] }

end AFEquality
end
