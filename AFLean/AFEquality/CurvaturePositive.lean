import AFEquality.Curvature4
import AFEquality.Analysis
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases

noncomputable section
namespace AFEquality
open Matrix

private theorem congr_comp (P Q A : Mat3) :
    congr3 Q (congr3 P A) = congr3 (P*Q) A := by
  simp only [congr3,transpose_mul,Matrix.mul_assoc]

private theorem congr_hermitian (P A : Mat3) (h : A.IsHermitian) :
    (congr3 P A).IsHermitian := by
  simpa only [congr3, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isHermitian_conjTranspose_mul_mul P h)

private theorem hermitian_coords (A : Mat3) (h : A.IsHermitian) :
    A = sym3 (A 0 0) (A 1 1) (A 2 2) (A 1 2) (A 0 2) (A 0 1) := by
  have hsym (i j : Fin 3) : A i j = A j i := by simpa using h.apply j i
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | apply hsym

private theorem diag_coords (e : Fin 3 → ℝ) :
    diagonal e = diag3 (e 0) (e 1) (e 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem normal_frame (R H : Mat3) (hR : R.PosDef) (hH : H.PosDef) :
    ∃ (P : Mat3) (e : Fin 3 → ℝ), P.det ≠ 0 ∧ (∀ i, 0 < e i) ∧
      congr3 P R = 1 ∧ congr3 P H = diagonal e := by
  let S := hR.posSemidef.sqrt
  have hS : S.transpose = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR.posSemidef.posSemidef_sqrt.isHermitian.eq
  have hSR : S*S = R := hR.posSemidef.sqrt_mul_self
  have hdS : S.det ≠ 0 := by
    intro hz
    have bad := congrArg Matrix.det hSR
    rw [Matrix.det_mul, hz, zero_mul] at bad
    exact hR.det_pos.ne' bad.symm
  let T := S⁻¹
  have hi : S*T = 1 := Matrix.mul_nonsing_inv S hdS.isUnit
  have hT : IsUnit T := Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdS.isUnit)
  have hRT : congr3 T R = 1 := by
    have he : congr3 S 1 = R := by simp [congr3, hS,hSR]
    rw [← he,congr_comp,hi]
    simp [congr3]
  let H' := congr3 T H
  have hH' : H'.PosDef := by
    simpa only [H',congr3,Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.conjTranspose_mul_mul_same ((Matrix.mulVec_injective_iff_isUnit).mpr hT)
  let U := hH'.1.eigenvectorUnitary
  let P := T*(U : Mat3)
  have hU : IsUnit (U : Mat3) := (unitary.toUnits U).isUnit
  have hdiag := hH'.1.star_mul_self_mul_eq_diagonal
  have hstar : star (U : Mat3) = (U : Mat3).transpose := Matrix.conjTranspose_eq_transpose_of_trivial _
  have hunit : (U : Mat3).transpose * (U : Mat3) = 1 := by
    rw [← hstar]
    exact unitary.coe_star_mul_self U
  refine ⟨P,hH'.1.eigenvalues, ((Matrix.isUnit_iff_isUnit_det _).mp (hT.mul hU)).ne_zero,
    hH'.eigenvalues_pos,?_,?_⟩
  · rw [show congr3 P R = congr3 U (congr3 T R) from (congr_comp _ _ _).symm,hRT]
    simpa [congr3] using hunit
  · rw [show congr3 P H = congr3 U H' from (congr_comp _ _ _).symm]
    change (U : Mat3).transpose * H' * (U : Mat3) = _
    rw [← hstar]
    exact hdiag

/-- The complete pointwise mixed-discriminant inequality needed in four ambient
dimensions. Its hypotheses are only symmetry of A and positive definiteness of
the two reference curvature matrices. -/
theorem bochner3 (A R H : Mat3) (hA : A.IsHermitian) (hR : R.PosDef) (hH : H.PosDef) :
    disc3 A A H * disc3 R R H ≤ (disc3 A R H)^2 := by
  obtain ⟨P,e,hP,he,hI,hD⟩ := normal_frame R H hR hH
  let G := congr3 P A
  have hg := hermitian_coords G (congr_hermitian _ _ hA)
  have one_form : (1 : Mat3) = diag3 1 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hn : disc3 (congr3 P A) (congr3 P A) (congr3 P H) *
      disc3 (congr3 P R) (congr3 P R) (congr3 P H) ≤
      (disc3 (congr3 P A) (congr3 P R) (congr3 P H))^2 := by
    change disc3 G G _ * disc3 _ _ _ ≤ (disc3 G _ _)^2
    rw [hg,hD,diag_coords,hI,one_form]
    exact bochner3_diagonal _ _ _ _ _ _ _ _ _ (he 0) (he 1) (he 2)
  simp only [disc3_congr] at hn
  have hs : 0 < (P.det^2)^2 := sq_pos_of_pos (sq_pos_of_ne_zero hP)
  apply (mul_le_mul_left hs).mp
  convert hn using 1 <;> ring
/-- The positive denominator in (9), derived from the reference matrices. -/
theorem disc3_reference_pos (R H : Mat3) (hR : R.PosDef) (hH : H.PosDef) :
    0 < disc3 R R H := by
  obtain ⟨P,e,hP,he,hI,hD⟩ := normal_frame R H hR hH
  have one_form : (1 : Mat3) = diag3 1 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hid : disc3 (congr3 P R) (congr3 P R) (congr3 P H) =
      (e 0+e 1+e 2)/3 := by
    rw [hI,hD,diag_coords,one_form]
    exact (disc3_identity_diagonal (e 0) (e 1) (e 2))
  rw [disc3_congr] at hid
  have h : 0 < P.det^2 * disc3 R R H := hid.symm ▸ div_pos (add_pos (add_pos (he 0) (he 1)) (he 2)) (by norm_num)
  exact pos_of_mul_pos_right h (sq_nonneg _)

/-- Strict positivity of the four-dimensional principal symbol on rank-one inputs. -/
theorem disc3_rankOne_pos (R H : Mat3) (hR : R.PosDef) (hH : H.PosDef)
    (ξ : Fin 3 → ℝ) (hξ : ξ ≠ 0) : 0 < disc3 (vecMulVec ξ ξ) R H := by
  obtain ⟨P,e,hP,he,hI,hD⟩ := normal_frame R H hR hH
  let y := P.transpose.mulVec ξ
  have ht : IsUnit P.transpose :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_transpose]; exact hP.isUnit)
  have hy : y ≠ 0 := fun h => hξ ((Matrix.mulVec_injective_iff_isUnit.mpr ht)
    (h.trans (Matrix.mulVec_zero P.transpose).symm))
  have conj : congr3 P (vecMulVec ξ ξ) = vecMulVec y y := by
    ext i j
    simp [congr3, y, mul_apply,vecMulVec_apply,mulVec,dotProduct,Fin.sum_univ_three]
    ring
  have form : disc3 (vecMulVec y y) 1 (diagonal e) =
      ((e 1+e 2)*(y 0)^2+(e 0+e 2)*(y 1)^2+(e 0+e 1)*(y 2)^2)/6 := by
    simp [disc3, Matrix.det_fin_three, add_apply, Matrix.one_apply,diagonal,vecMulVec_apply]
    ring
  have h0 := add_pos (he 1) (he 2)
  have h1 := add_pos (he 0) (he 2)
  have h2 := add_pos (he 0) (he 1)
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  have hpos : 0 < disc3 (vecMulVec y y) 1 (diagonal e) := by
    rw [form]
    apply div_pos _ (by norm_num)
    fin_cases i
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (mul_pos h0 (sq_pos_of_ne_zero hi)) (by positivity)) (by positivity)
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (by positivity) (mul_pos h1 (sq_pos_of_ne_zero hi))) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos h2 (sq_pos_of_ne_zero hi))
  rw [← conj,← hI,← hD,disc3_congr] at hpos
  exact pos_of_mul_pos_right hpos (sq_nonneg _)

/-- A semidefinite smooth test matrix gives a positive density even if the
test body has vanishing curvature in some directions. -/
theorem disc3_nonneg_of_semidefinite (A R H : Mat3) (hA : A.PosSemidef)
    (hR : R.PosDef) (hH : H.PosDef) : 0 ≤ disc3 A R H := by
  obtain ⟨P,e,hP,he,hI,hD⟩ := normal_frame R H hR hH
  let G := congr3 P A
  have hg : G.PosSemidef := by
    simpa only [G,congr3,Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same P
  have gdiag (i : Fin 3) : 0 ≤ G i i := by
    simpa [dotProduct,mulVec,Pi.single_apply] using hg.2 (Pi.single i 1)
  have form : disc3 G 1 (diagonal e) =
      ((e 1+e 2)*G 0 0+(e 0+e 2)*G 1 1+(e 0+e 1)*G 2 2)/6 := by
    simp [disc3,Matrix.det_fin_three,add_apply,Matrix.one_apply,diagonal]
    ring
  have h : 0 ≤ disc3 G 1 (diagonal e) := by
    rw [form]
    exact div_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (add_pos (he 1) (he 2)).le (gdiag 0))
      (mul_nonneg (add_pos (he 0) (he 2)).le (gdiag 1)))
      (mul_nonneg (add_pos (he 0) (he 1)).le (gdiag 2))) (by norm_num)
  dsimp only [G] at h
  rw [← hI,← hD,disc3_congr] at h
  exact nonneg_of_mul_nonneg_right h (sq_pos_of_ne_zero hP)

open MeasureTheory in
/-- Integrated signed-density estimate (14) in ambient dimension four. -/
theorem bochner4_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (G R H : X → Mat3) (r : X → ℝ)
    (geometry : ∀ᵐ x ∂μ, (G x).IsHermitian ∧ (R x).PosDef ∧ (H x).PosDef)
    (hr : ∀ᵐ x ∂μ, 1 ≤ r x)
    (hi : Integrable (fun x => (r x-1)*disc3 (G x) (G x) (H x)) μ)
    (hj : Integrable (fun x => r x*((disc3 (G x) (R x) (H x))^2/disc3 (R x) (R x) (H x))) μ) :
    (∫ x, (r x-1)*disc3 (G x) (G x) (H x) ∂μ) ≤
      ∫ x, r x*((disc3 (G x) (R x) (H x))^2/disc3 (R x) (R x) (H x)) ∂μ := by
  apply integratedBochner μ r _ _ hr _ _ hi hj
  · filter_upwards [geometry] with x hx
    exact div_nonneg (sq_nonneg _) (disc3_reference_pos _ _ hx.2.1 hx.2.2).le
  · filter_upwards [geometry] with x hx
    exact (le_div_iff₀ (disc3_reference_pos _ _ hx.2.1 hx.2.2)).mpr
      (bochner3 _ _ _ hx.1 hx.2.1 hx.2.2)

end AFEquality
end
