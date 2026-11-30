import AFEquality.MixedCurvature4

open MeasureTheory Set Matrix
open scoped Topology
noncomputable section
namespace AFEquality.C2Body4

private def dilate (A : C2Body4) (r : ℝ) (hr : 0 ≤ r) : C2Body4 :=
  ⟨r • A.val,fun u => by rw [ambientSupport_scale A.val hr]; exact (A.smooth u).const_smul r⟩

private theorem H_scale (A : C2Body4) (r : ℝ) (hr : 0 ≤ r) (u : Dir 4) :
    (dilate A r hr).H u = r • A.H u := by
  change tangentHessian (ambientSupport (r • A.val)) u = _
  rw [ambientSupport_scale _ hr]
  simpa using tangentHessian_linear_combination (A.smooth u) (A.smooth u) r 0

private theorem scale₁ (A B C D : C2Body4) (r : ℝ) (hr : 0 ≤ r) :
    form (dilate A r hr) B C D = r*form A B C D := by
  unfold form
  change (∫ u, supportFn (r • A.val) u * _ ∂sphereArea 4) = _
  simp_rw [support_scale_body _ _ hr,mul_assoc]
  exact integral_const_mul _ _

private theorem scale₂ (A B C D : C2Body4) (r : ℝ) (hr : 0 ≤ r) :
    form A (dilate B r hr) C D = r*form A B C D := by
  have e (X Y Z : Mat3) : disc3 (r • X) Y Z = r*disc3 X Y Z := by
    simpa using disc3_linear_first r 0 X X Y Z
  unfold form
  simp_rw [H_scale,e,mul_left_comm (supportFn A.val _) r]
  exact integral_const_mul _ _

private theorem scale₃ (A B C D : C2Body4) (r : ℝ) (hr : 0 ≤ r) :
    form A B (dilate C r hr) D = r*form A B C D := by
  rw [form_swap₂₃ A B,scale₂,form_swap₂₃ A C]

private theorem scale₄ (A B C D : C2Body4) (r : ℝ) (hr : 0 ≤ r) :
    form A B C (dilate D r hr) = r*form A B C D := by
  rw [form_swap₃₄ A B,scale₃,form_swap₃₄ A B D]

/-- A derivative of actual four-dimensional Lebesgue volume along a Minkowski
ray. No area representation or first-slot reciprocity is an input. -/
theorem volume_ray_derivative (K X : C2Body4) :
    HasDerivWithinAt (fun t : ℝ => realVolume (K.val+t • X.val))
      (4 * mixedQ (m := 2) ![K.val,K.val] X.val K.val) (Ici 0) 0 := by
  let c₀ := form K K K K
  let c₁ := form X K K K + 3*form K X K K
  let c₂ := 3*form K X X K + 3*form X X K K
  let c₃ := form K X X X + 3*form X X X K
  let c₄ := form X X X X
  let p := fun t : ℝ => ((((c₄*t+c₃)*t+c₂)*t+c₁)*t+c₀)/4
  have eq (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : realVolume (K.val+t • X.val) = p t := by
    let V := K + dilate X t ht
    have h := (realVolume_support_det V.val V.smooth).trans (form_diagonal V).symm
    change 4*realVolume (K.val+t • X.val) = form V V V V at h
    simp only [V,form_add₁,form_add₂,form_add₃,form_add₄,scale₁,scale₂,scale₃,scale₄,
      form_swap₂₃,form_swap₃₄] at h
    dsimp only [p,c₀,c₁,c₂,c₃,c₄]
    simp only [form_swap₂₃,form_swap₃₄]
    linear_combination h / 4
  have dp : HasDerivAt p (c₁ / 4) 0 := by
    let idd := hasDerivAt_id (0:ℝ)
    have d₃ := (idd.const_mul c₄).add_const c₃
    have d₂ := (d₃.mul idd).add_const c₂
    have d₁ := (d₂.mul idd).add_const c₁
    have h := ((d₁.mul idd).add_const c₀).div_const 4
    simpa [p,mul_comm] using h
  have h := actual_mixedQ_symmetrized X K K K
  have coeff : c₁/4 = 4 * mixedQ (m := 2) ![K.val,K.val] X.val K.val := by
    dsimp [c₁]
    linarith only [h]
  rw [←coeff]
  exact dp.hasDerivWithinAt.congr_of_mem eq left_mem_Ici

/-- Equivalence between the full smooth mixed curvature formula and the
classical geometric first variation of ordinary volume. -/
theorem curvature_iff_geometric_first_variation :
    (∀ A B C D : C2Body4, 4 * mixedQ (m := 2) ![C.val,D.val] A.val B.val = form A B C D) ↔
    (∀ K X : C2Body4, HasDerivWithinAt (fun t : ℝ => realVolume (K.val+t • X.val))
      (form X K K K) (Ici 0) 0) := by
  constructor
  · intro mixed K X
    rw [←mixed]
    exact volume_ray_derivative K X
  · intro variation
    apply mixedQ_of_first_variation
    intro W X
    have unique := (uniqueDiffOn_Ici 0 0 left_mem_Ici).eq_deriv _ (volume_ray_derivative X W) (variation X W)
    have pol := actual_mixedQ_symmetrized W X X X
    linarith only [unique,pol]

end AFEquality.C2Body4
