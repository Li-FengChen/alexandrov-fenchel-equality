import AFEquality.SmoothStep

noncomputable section
namespace AFEquality

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Resolvent replacement at spectral parameter 2. The mass form is the smooth
weighted L² product, q is its pairing with A. Surjectivity refers to the
smooth test space; no projector or spectral gap at zero is assumed. -/
theorem resolvent_joint_equation (q mass : Form V) (A : V →ₗ[ℝ] V) (R f : V)
    (sym : ∀ x y, q x y = q y x) (msym : ∀ x y, mass x y = mass y x)
    (nonneg : ∀ x, 0 ≤ mass x x) (pair : ∀ x y, q x y = mass x (A y))
    (top : A R = R) (hR : 0 < q R R)
    (primitive : ∀ x, q x R = 0 → q x x ≤ 0)
    (solve : Function.Surjective (fun x : V => (2:ℝ) • x - A x)) :
    ∃ g : V, (2:ℝ) • g - A g = (2:ℝ) • (f - (q f R / q R R) • R) ∧
      q g R = 0 ∧
      mass (A g) (A g) - q g g ≤ energySq q R f ∧
      mass (f-g) (f-g) ≤ energySq q R f ∧
      |q (f-g) (f-g)| ≤ energySq q R f := by
  let c := q f R / q R R
  have axis (x : V) : mass x R = q x R := by rw [pair x R,top]
  have cr : c * q R R = q f R := div_mul_cancel₀ _ hR.ne'
  obtain ⟨g,hg⟩ := solve ((2:ℝ) • (f-c • R))
  have transfer (x : V) : q (A x) R = q x R := by
    exact (axis _).symm.trans ((msym _ _).trans ((pair R x).symm.trans (sym R x)))
  have h := congrArg (fun z : V => q z R) hg
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at h
  rw [transfer,cr] at h
  have og : q g R = 0 := by linarith
  have oa : q (A g) R = 0 := (transfer g).trans og
  have mk : mass R R = q R R := axis _
  have ma : mass R (A g) = 0 := (msym _ _).trans ((axis _).trans oa)
  have cross : q g (A g) = mass (A g) (A g) := (sym _ _).trans (pair _ _)
  have dec : f = c • R + g - (1/2:ℝ) • A g := by
    have e := congrArg (fun z : V => (1/2:ℝ) • z) hg
    simp only [smul_sub,smul_smul] at e
    norm_num at e
    rw [eq_sub_iff_add_eq] at e
    rw [←e]
    rw [show (1/2:ℝ)*(2*c) = c by ring]
    abel
  have defect : energySq q R f =
      c^2*q R R-q g g+mass (A g) (A g)-(1/4:ℝ)*q (A g) (A g) := by
    unfold energySq
    rw [←cr]
    conv_lhs => arg 2; rw [dec]
    simp [sym R g,sym R (A g),sym (A g) g,og,oa,cross,smul_eq_mul]
    field_simp
    ring
  have err : f-g = c • R - (1/2:ℝ) • A g := by rw [dec]; abel
  have me : mass (f-g) (f-g) = c^2*q R R + (1/4:ℝ)*mass (A g) (A g) := by
    rw [err]
    simp [msym (A g) R,ma,mk,smul_eq_mul]; ring
  have qe : q (f-g) (f-g) = c^2*q R R + (1/4:ℝ)*q (A g) (A g) := by
    rw [err]
    simp [sym R (A g),oa,smul_eq_mul]; ring
  have one := mul_nonneg (sq_nonneg c) hR.le
  have two := primitive g og
  have three := nonneg (A g)
  have four := primitive (A g) oa
  refine ⟨g,hg,og,?_,?_,?_⟩
  · linarith only [defect,one,four]
  · linarith only [defect,me,two,three,four]
  · rw [abs_le]
    constructor <;> linarith only [defect,qe,one,two,three,four]

/-- Joint bounds, with the resolvent equation suppressed. -/
theorem resolvent_joint_decomposition (q mass : Form V) (A : V →ₗ[ℝ] V) (R f : V)
    (sym : ∀ x y, q x y = q y x) (msym : ∀ x y, mass x y = mass y x)
    (nonneg : ∀ x, 0 ≤ mass x x) (pair : ∀ x y, q x y = mass x (A y))
    (top : A R = R) (hR : 0 < q R R)
    (primitive : ∀ x, q x R = 0 → q x x ≤ 0)
    (solve : Function.Surjective (fun x : V => (2:ℝ) • x - A x)) :
    ∃ g : V, q g R = 0 ∧
      mass (A g) (A g) - q g g ≤ energySq q R f ∧
      mass (f-g) (f-g) ≤ energySq q R f ∧
      |q (f-g) (f-g)| ≤ energySq q R f := by
  obtain ⟨g,_,pg,joint,me,qe⟩ := resolvent_joint_equation q mass A R f sym msym
    nonneg pair top hR primitive solve
  exact ⟨g,pg,joint,me,qe⟩

/-- Separate bounds for the same jointly controlled correction. -/
theorem resolvent_decomposition (q mass : Form V) (A : V →ₗ[ℝ] V) (R f : V)
    (sym : ∀ x y, q x y = q y x) (msym : ∀ x y, mass x y = mass y x)
    (nonneg : ∀ x, 0 ≤ mass x x) (pair : ∀ x y, q x y = mass x (A y))
    (top : A R = R) (hR : 0 < q R R)
    (primitive : ∀ x, q x R = 0 → q x x ≤ 0)
    (solve : Function.Surjective (fun x : V => (2:ℝ) • x - A x)) :
    ∃ g : V, q g R = 0 ∧
      mass (A g) (A g) ≤ energySq q R f ∧
      -energySq q R f ≤ q g g ∧
      mass (f-g) (f-g) ≤ energySq q R f ∧
      |q (f-g) (f-g)| ≤ energySq q R f := by
  obtain ⟨g,pg,joint,me,qe⟩ := resolvent_joint_decomposition q mass A R f sym msym
    nonneg pair top hR primitive solve
  have h := primitive g pg
  have p := nonneg (A g)
  exact ⟨g,pg,by linarith only [joint,h],by linarith only [joint,p],me,qe⟩

end AFEquality
