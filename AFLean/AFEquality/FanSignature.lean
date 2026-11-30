import AFEquality.FanIncidence
import Mathlib.Analysis.InnerProductSpace.Spectrum

open scoped InnerProductSpace BigOperators
noncomputable section
namespace AFEquality.FanBochnerFour

/-- A self-adjoint form is nonpositive on the orthogonal complement of its
sole positive eigendirection. Zero eigenvalues are allowed. -/
private theorem spectral_primitive {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] (A : U →ₗ[ℝ] U) (hs : A.IsSymmetric) (axis : U)
    (mode : ∀ (t : ℝ) (y : U), y≠0 → A y=t • y → 0 < t → ∃ c : ℝ, y=c • axis)
    (x : U) (orth : ⟪x,axis⟫_ℝ=0) : ⟪x,A x⟫_ℝ ≤ 0 := by
  let d := Module.finrank ℝ U
  let h : Module.finrank ℝ U=d := rfl
  let b := hs.eigenvectorBasis h
  let t := hs.eigenvalues h
  rw [←b.sum_inner_mul_inner x (A x)]
  apply Finset.sum_nonpos
  intro i _
  have eq : A (b i)=t i • b i := hs.apply_eigenvectorBasis h i
  have pair : ⟪b i,A x⟫_ℝ=t i*⟪x,b i⟫_ℝ := by
    rw [←hs,eq,real_inner_smul_left,real_inner_comm x (b i)]
  rw [pair]
  by_cases pos : 0 < t i
  · obtain ⟨c,hc⟩ := mode (t i) (b i) (by simpa using b.toBasis.ne_zero i) eq pos
    rw [hc,real_inner_smul_right,orth]; simp
  · nlinarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt pos) (sq_nonneg ⟪x,b i⟫_ℝ)]

/-- The weighted numerical form on a finite array has Lorentzian signature
(up to its kernel) if its positive modes are exactly the fixed direction. -/
theorem row_primitive {d : ℕ} (r w : Fin d → ℝ)
    (L : Fin d → (Fin d → ℝ) →ₗ[ℝ] ℝ) (hw : ∀ i, 0 < w i)
    (sym : ∀ x y, (∑ i, x i*L i y)=∑ i, y i*L i x)
    (mode : ∀ t (x : Fin d → ℝ), x≠0 → (∀ i, L i x=t*w i*x i) → 0 < t → ∃ c : ℝ, x=c • r)
    (x : Fin d → ℝ) (orth : (∑ i, w i*x i*r i)=0) : (∑ i, x i*L i x) ≤ 0 := by
  let U := EuclideanSpace ℝ (Fin d)
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let s (i) := Real.sqrt (w i)
  have nz (i) : s i≠0 := (Real.sqrt_pos.mpr (hw i)).ne'
  have sq (i) : s i*s i=w i := Real.mul_self_sqrt (hw i).le
  let unpack : U →ₗ[ℝ] (Fin d → ℝ) :=
    LinearMap.pi (fun i => (s i)⁻¹ • ((LinearMap.proj i).comp e.toLinearMap))
  let pack (y : Fin d → ℝ) : U := e.symm (fun i => s i*y i)
  let A : U →ₗ[ℝ] U := e.symm.toLinearMap.comp
    (LinearMap.pi (fun i => (s i)⁻¹ • ((L i).comp unpack)))
  have un (y : U) (i) : unpack y i=y i/s i := by change (s i)⁻¹*y i=_; rw [div_eq_inv_mul]
  have pk (y) (i) : pack y i=s i*y i := rfl
  have back (y) : unpack (pack y)=y := by funext i; rw [un,pk]; field_simp [nz]
  have inv (y : U) : pack (unpack y)=y := by ext i; rw [pk,un]; field_simp [nz]
  have av (y : U) (i) : A y i=L i (unpack y)/s i := by
    change (s i)⁻¹ * L i (unpack y)=_; rw [div_eq_inv_mul]
  have pair (y z : U) : ⟪y,A z⟫_ℝ=∑ i, unpack y i*L i (unpack z) := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    change A z i*y i=_
    rw [av,un]; ring
  have hs : A.IsSymmetric := by
    intro y z
    rw [real_inner_comm z (A y),pair,pair,sym]
  have convertMode (t : ℝ) (y : U) (ne : y≠0) (eig : A y=t • y) (pos : 0 < t) :
      ∃ c : ℝ, y=c • pack r := by
    have ne' : unpack y≠0 := by
      intro killed
      apply ne
      rw [←inv y,killed]; ext i; change s i*0=0; ring
    have row (i) : L i (unpack y)=t*w i*unpack y i := by
      have v := congrArg (fun b : U => b i) eig
      change A y i=t*y i at v
      rw [av] at v
      rw [(div_eq_iff (nz i)).mp v,un,←sq]
      field_simp [nz]; ring
    obtain ⟨c,hc⟩ := mode t _ ne' row pos
    refine ⟨c,?_⟩
    rw [←inv y,hc]; ext i
    change s i*(c*r i)=c*(s i*r i); ring
  have orth' : ⟪pack x,pack r⟫_ℝ=0 := by
    rw [←orth,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (s i*r i)*(s i*x i)=_
    rw [←sq]; ring
  have bound := spectral_primitive A hs (pack r) convertMode (pack x) orth'
  rwa [pair,back] at bound

end AFEquality.FanBochnerFour
