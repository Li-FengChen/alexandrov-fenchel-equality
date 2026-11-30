import AFEquality.FacetAbsoluteMoment
import AFEquality.TestSupport

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

/-- A centered measure carried by a basis of directions and one extra ray.
The fitted translation interpolates on the basis, independently of all weights. -/
theorem basis_plus_one_fit {n : ℕ} (μ : Measure (Dir n)) [IsFiniteMeasure μ]
    (u : Fin n → Dir n) (w : Dir n) (b : Basis (Fin n) ℝ (Point n))
    (hb : ∀ i, b i = (u i).val)
    (carried : ∀ᵐ x ∂μ, x = w ∨ ∃ i, x = u i)
    (center : ∀ v : Point n, ∫ x, dot v x.val ∂μ = 0)
    (f : Dir n → ℝ) (hf : Continuous f) :
    ∃ v : Point n, (∀ i, dot v (u i).val = f (u i)) ∧
      (∫ x, |f x-dot v x.val| ∂μ) = |∫ x, f x ∂μ| ∧
      ∀ z : Point n, |∫ x, f x ∂μ| ≤ ∫ x, |f x-dot z x.val| ∂μ := by
  classical
  let F : Point n →ₗ[ℝ] ℝ := b.constr ℝ (fun i => f (u i))
  let v : Point n := fun j => F (Pi.single j 1)
  have repr' (x : Point n) : dot v x = F x := by
    have e : ∑ j : Fin n, x j • (Pi.single j 1 : Point n) = x := by
      ext j; simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
    conv_rhs => rw [←e]
    simp [dot,v,map_sum,map_smul,smul_eq_mul,mul_comm]
  have fitted (i) : dot v (u i).val = f (u i) := by
    rw [repr',←hb i]; exact b.constr_basis ℝ _ _
  let d (z : Point n) (x : Dir n) := f x-dot z x.val
  have mean (z) : (∫ x, d z x ∂μ) = ∫ x, f x ∂μ := by
    change (∫ x, f x-dot z x.val ∂μ) = _
    have line : Integrable (fun x : Dir n => dot z x.val) μ :=
      sphere_integrable _ ((dot_continuous z).comp continuous_subtype_val)
    rw [integral_sub (sphere_integrable μ hf) line,center,sub_zero]
  have van (i) : d v (u i)=0 := sub_eq_zero.mpr (fitted i).symm
  refine ⟨v,fitted,?_,fun z => ?_⟩
  · change (∫ x, |d v x| ∂μ) = _
    rw [←mean v]
    rcases le_total 0 (d v w) with h | h
    · have ae := carried.mono fun x hx => show 0 ≤ d v x by
        rcases hx with rfl | ⟨i,rfl⟩
        · exact h
        · rw [van]
      rw [abs_of_nonneg (integral_nonneg_of_ae ae)]
      exact integral_congr_ae (ae.mono fun _ h => abs_of_nonneg h)
    · have ae := carried.mono fun x hx => show d v x ≤ 0 by
        rcases hx with rfl | ⟨i,rfl⟩
        · exact h
        · rw [van]
      rw [abs_of_nonpos (integral_nonpos_of_ae ae),←integral_neg]
      exact integral_congr_ae (ae.mono fun _ h => abs_of_nonpos h)
  · rw [←mean z]
    exact abs_integral_le_integral_abs

/-- Exact simplex endpoint for the genuine virtual-support moment. Only the
support inclusion of the area measure is needed, with no individual masses. -/
theorem simplex_terminal_moment {m : ℕ} (C : Fin m → Body (m+2)) (rep : areaFamily C)
    (T : Body (m+2)) (u : Fin (m+2) → Dir (m+2)) (w : Dir (m+2))
    (b : Basis (Fin (m+2)) ℝ (Point (m+2))) (hb : ∀ i, b i = (u i).val)
    (supp : ∀ x ∈ measureSupport (rep T).choose, x = w ∨ ∃ i, x = u i)
    (f : supportDifferences (m+2)) :
    ∃ v : Point (m+2), areaFamily.moment C rep T (absVal (f-ofBody (pointBody v))) =
      |areaFamily.moment C rep T f| ∧
      ∀ z : Point (m+2), |areaFamily.moment C rep T f| ≤
        areaFamily.moment C rep T (absVal (f-ofBody (pointBody z))) := by
  let μ := (rep T).choose
  letI := (rep T).choose_spec.1
  obtain ⟨v,_,eq,bd⟩ := basis_plus_one_fit μ u w b hb ((ae_on_support μ).mono supp)
    (centroid_of_representation (rep T).choose_spec) f.val (continuous_val f)
  have eval (z : Point (m+2)) : areaFamily.moment C rep T (absVal (f-ofBody (pointBody z))) =
      (∫ x, |f.val x-dot z x.val| ∂μ)/(m+2:ℕ) := by
    change (∫ x, |f.val x-supportFn (pointBody z) x| ∂μ)/_ = _
    simp only [point_support]
  have amt : |areaFamily.moment C rep T f| = |∫ x, f.val x ∂μ|/(m+2:ℕ) := by
    change |(∫ x, f.val x ∂μ)/_| = _
    rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (m+2:ℕ))]
  exact ⟨v,by rw [eval,amt,eq],fun z => by
    rw [amt,eval]; exact div_le_div_of_nonneg_right (bd z) (by positivity)⟩

theorem simplex_terminal_energy {m : ℕ} (C : Fin m → Body (m+2)) (rep : areaFamily C)
    (T : Body (m+2)) (u : Fin (m+2) → Dir (m+2)) (w : Dir (m+2))
    (b : Basis (Fin (m+2)) ℝ (Point (m+2))) (hb : ∀ i, b i = (u i).val)
    (supp : ∀ x ∈ measureSupport (rep T).choose, x = w ∨ ∃ i, x = u i)
    (af : ∀ X Y, mixedQ C X X * mixedQ C Y Y ≤ (mixedQ C X Y)^2)
    (pos : 0 < mixedQ C T T) (f : supportDifferences (m+2)) :
    let q := areaFamily.form C rep
    let t := ofBody T
    ∃ v : Point (m+2), areaFamily.moment C rep T (absVal (f-ofBody (pointBody v))) ≤
      Real.sqrt (q t t * energySq q t f) := by
  intro q t
  obtain ⟨v,e,_⟩ := simplex_terminal_moment C rep T u w b hb supp f
  have pt : 0 < q t t := by simpa only [q,t,areaFamily.form_body_body] using pos
  have axis : energySq q t t = q t t := by unfold energySq; field_simp; ring
  have h := formSchwarz q (areaFamily.form_sym C rep) t pt
    (areaFamily.primitive_of_AF C rep af T pos) f t
  rw [axis,mul_comm] at h
  refine ⟨v,?_⟩
  rw [e,←areaFamily.form_body_right]
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt h)

end AFEquality
