import AFEquality.FanBochnerFour

open scoped BigOperators
noncomputable section
namespace AFEquality.FanBochnerFour

private theorem eigen_upper {d : ℕ} (r w : Fin d → ℝ)
    (L : Fin d → (Fin d → ℝ) →ₗ[ℝ] ℝ) (hr : ∀ i, 0 < r i) (hw : ∀ i, 0 < w i)
    (fix : ∀ i, L i r=w i*r i)
    (positive : ∀ i y, (∀ j, 0 ≤ y j) → y i=0 → 0 ≤ L i y)
    (t : ℝ) (x : Fin d → ℝ) (nz : x≠0) (eig : ∀ i, L i x=t*w i*x i) : t ≤ 1 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, x i≠0 := by
    by_contra! none; exact nz (funext none)
  have maxBound (y : Fin d → ℝ) (pos : 0 < y i) (eq : ∀ j, L j y=t*w j*y j) : t ≤ 1 := by
    obtain ⟨k,_,best⟩ := Finset.exists_max_image Finset.univ (fun j => y j/r j) ⟨i,Finset.mem_univ _⟩
    let c := y k/r k
    have cp : 0 < c := (div_pos pos (hr i)).trans_le (best i (Finset.mem_univ _))
    have atK : c*r k=y k := div_mul_cancel₀ _ (hr k).ne'
    have maj (j) : y j ≤ c*r j := (div_le_iff₀ (hr j)).mp (best j (Finset.mem_univ _))
    have test := positive k (c • r-y)
      (fun j => sub_nonneg.mpr (maj j)) (sub_eq_zero.mpr atK)
    rw [map_sub,map_smul,smul_eq_mul,fix,eq] at test
    have yp : 0 < y k := atK ▸ mul_pos cp (hr k)
    have lhs : c*(w k*r k)=w k*y k := by rw [←atK]; ring
    rw [lhs] at test
    have cmp : t*(w k*y k) ≤ 1*(w k*y k) := by
      simpa only [one_mul,mul_assoc] using (sub_nonneg.mp test)
    exact le_of_mul_le_mul_right cmp (mul_pos (hw k) yp)
  rcases lt_or_gt_of_ne hi with neg|pos
  · exact maxBound (-x) (neg_pos.mpr neg) (fun j => by rw [map_neg,eig]; simp)
  · exact maxBound x pos eig

/-- Every positive generalized eigenvalue on an actual regular fan equals one.
This conclusion alone places no bound on the multiplicity of one. -/
theorem fan_modes {d : ℕ} (u : Fin d → Dir 4) (k : Fin d → ℝ) (V : HalfspaceVertexData u k)
    (R : Body 4) (H : Fin 1 → Body 4)
    (gR : bodyOnFan u V.vertex k R) (gH : ∀ j, bodyOnFan u V.vertex k (H j))
    (hr : ∀ i, 0 < supportFn R (u i)) (ha : ∀ i, 0 < axisMass (u i) R H) :
    let r := fun i => supportFn R (u i)
    let w := fun i => axisMass (u i) R H / (4*r i)
    ∃ (E : (Fin d → ℝ) →ₗ[ℝ] supportDifferences 4)
      (L : Fin d → (Fin d → ℝ) →ₗ[ℝ] ℝ),
      (∀ X, bodyOnFan u V.vertex k X → E (fun i => supportFn X (u i))=supportDifferences.ofBody X) ∧
      (∀ X, bodyOnFan u V.vertex k X → ∀ i, L i (fun j => supportFn X (u j)) =
        mixedQ (fun j => face (u i) (H j)) (face (u i) R) (face (u i) X) / 4) ∧
      (∀ i, L i r=w i*r i) ∧
      (∀ i x, (∀ j, 0 ≤ x j) → x i=0 → 0 ≤ L i x) ∧
      (∀ x y, areaFamily.form _ (ambientArea R H) (E x) (E y)=∑ i, x i*L i y) ∧
      (∀ t (x : Fin d → ℝ), x≠0 → (∀ i, L i x=t*w i*x i) → t≤0 ∨ t=1) := by
  intro r w
  obtain ⟨E,L,realize,bodyrow,fix,positive,row,square⟩ := fan_square u k V R H gR gH hr ha
  refine ⟨E,L,realize,bodyrow,fix,positive,row,?_⟩
  intro t x nz eig
  have hw (i) : 0 < w i := div_pos (ha i) (mul_pos (by norm_num) (hr i))
  have upper := eigen_upper r w L hr hw fix positive t x nz eig
  by_cases pt : 0 < t
  · right
    apply upper.antisymm
    let m := ∑ i, w i*(x i)^2
    have mass : 0 < m := by
      obtain ⟨j,hj⟩ : ∃ j, x j≠0 := by
        by_contra! none; exact nz (funext none)
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
        ⟨j,Finset.mem_univ _,mul_pos (hw j) (sq_pos_of_ne_zero hj)⟩
    have eq₁ : (∑ i, x i*L i x)=t*m := by
      dsimp [m]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [eig]; ring)
    have eq₂ : (∑ i, (L i x)^2/w i)=t^2*m := by
      dsimp [m]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [eig]; field_simp [(hw i).ne']; ring)
    have bound := square x
    rw [row,eq₁,eq₂] at bound
    have step : t ≤ t^2 := le_of_mul_le_mul_right bound mass
    by_contra! h
    nlinarith only [step,mul_pos pt (sub_pos.mpr h)]
  · left; exact le_of_not_gt pt

end AFEquality.FanBochnerFour
