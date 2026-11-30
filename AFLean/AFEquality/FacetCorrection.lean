import AFEquality.SimplexReplacement

open scoped BigOperators

noncomputable section
namespace AFEquality

variable {ι : Type*} [Fintype ι]
private abbrev Coords (ι : Type*) := ι → ℝ

private def facetMass (w : ι → ℝ) : Form (Coords ι) :=
  LinearMap.mk₂ ℝ (fun x y : Coords ι => ∑ i, w i * x i * y i)
    (by intro x y z; simp [Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib])
    (by intro c x y; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring)
    (by intro x y z; simp [Pi.add_apply,mul_add,Finset.sum_add_distrib])
    (by intro c x y; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring)

private theorem facetMass_pos (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (x : Coords ι) (hx : x ≠ 0) : 0 < facetMass w x x := by
  classical
  have hi : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i,hi⟩ := hi
  change 0 < ∑ j, w j * x j * x j
  apply Finset.sum_pos'
  · intro j _; rw [mul_assoc]; exact mul_nonneg (hw j).le (mul_self_nonneg _)
  · exact ⟨i,Finset.mem_univ _,by rw [mul_assoc]; exact mul_pos (hw i) (mul_self_pos.mpr hi)⟩

private def rowOperator (L : ι → Coords ι →ₗ[ℝ] ℝ) (w : ι → ℝ) :
    Coords ι →ₗ[ℝ] Coords ι where
  toFun x i := L i x / w i
  map_add' x y := by ext i; simp [add_div]
  map_smul' c x := by ext i; simp [smul_eq_mul,mul_div_assoc]

/-- A single full-array witness for the facet replacement. Null rows can be
present and have zero approximation error. The inputs are scalar facet data:
the two face identities, the global primitive sign, and the local AF signs.
The conclusion contains no division by a smallest positive facet weight. -/
theorem facet_correction_with_null_rows
    (q : Form (ι → ℝ)) (L : ι → (ι → ℝ) →ₗ[ℝ] ℝ) (r t w f : ι → ℝ)
    (newDiag : (ι → ℝ) → ℝ) (faceDiag : ι → (ι → ℝ) → ℝ)
    (sym : ∀ x y, q x y = q y x)
    (rows : ∀ x y, q x y = ∑ i, x i * L i y)
    (axisRow : ∀ i, L i r = w i * r i)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 < r i)
    (ht : ∀ i, 0 ≤ t i) (nest : ∀ i, t i ≤ r i)
    (nullRow : ∀ i, w i = 0 → ∀ x, L i x = 0)
    (axisPos : 0 < q r r) (primitive : ∀ x, q x r = 0 → q x x ≤ 0)
    (diff : ∀ x, q x x - newDiag x = ∑ i, (r i-t i) * faceDiag i x)
    (nullFace : ∀ i, w i = 0 → ∀ x, faceDiag i x = 0)
    (faceAF : ∀ i, 0 < w i → ∀ x, faceDiag i x * (w i*r i) ≤ (L i x)^2) :
    ∃ g : ι → ℝ, q g r = 0 ∧ (∀ i, w i = 0 → g i = f i) ∧
      (∑ i, (L i g)^2 / w i) - q g g ≤ energySq q r f ∧
      -newDiag g ≤ energySq q r f ∧
      (∑ i, w i * (f i-g i)^2) ≤ energySq q r f ∧
      |q (f-g) (f-g)| ≤ energySq q r f := by
  classical
  let W (i : ι) : ℝ := if w i = 0 then 1 else w i
  let R (i : ι) : ℝ := if w i = 0 then 0 else r i
  have hW (i) : 0 < W i := by
    by_cases h : w i = 0
    · simp [W,h]
    · simpa [W,h] using lt_of_le_of_ne (hw i) (Ne.symm h)
  have rowSym (x y : ι → ℝ) : ∑ i, x i * L i y = ∑ i, y i * L i x :=
    (rows x y).symm.trans ((sym x y).trans (rows y x))
  have restrictRow (i : ι) : L i R = L i r := by
    apply facet_rows_descend {j | w j ≠ 0} (fun j x => L j x) rowSym
    · intro j hj; exact nullRow j (Classical.not_not.mp hj)
    · intro j hj; exact if_neg hj
  have axis (x : ι → ℝ) : q x R = q x r := by
    rw [rows x R, rows x r]; simp only [restrictRow]
  have rr : q R R = q r r := by rw [axis,sym R r,axis]
  let A := rowOperator L W
  have fixR : A R = R := by
    ext i; change L i R / W i = R i
    rw [restrictRow,axisRow]
    by_cases h : w i=0
    · simp [h,R,W]
    · simp [h,R,W,mul_div_cancel_left₀]
  have pair (x y : ι → ℝ) : q x y = facetMass W x (A y) := by
    rw [rows]; change _ = ∑ i, W i * x i * (L i y / W i)
    apply Finset.sum_congr rfl; intro i _; field_simp [(hW i).ne']; ring
  have msym (x y : ι → ℝ) : facetMass W x y = facetMass W y x := by
    change ∑ i, W i * x i * y i = ∑ i, W i * y i * x i
    apply Finset.sum_congr rfl; intro i _; ring
  obtain ⟨g,eqn,orth,joint,err,formErr⟩ := finite_resolvent_equation q (facetMass W)
    A R f sym msym (facetMass_pos W hW) pair fixR (rr.symm ▸ axisPos)
    (fun x hx => primitive x ((axis x).symm.trans hx))
  have energy : energySq q R f = energySq q r f := by simp only [energySq,axis f,rr]
  rw [energy] at joint err formErr
  have copyNull (i) (h : w i=0) : g i = f i := by
    have hEq := congrFun eqn i
    change 2*g i - L i g / W i = 2*(f i - (q f R / q R R)*R i) at hEq
    simp [nullRow i h g,W,R,h] at hEq
    linarith
  have opMass : facetMass W (A g) (A g) = ∑ i, (L i g)^2 / w i := by
    change ∑ i, W i * (L i g / W i) * (L i g / W i) = _
    apply Finset.sum_congr rfl; intro i _
    by_cases h : w i=0
    · simp [W,h,nullRow i h g]
    · simp only [W,if_neg h]; field_simp; ring
  have errMass : facetMass W (f-g) (f-g) = ∑ i, w i*(f i-g i)^2 := by
    change ∑ i, W i*(f i-g i)*(f i-g i) = _
    apply Finset.sum_congr rfl; intro i _
    by_cases h : w i=0
    · simp [copyNull i h]
    · simp [W,h,pow_two,mul_assoc]
  rw [opMass] at joint
  rw [errMass] at err
  have compare := facet_signed_comparison r t (fun i => w i*r i)
    (fun i => L i g) (fun i => faceDiag i g) ht nest (fun i => mul_nonneg (hw i) (hr i).le)
    (fun i h => nullFace i ((mul_eq_zero.mp h).resolve_right (hr i).ne') g)
    (fun i h => faceAF i ((mul_pos_iff_of_pos_right (hr i)).mp h) g)
  have cancel : (∑ i, r i * ((L i g)^2 / (w i*r i))) = ∑ i, (L i g)^2 / w i := by
    apply Finset.sum_congr rfl; intro i _
    by_cases h : w i=0
    · simp [h]
    · field_simp [h,(hr i).ne']; ring
  rw [←diff,cancel] at compare
  exact ⟨g,(axis g).symm.trans orth,copyNull,joint,by linarith only [joint,compare],err,formErr⟩

end AFEquality
