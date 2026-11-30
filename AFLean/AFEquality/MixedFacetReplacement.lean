import AFEquality.FacetCorrection
import AFEquality.FanRealization

open AFEquality.supportDifferences
open scoped BigOperators
noncomputable section
namespace AFEquality

private theorem virtual_axis_inequality {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : Form V) (sym : ∀ x y, q x y = q y x) (R : V) (pos : 0 < q R R)
    (primitive : ∀ x, q x R = 0 → q x x ≤ 0) (x : V) :
    q x x * q R R ≤ (q R x)^2 := by
  let t := q x R / q R R
  have tm : t * q R R = q x R := div_mul_cancel₀ _ pos.ne'
  have hz : q (x - t • R) R = 0 := by simp [smul_eq_mul,tm]
  have h := primitive _ hz
  simp [smul_eq_mul,sym R x,tm] at h
  rw [←tm] at h
  rw [sym R x,←tm]
  nlinarith only [mul_le_mul_of_nonneg_right h pos.le]

/-- Pullback of the mixed-volume form to finite facet arrays. -/
def facetPullback {n : ℕ} {ι : Type*} (C : Fin n → Body (n+2))
    (rep : areaFamily C) (E : (ι → ℝ) →ₗ[ℝ] supportDifferences (n+2)) : Form (ι → ℝ) :=
  (areaFamily.form C rep).compl₁₂ E E

/-- One replacement for actual global and facet mixed-volume forms.
Inputs include chart maps, their two geometric face formulas, the standard
area integral representations and ordinary AF on bodies. Null local forms,
signs on virtual tests, the finite operator and a common witness are derived. -/
theorem mixed_facet_replacement {m : ℕ} {ι : Type*} [Fintype ι]
    (C C' : Fin (m+1) → Body (m+3)) (rep : areaFamily C) (rep' : areaFamily C')
    (H : ι → Fin m → Body (m+2)) (hrep : ∀ i, areaFamily (H i))
    (E : (ι → ℝ) →ₗ[ℝ] supportDifferences (m+3))
    (F : ι → (ι → ℝ) →ₗ[ℝ] supportDifferences (m+2))
    (R : Body (m+3)) (faces : ι → Body (m+2)) (r t f : ι → ℝ)
    (rGlobal : E r = ofBody R) (rLocal : ∀ i, F i r = ofBody (faces i))
    (full : ∀ i, (interior (faces i : Set (Point (m+2)))).Nonempty)
    (hr : ∀ i, 0 < r i) (ht : ∀ i, 0 ≤ t i) (nest : ∀ i, t i ≤ r i)
    (axisPos : 0 < mixedQ C R R)
    (globalAF : ∀ K L, mixedQ C K K * mixedQ C L L ≤ (mixedQ C K L)^2)
    (localAF : ∀ i K L, mixedQ (H i) K K * mixedQ (H i) L L ≤ (mixedQ (H i) K L)^2)
    (rows : ∀ x y, facetPullback C rep E x y = ∑ i, x i *
      (areaFamily.form (H i) (hrep i) (ofBody (faces i)) (F i y) / (m+3:ℝ)))
    (difference : ∀ x, facetPullback C rep E x x - facetPullback C' rep' E x x =
      ∑ i, (r i-t i) * (areaFamily.form (H i) (hrep i) (F i x) (F i x) / (m+3:ℝ))) :
    let q := facetPullback C rep E
    let p := facetPullback C' rep' E
    let α := fun i => mixedQ (H i) (faces i) (faces i)
    ∃ g : ι → ℝ, q g r = 0 ∧ (∀ i, α i = 0 → g i = f i) ∧
      -p g g ≤ energySq q r f ∧
      (∑ i, α i / ((m+3:ℝ)*r i) * (f i-g i)^2) ≤ energySq q r f ∧
      |q (f-g) (f-g)| ≤ energySq q r f ∧ -q g g ≤ energySq q r f := by
  classical
  let q := facetPullback C rep E
  let p := facetPullback C' rep' E
  let N : ℝ := m+3
  let Q (i) := areaFamily.form (H i) (hrep i)
  let T (i) := ofBody (faces i)
  let α (i) := mixedQ (H i) (faces i) (faces i)
  let w (i) := α i / (N*r i)
  let L (i) : (ι → ℝ) →ₗ[ℝ] ℝ := (N⁻¹ : ℝ) • ((Q i (T i)).comp (F i))
  let S (i) (x : ι → ℝ) := Q i (F i x) (F i x) / N
  have hN : 0 < N := by dsimp [N]; positivity
  have αpos (i) : 0 ≤ α i := areaFamily.nonneg_body (H i) (hrep i) ..
  have wpos (i) : 0 ≤ w i := div_nonneg (αpos i) (mul_pos hN (hr i)).le
  have wzero (i) : w i=0 ↔ α i=0 := div_eq_zero_iff.trans (or_iff_left (mul_pos hN (hr i)).ne')
  have Lval (i x) : L i x = Q i (T i) (F i x) / N := by simp [L,div_eq_inv_mul]
  have ax (i) : Q i (T i) (T i) = α i := areaFamily.form_body_body ..
  have nullQ (i) (hi : w i=0) := areaFamily.zero_of_full_axis (H i) (hrep i) (faces i)
    (full i) ((wzero i).mp hi)
  have eqaxis (i) : L i r = w i*r i := by
    rw [Lval,rLocal]; change Q i (T i) (T i)/N = _
    rw [ax]; dsimp [w]; field_simp [hN.ne',(hr i).ne']; ring
  have localSign (i) (hi : 0 < w i) (x) : S i x * (w i*r i) ≤ (L i x)^2 := by
    have ha : 0 < α i := lt_of_le_of_ne (αpos i) (Ne.symm (fun e => hi.ne' ((wzero i).mpr e)))
    have hp := virtual_axis_inequality (Q i) (areaFamily.form_sym (H i) (hrep i)) (T i)
      ((ax i).symm ▸ ha) (areaFamily.primitive_of_AF (H i) (hrep i) (localAF i) (faces i) ha) (F i x)
    rw [ax] at hp
    rw [←eqaxis,Lval,Lval,rLocal]; change (Q i (F i x) (F i x)/N) * (Q i (T i) (T i)/N) ≤ _
    rw [ax,div_mul_div_comm,div_pow,pow_two N]
    exact div_le_div_of_nonneg_right hp (mul_self_nonneg N)
  have globalAxis : q r r = mixedQ C R R := by
    change areaFamily.form C rep (E r) (E r) = _; rw [rGlobal,areaFamily.form_body_body]
  have primitive (x) (hx : q x r = 0) : q x x ≤ 0 := by
    apply areaFamily.primitive_of_AF C rep globalAF R axisPos
    rw [←rGlobal]; exact hx
  obtain ⟨g,orth,copyNull,joint,bound,err,signedErr⟩ := facet_correction_with_null_rows
    q L r t w f (fun x => p x x) S (fun x y => areaFamily.form_sym C rep (E x) (E y))
    (fun x y => by simpa only [Lval] using rows x y) eqaxis wpos hr ht nest
    (fun i hi x => by rw [Lval]; change areaFamily.form (H i) (hrep i) _ _ / N=0
                      rw [nullQ i hi,zero_div]) (globalAxis.symm ▸ axisPos) primitive difference
    (fun i hi x => by dsimp [S,Q]; rw [nullQ i hi,zero_div]) localSign
  have nonneg : 0 ≤ ∑ i, (L i g)^2 / w i := Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (wpos i))
  exact ⟨g,orth,fun i hi => copyNull i ((wzero i).mpr hi),bound,err,signedErr,by linarith only [joint,nonneg]⟩

end AFEquality
