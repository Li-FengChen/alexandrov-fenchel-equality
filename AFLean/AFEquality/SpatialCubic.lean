import AFEquality.SpatialSlices

open Set MeasureTheory
open scoped Pointwise BigOperators
noncomputable section
namespace AFEquality.SpatialCubic
open supportDifferences

private abbrev V := supportDifferences 3
private abbrev rows (R : Body 3) : Fin 1 → Body 3 := fun _ => R
private abbrev q (R : Body 3) : Form V := areaFamily.form (rows R) (spatial_area_unconditional _)

private theorem swap_body (X Y Z : Body 3) : mixedQ (rows X) Y Z=mixedQ (rows Y) X Z := by
  let H : Fin 0 → Body 3 := Fin.elim0
  have e (P : Body 3) : Fin.cons (α := fun _ : Fin 1 => Body 3) P H=rows P :=
    funext (Fin.cases rfl (fun i => Fin.elim0 i))
  simpa only [e] using mixedQ_swap_first_reference H Y Z X

private def posBody (x : V) := (write_diff x).choose
private def negBody (x : V) := (write_diff x).choose_spec.choose
private theorem repr_body (x : V) : x=ofBody (posBody x)-ofBody (negBody x) :=
  (write_diff x).choose_spec.choose_spec
private def coeff (x : V) : Form V := q (posBody x)-q (negBody x)

private theorem coeff_eval (x : V) (Y Z : Body 3) : coeff x (ofBody Y) (ofBody Z)=q Y x (ofBody Z) := by
  change q (posBody x) _ _-q (negBody x) _ _ = _
  conv_rhs => rw [repr_body x]
  simp only [q,map_sub,LinearMap.sub_apply,areaFamily.form_body_body]
  rw [swap_body (posBody x) Y,swap_body (negBody x) Y]

private theorem ext_form {p q' : Form V} (h : ∀ A B, p (ofBody A) (ofBody B)=q' (ofBody A) (ofBody B)) : p=q' := by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
  obtain ⟨A,B,rfl⟩ := write_diff x
  obtain ⟨C,D,rfl⟩ := write_diff y
  simp only [map_sub,LinearMap.sub_apply,h]

/-- Trilinear extension of spatial mixed volume to all virtual support functions. -/
def trilinear : V →ₗ[ℝ] Form V where
  toFun := coeff
  map_add' x y := ext_form (fun A B => by
    simp only [LinearMap.add_apply,coeff_eval,map_add])
  map_smul' a x := ext_form (fun A B => by
    simp only [RingHom.id_apply,LinearMap.smul_apply,coeff_eval,map_smul,smul_eq_mul])

theorem trilinear_body (A B C : Body 3) :
    trilinear (ofBody A) (ofBody B) (ofBody C)=mixedQ (rows A) B C := by
  change coeff _ _ _ = _
  rw [coeff_eval,areaFamily.form_body_body,swap_body]

theorem swap_left (x y z : V) : trilinear x y z=trilinear y x z := by
  obtain ⟨A,B,rfl⟩ := write_diff x
  obtain ⟨C,D,rfl⟩ := write_diff y
  obtain ⟨E,F,rfl⟩ := write_diff z
  simp only [map_sub,LinearMap.sub_apply,trilinear_body]
  rw [swap_body A C E,swap_body A C F,swap_body A D E,swap_body A D F,
    swap_body B C E,swap_body B C F,swap_body B D E,swap_body B D F]
  ring

theorem swap_right (x y z : V) : trilinear x y z=trilinear x z y := by
  change q (posBody x) y z-q (negBody x) y z=q (posBody x) z y-q (negBody x) z y
  rw [areaFamily.form_sym _ _ y z,areaFamily.form_sym (rows (negBody x)) _ y z]

private theorem scale_volume (K : Body 3) {t : ℝ} (pos : 0 ≤ t) :
    realVolume (t • K)=t^3*realVolume K := by
  unfold realVolume
  rw [ConvexBody.coe_smul,Measure.addHaar_smul_of_nonneg _ pos,Module.finrank_fin_fun,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg pos _)]

private theorem doubles (K : Body 3) : K+K=(2:ℝ) • K := by
  apply SetLike.coe_injective
  simpa only [one_add_one_eq_two,one_smul,ConvexBody.coe_smul] using
    (K.convex.add_smul (zero_le_one : (0:ℝ) ≤ 1) zero_le_one).symm

private theorem triples (K : Body 3) : K+(K+K)=(3:ℝ) • K := by
  rw [doubles]
  apply SetLike.coe_injective
  change (K : Set (Point 3)) + ((2:ℝ) • (K : Set (Point 3))) = (3:ℝ) • (K : Set (Point 3))
  simpa only [one_smul,show (1:ℝ)+2=3 by norm_num] using
    (K.convex.add_smul (p := (1:ℝ)) (q := (2:ℝ)) zero_le_one (by norm_num)).symm

theorem diagonal (K : Body 3) : trilinear (ofBody K) (ofBody K) (ofBody K)=realVolume K := by
  rw [trilinear_body]
  have origin : realVolume (0 : Body 3)=0 := by change (volume ({0}:Set (Point 3))).toReal=0; simp
  have vol2 : realVolume (K+K)=8*realVolume K := by rw [doubles,scale_volume _ (by norm_num)]; norm_num
  have vol3 : realVolume (K+(K+K))=27*realVolume K := by rw [triples,scale_volume _ (by norm_num)]; norm_num
  unfold mixedQ
  rw [show (Finset.univ : Finset (Fin 1)).powerset={∅,{0}} by decide,
    Finset.sum_insert (by decide : (∅ : Finset (Fin 1)) ∉ ({ {0} } : Finset (Finset (Fin 1)))),Finset.sum_singleton]
  simp only [Finset.sum_empty,Finset.sum_singleton,Finset.card_empty,Finset.card_singleton,zero_add,rows,vol2,vol3,origin]
  norm_num [Nat.factorial]; ring

/-- The cubic polynomial on any line in virtual support-function space. -/
theorem diagonal_line (b f : V) (t : ℝ) : trilinear (b+t • f) (b+t • f) (b+t • f)=
    trilinear b b b+3*t*trilinear b b f+3*t^2*trilinear b f f+t^3*trilinear f f f := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [swap_left f b b,swap_right b f b,swap_left f b f,swap_right f f b,swap_left f b f]
  ring

end AFEquality.SpatialCubic
