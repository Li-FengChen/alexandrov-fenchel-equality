import AFEquality.AbsoluteMoment4

open Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AFEquality.SmoothPair4

/-- Replace the first reference body by the actual Euclidean unit ball. -/
def replaceFirst (P : SmoothPair4) : SmoothPair4 where
  ball := P.ball
  first := P.ball
  second := P.second
  unit := P.unit
  containsBall := Set.Subset.rfl
  firstC2 := ballSupport_C2 P.unit
  secondC2 := P.secondC2
  firstCurvature u := by rw [tangentHessian_unitBall P.unit]; exact Matrix.PosDef.one
  secondCurvature := P.secondCurvature

private def tri (P : SmoothPair4) (X Y Z : Point 4 → ℝ) : ℝ :=
  ∫ u : Dir 4, X u.val * P.density Y Z u ∂sphereArea 4

private theorem integ (P : SmoothPair4) {X Y Z : Point 4 → ℝ}
    (x : SphereC2 X) (y : SphereC2 Y) (z : SphereC2 Z) :
    Integrable (fun u : Dir 4 => X u.val * P.density Y Z u) (sphereArea 4) := by
  have cont : Continuous (fun u : Dir 4 => X u.val) := continuous_iff_continuousAt.mpr
    (fun u => (x u).continuousAt.comp continuous_subtype_val.continuousAt)
  exact sphere_integrable _ (cont.mul (P.density_continuous y z))

private theorem sub₁ (P : SmoothPair4) {X Y A B : Point 4 → ℝ}
    (x : SphereC2 X) (y : SphereC2 Y) (a : SphereC2 A) (b : SphereC2 B) :
    P.tri (X-Y) A B = P.tri X A B-P.tri Y A B := by
  simp only [tri,Pi.sub_apply,sub_mul]
  exact integral_sub (P.integ x a b) (P.integ y a b)

private theorem sub₂ (P : SmoothPair4) {X Y A B : Point 4 → ℝ}
    (x : SphereC2 X) (y : SphereC2 Y) (a : SphereC2 A) (b : SphereC2 B) :
    P.tri A (X-Y) B = P.tri A X B-P.tri A Y B := by
  have m (u : Dir 4) : P.density (X-Y) B u = P.density X B u - P.density Y B u := by
    have e := tangentHessian_linear_combination (x u) (y u) 1 (-1)
    simp only [one_smul,neg_one_smul,←sub_eq_add_neg] at e
    unfold density
    rw [show tangentHessian (X-Y) u = _ from e]
    simpa only [one_smul,neg_one_smul,←sub_eq_add_neg,one_mul,neg_one_mul] using
      disc3_linear_first 1 (-1) (tangentHessian X u) (tangentHessian Y u)
        (tangentHessian B u) (tangentHessian (ambientSupport P.second) u)
  unfold tri
  simp_rw [m,mul_sub]
  exact integral_sub (P.integ a x b) (P.integ a y b)

private theorem swapLast (P : SmoothPair4) (X Y Z : Point 4 → ℝ) :
    P.tri X Y Z = P.tri X Z Y := by
  apply integral_congr_ae (Eventually.of_forall fun u => ?_)
  unfold density
  apply congrArg (_ * ·)
  unfold disc3
  rw [add_comm (tangentHessian Y u) (tangentHessian Z u)]
  ring

private theorem sub₃ (P : SmoothPair4) {X Y A B : Point 4 → ℝ}
    (x : SphereC2 X) (y : SphereC2 Y) (a : SphereC2 A) (b : SphereC2 B) :
    P.tri A B (X-Y) = P.tri A B X-P.tri A B Y := by
  rw [swapLast,sub₂ P x y a b,swapLast P A X B,swapLast P A Y B]

private theorem cycle (P : SmoothPair4) (X Y Z : C2Body4) : P.tri X.h Y.h Z.h = P.tri Z.h X.h Y.h := by
  let D : C2Body4 := ⟨P.second,P.secondC2⟩
  change C2Body4.form X Y Z D = C2Body4.form Z X Y D
  rw [C2Body4.form_swap₂₃ X Y Z D,← C2Body4.actual_mixedQ_curvature,
    mixedQ_comm _ X.val Z.val,C2Body4.actual_mixedQ_curvature]

private theorem virtual_cycle (P : SmoothPair4) (X Y Z : C2Body4) :
    let F := X.h-Y.h
    P.tri F F Z.h = P.tri Z.h F F := by
  let F := X.h-Y.h
  have f : SphereC2 F := fun u => (X.smooth u).sub (Y.smooth u)
  change P.tri F F Z.h = P.tri Z.h F F
  rw [sub₁ P X.smooth Y.smooth f Z.smooth,sub₂ P X.smooth Y.smooth X.smooth Z.smooth,
    sub₂ P X.smooth Y.smooth Y.smooth Z.smooth,sub₂ P X.smooth Y.smooth Z.smooth f,
    sub₃ P X.smooth Y.smooth Z.smooth X.smooth,sub₃ P X.smooth Y.smooth Z.smooth Y.smooth]
  rw [cycle P X X Z,cycle P X Y Z,cycle P Y X Z,cycle P Y Y Z]

/-- Change the first reference to a smooth body containing the same unit ball. -/
def withFirst (P : SmoothPair4) (T : C2Body4) (inside : (P.ball : Set (Point 4)) ⊆ T.val)
    (curv : ∀ u, (tangentHessian T.h u).PosDef) : SmoothPair4 where
  ball := P.ball
  first := T.val
  second := P.second
  unit := P.unit
  containsBall := inside
  firstC2 := T.smooth
  secondC2 := P.secondC2
  firstCurvature := curv
  secondCurvature := P.secondCurvature

/-- Signed comparison with the relative loss in the support function as coefficient.
The curvature density of the virtual body can have either sign. -/
theorem nested_signed_bochner (P : SmoothPair4) (X Y T : C2Body4)
    (inside : (P.ball : Set (Point 4)) ⊆ T.val) (curv : ∀ u, (tangentHessian T.h u).PosDef)
    (k : ℝ) (bounds : ∀ u : Dir 4,
      0 ≤ P.ref u.val - T.h u.val ∧ P.ref u.val - T.h u.val ≤ k * P.ref u.val) :
    let F := X.h-Y.h
    P.smoothQ F F - (P.withFirst T inside curv).smoothQ F F ≤
      k * ∫ u, (P.operator F u)^2 ∂P.weightedMeasure (sphereArea 4) := by
  let F := X.h-Y.h
  let R : C2Body4 := ⟨P.first,P.firstC2⟩
  let Q := P.withFirst T inside curv
  have f : SphereC2 F := fun u => (X.smooth u).sub (Y.smooth u)
  have a : P.smoothQ F F = P.tri F F R.h/4 := by rw [smoothQ,P.weighted_pairing,tri,integral_div]
  have b : Q.smoothQ F F = P.tri F F T.h/4 := by
    rw [smoothQ,Q.weighted_pairing,tri,integral_div]; rfl
  change P.smoothQ F F - Q.smoothQ F F ≤ _
  rw [a,b,P.virtual_cycle X Y R,P.virtual_cycle X Y T,←sub_div]
  unfold tri
  rw [← integral_sub (P.integ R.smooth f f) (P.integ T.smooth f f),← integral_div,
    P.integrate_weighted,← integral_const_mul]
  apply integral_mono
  · exact ((P.integ R.smooth f f).sub (P.integ T.smooth f f)).div_const 4
  · exact sphere_integrable _ (continuous_const.mul
      (P.weight_continuous.mul ((P.operator_continuous f).pow 2)))
  intro u
  have hr := zero_lt_one.trans_le (P.ref_ge_one u)
  have hd : 0 < P.density P.ref P.ref u :=
    disc3_reference_pos _ _ (P.firstCurvature u) (P.secondCurvature u)
  let U := (P.operator F u / P.ref u.val)^2 * P.density P.ref P.ref u
  have pos : 0 ≤ U := mul_nonneg (sq_nonneg _) hd.le
  have upper : P.density F F u ≤ U :=
    sphereOperator_bochner (f u) (P.firstCurvature u) (P.secondCurvature u) hr.ne'
  obtain ⟨lower,loss⟩ := bounds u
  change (P.ref u.val * P.density F F u - T.h u.val * P.density F F u)/4 ≤ _
  calc
    _ = (P.ref u.val-T.h u.val)/4 * P.density F F u := by ring
    _ ≤ (P.ref u.val-T.h u.val)/4 * U :=
      mul_le_mul_of_nonneg_left upper (div_nonneg lower (by norm_num))
    _ ≤ (k*P.ref u.val)/4 * U :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right loss (by norm_num)) pos
    _ = _ := by unfold U weight; field_simp [hr.ne']; ring

/-- Specialization to the repeated pair (D,D), uniform over C within the outer radius M.
Only support inclusion and radius estimates are used in the loss coefficient. -/
theorem repeated_signed_bochner (P : SmoothPair4) (X Y : C2Body4)
    (inside : (P.ball : Set (Point 4)) ⊆ P.second)
    (nested : (P.second : Set (Point 4)) ⊆ P.first)
    (M : ℝ) (hM : 0 < M) (outer : ∀ u : Dir 4, P.ref u.val ≤ M) :
    let D : C2Body4 := ⟨P.second,P.secondC2⟩
    let F := X.h-Y.h
    P.smoothQ F F - (P.withFirst D inside P.secondCurvature).smoothQ F F ≤
      (1-1/M) * ∫ u, (P.operator F u)^2 ∂P.weightedMeasure (sphereArea 4) := by
  let D : C2Body4 := ⟨P.second,P.secondC2⟩
  apply P.nested_signed_bochner X Y D inside P.secondCurvature (1-1/M)
  intro u
  have inn := (P.withFirst D inside P.secondCurvature).ref_ge_one u
  change 1 ≤ D.h u.val at inn
  have mon : D.h u.val ≤ P.ref u.val := by
    change supportFn P.second u ≤ supportFn P.first u
    apply csSup_le (P.second.nonempty.image _)
    rintro _ ⟨x,hx,rfl⟩
    exact le_csSup (P.first.isCompact.bddAbove_image (dot_continuous u.val).continuousOn)
      ⟨x,nested hx,rfl⟩
  refine ⟨sub_nonneg.mpr mon, ?_⟩
  have ratio : P.ref u.val/M ≤ 1 := (div_le_one hM).mpr (outer u)
  rw [sub_mul,one_mul,one_div,← div_eq_inv_mul]
  linarith

/-- The signed Bochner inequality compares the two actual operator pairings
on any difference of smooth support functions. -/
theorem virtual_signed_bochner (P : SmoothPair4) (X Y : C2Body4) :
    let F := X.h-Y.h
    P.smoothQ F F-P.replaceFirst.smoothQ F F ≤
      ∫ u, (P.operator F u)^2 ∂P.weightedMeasure (sphereArea 4) := by
  let F := X.h-Y.h
  let R : C2Body4 := ⟨P.first,P.firstC2⟩
  let B : C2Body4 := ⟨P.ball,ballSupport_C2 P.unit⟩
  have f : SphereC2 F := fun u => (X.smooth u).sub (Y.smooth u)
  have a : P.smoothQ F F = P.tri F F R.h/4 := by rw [smoothQ,P.weighted_pairing,tri,integral_div]
  have b : P.replaceFirst.smoothQ F F = P.tri F F B.h/4 := by
    rw [smoothQ,P.replaceFirst.weighted_pairing,tri,integral_div]; rfl
  change P.smoothQ F F-P.replaceFirst.smoothQ F F ≤ _
  rw [a,b,P.virtual_cycle X Y R,P.virtual_cycle X Y B,←sub_div]
  unfold tri
  rw [←integral_sub (P.integ R.smooth f f) (P.integ B.smooth f f),←integral_div]
  apply le_trans (le_of_eq ?_) (P.canonical_energy f)
  apply integral_congr_ae (Eventually.of_forall fun u => ?_)
  change (P.ref u.val*P.density F F u - supportFn P.ball u*P.density F F u)/4 =
    (P.ref u.val-1)/4*P.density F F u
  rw [unitBall_support P.unit]; ring

end AFEquality.SmoothPair4
