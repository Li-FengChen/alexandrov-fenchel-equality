import AFEquality.LoritzCriterion4

open Matrix Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AFEquality

private abbrev beta := ambientSupport (euclideanBall 4)

/-- Homogeneous smooth regularization of the absolute value on the normal sphere. -/
def roundedAbs4 (F : Point 4 → ℝ) (ε : ℝ) (x : Point 4) : ℝ :=
  Real.sqrt (F x * F x + ε^2 * (beta x * beta x))

private theorem ball_value (u : Dir 4) : beta u.val = 1 :=
  unitBall_support (euclideanBall_isUnit 4) u

private theorem ball_tangent (u : Dir 4) (i : Fin 3) :
    fderiv ℝ beta u.val (sphereFrame u.val i) = 0 := by
  have mem := (euclideanBall_isUnit 4 u.val).mpr u.property.le
  have d := support_derivative_at_contact mem (u.property.trans (ball_value u).symm)
    ((ballSupport_C2 (euclideanBall_isUnit 4) u).differentiableAt (by norm_num))
  rw [d,pointFunctional_apply]
  simpa [dot,mul_comm] using frame_tangent u.val i

private theorem round_sq (F : Point 4 → ℝ) (ε : ℝ) :
    (fun x => roundedAbs4 F ε x * roundedAbs4 F ε x) =
    (fun x => (1:ℝ) • (F x*F x) + ε^2 • (beta x * beta x)) := by
  funext x
  simp only [roundedAbs4,smul_eq_mul,one_mul,←sq]
  apply Real.sq_sqrt
  positivity

theorem roundedAbs4_smooth {F : Point 4 → ℝ} (hf : SphereC2 F) {ε : ℝ} (he : 0 < ε) :
    SphereC2 (roundedAbs4 F ε) := by
  intro u
  have hb := ballSupport_C2 (euclideanBall_isUnit 4) u
  apply ((hf u |>.mul (hf u)).add (contDiffAt_const.mul (hb.mul hb))).sqrt
  change F u.val*F u.val + ε^2*(beta u.val*beta u.val) ≠ 0
  rw [ball_value u]
  nlinarith only [mul_self_nonneg (F u.val),sq_pos_of_pos he]

private theorem square_first {F : Point 4 → ℝ} {x : Point 4}
    (h : DifferentiableAt ℝ F x) (v : Point 4) :
    fderiv ℝ (fun z => F z*F z) x v = 2*F x*fderiv ℝ F x v := by
  rw [(h.hasFDerivAt.mul h.hasFDerivAt).fderiv]
  simp [smul_eq_mul]; ring

private theorem square_hessian {F : Point 4 → ℝ} {u : Dir 4}
    (h : ContDiffAt ℝ 2 F u.val) (i j : Fin 3) :
    tangentHessian (fun z => F z*F z) u i j =
      2*(F u.val*tangentHessian F u i j +
        fderiv ℝ F u.val (sphereFrame u.val i)*fderiv ℝ F u.val (sphereFrame u.val j)) := by
  let w := sphereFrame u.val j
  let v := sphereFrame u.val i
  let K := fun z => F z*F z
  have hf := (h.differentiableAt (by norm_num)).hasFDerivAt
  have hd := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have hk := (((h.mul h).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have near : (fun z => fderiv ℝ K z w) =ᶠ[𝓝 u.val] fun z => (2:ℝ) • (F z*fderiv ℝ F z w) := by
    filter_upwards [h.eventually (by norm_num)] with x hx
    simpa [smul_eq_mul,mul_assoc,K] using square_first (hx.differentiableAt (by norm_num)) w
  have hden := (hf.mul (hd.clm_apply (hasFDerivAt_const w u.val))).const_smul (2:ℝ)
  have ha := (hk.clm_apply (hasFDerivAt_const w u.val)).congr_of_eventuallyEq near.symm
  have e := congrArg (fun L : Point 4 →L[ℝ] ℝ => L v) (ha.unique hden)
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply,map_zero,zero_add,smul_eq_mul] at e
  change fderiv ℝ (fderiv ℝ K) u.val v w = _
  change fderiv ℝ (fderiv ℝ K) u.val v w =
    2*(F u.val * fderiv ℝ (fderiv ℝ F) u.val v w +
      fderiv ℝ F u.val w * fderiv ℝ F u.val v) at e
  simpa [K,w,v,tangentHessian,mul_comm] using e


private theorem round_gradient {F : Point 4 → ℝ} (hf : SphereC2 F) {ε : ℝ} (he : 0 < ε)
    (u : Dir 4) (i : Fin 3) :
    roundedAbs4 F ε u.val * fderiv ℝ (roundedAbs4 F ε) u.val (sphereFrame u.val i) =
    F u.val * fderiv ℝ F u.val (sphereFrame u.val i) := by
  let v := sphereFrame u.val i
  let G := roundedAbs4 F ε
  have f := ((hf u).differentiableAt (by norm_num)).hasFDerivAt
  have b := ((ballSupport_C2 (euclideanBall_isUnit 4) u).differentiableAt (by norm_num)).hasFDerivAt
  have g := ((roundedAbs4_smooth hf he u).differentiableAt (by norm_num)).hasFDerivAt
  have rhs := ((f.mul f).const_smul (1:ℝ)).add ((b.mul b).const_smul (ε^2))
  have e := congrArg (fun z : Point 4 → ℝ => fderiv ℝ z u.val v) (round_sq F ε)
  dsimp only at e
  rw [(g.mul g).fderiv,rhs.fderiv] at e
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    one_mul] at e
  change _ = _ + ε^2*(beta u.val*fderiv ℝ beta u.val v+beta u.val*fderiv ℝ beta u.val v) at e
  rw [show fderiv ℝ beta u.val v = 0 from ball_tangent u i] at e
  linarith only [e]

theorem roundedAbs4_bounds (F : Point 4 → ℝ) {ε : ℝ} (he : 0 < ε) (u : Dir 4) :
    |F u.val| ≤ roundedAbs4 F ε u.val ∧ roundedAbs4 F ε u.val ≤ |F u.val|+ε := by
  have h := congrFun (round_sq F ε) u.val
  simp only [ball_value u,smul_eq_mul,one_mul,mul_one] at h
  have pos := Real.sqrt_nonneg (F u.val*F u.val + ε^2*(beta u.val*beta u.val))
  change 0 ≤ roundedAbs4 F ε u.val at pos
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) pos).mp
    rw [sq_abs]; nlinarith only [h,sq_nonneg ε]
  · apply (sq_le_sq₀ pos (add_nonneg (abs_nonneg _) he.le)).mp
    nlinarith only [h,sq_abs (F u.val),mul_nonneg (abs_nonneg (F u.val)) he.le]

/-- Matrix identity for the rounded absolute value on actual unit directions.
The excess consists of a nonnegative identity term and a rank-one square. -/
theorem roundedAbs4_hessian {F : Point 4 → ℝ} (hf : SphereC2 F) {ε : ℝ} (he : 0 < ε) (u : Dir 4) :
    let G := roundedAbs4 F ε
    let ξ := fun i => fderiv ℝ F u.val (sphereFrame u.val i)
    G u.val • tangentHessian G u - F u.val • tangentHessian F u =
      ε^2 • (1:Mat3) + (ε^2/(G u.val)^2) • vecMulVec ξ ξ := by
  let G := roundedAbs4 F ε
  have f := hf u
  have g := roundedAbs4_smooth hf he u
  have b := ballSupport_C2 (euclideanBall_isUnit 4) u
  have s := congrFun (round_sq F ε) u.val
  change G u.val*G u.val = (1:ℝ) • (F u.val*F u.val) + ε^2 • (beta u.val*beta u.val) at s
  simp only [ball_value u,smul_eq_mul,one_mul,mul_one] at s
  have nz : G u.val ≠ 0 := by
    intro hz; rw [hz,zero_mul] at s; nlinarith only [s,sq_pos_of_pos he,mul_self_nonneg (F u.val)]
  have m := congrArg (fun z : Point 4 → ℝ => tangentHessian z u) (round_sq F ε)
  dsimp only at m
  rw [tangentHessian_linear_combination (f.mul f) (b.mul b)] at m
  ext i j
  let ξ := fun i => fderiv ℝ F u.val (sphereFrame u.val i)
  let η := fun i => fderiv ℝ G u.val (sphereFrame u.val i)
  have mat := congrArg (fun A : Mat3 => A i j) m
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_mul] at mat
  rw [square_hessian g,square_hessian f,square_hessian b] at mat
  change 2*(G u.val*tangentHessian G u i j + η i*η j) =
    2*(F u.val*tangentHessian F u i j + ξ i*ξ j) +
    ε^2*(2*(beta u.val*tangentHessian beta u i j +
    fderiv ℝ beta u.val (sphereFrame u.val i)*fderiv ℝ beta u.val (sphereFrame u.val j))) at mat
  rw [ball_value,ball_tangent,zero_mul,add_zero,one_mul,tangentHessian_unitBall (euclideanBall_isUnit 4)] at mat
  change G u.val*tangentHessian G u i j-F u.val*tangentHessian F u i j =
    ε^2*(1:Mat3) i j + (ε^2/(G u.val)^2)*(ξ i*ξ j)
  have ei : η i = F u.val*ξ i/G u.val :=
    (eq_div_iff nz).mpr (by simpa [η,ξ,G,mul_comm] using round_gradient hf he u i)
  have ej : η j = F u.val*ξ j/G u.val :=
    (eq_div_iff nz).mpr (by simpa [η,ξ,G,mul_comm] using round_gradient hf he u j)
  have excess : ξ i*ξ j-η i*η j = ε^2/(G u.val)^2*(ξ i*ξ j) := by
    rw [ei,ej]; field_simp
    linear_combination ((G u.val)^2*ξ i*ξ j)*s
  linarith only [mat,excess]


private theorem rank_one_psd (ξ : Fin 3 → ℝ) : (vecMulVec ξ ξ).PosSemidef := by
  constructor
  · ext i j; simp [vecMulVec_apply,mul_comm]
  · intro x
    simp only [dotProduct,mulVec,vecMulVec_apply,Fin.sum_univ_three,star_trivial]
    nlinarith only [sq_nonneg (x 0*ξ 0+x 1*ξ 1+x 2*ξ 2)]

/-- The diagonal estimate already holds pointwise for positive semidefinite
reference matrices, including singular ones. -/
theorem roundedAbs4_density {F : Point 4 → ℝ} (hf : SphereC2 F) {ε : ℝ} (he : 0 < ε)
    (u : Dir 4) (R H : Mat3) (hr : R.PosSemidef) (hh : H.PosSemidef) :
    F u.val*disc3 (tangentHessian F u) R H ≤
      roundedAbs4 F ε u.val*disc3 (tangentHessian (roundedAbs4 F ε) u) R H := by
  let G := roundedAbs4 F ε
  let ξ := fun i => fderiv ℝ F u.val (sphereFrame u.val i)
  have h := congrArg (fun T => disc3 T R H) (roundedAbs4_hessian hf he u)
  change disc3 (G u.val • tangentHessian G u - F u.val • tangentHessian F u) R H =
    disc3 (ε^2 • (1:Mat3) + (ε^2/(G u.val)^2) • vecMulVec ξ ξ) R H at h
  rw [sub_eq_add_neg,←neg_smul,disc3_linear_first,disc3_linear_first] at h
  have p := disc3_nonneg_psd _ R H Matrix.PosSemidef.one hr hh
  have t := disc3_nonneg_psd _ R H (rank_one_psd ξ) hr hh
  have s := mul_nonneg (sq_nonneg ε) p
  have v := mul_nonneg (div_nonneg (sq_nonneg ε) (sq_nonneg (G u.val))) t
  change _ ≤ G u.val * disc3 (tangentHessian G u) R H
  linarith only [h,s,v]

/-- Smooth approximants of |F| have at least the original diagonal energy
for the actual smooth four-dimensional mixed-curvature form. -/
theorem SmoothPair4.rounded_abs_energy (P : SmoothPair4) {F : Point 4 → ℝ}
    (hf : SphereC2 F) {ε : ℝ} (he : 0 < ε) :
    (∫ u : Dir 4, F u.val * P.operator F u ∂P.weightedMeasure (sphereArea 4)) ≤
      ∫ u : Dir 4, roundedAbs4 F ε u.val * P.operator (roundedAbs4 F ε) u
        ∂P.weightedMeasure (sphereArea 4) := by
  let G := roundedAbs4 F ε
  have hg := roundedAbs4_smooth hf he
  have cont (L : Point 4 → ℝ) (hl : SphereC2 L) : Continuous (fun u : Dir 4 => L u.val) :=
    continuous_iff_continuousAt.mpr (fun u => (hl u).continuousAt.comp continuous_subtype_val.continuousAt)
  rw [P.weighted_pairing,P.weighted_pairing]
  apply integral_mono
  · apply sphere_integrable
    exact ((cont F hf).mul (P.density_continuous hf P.firstC2)).div_const 4
  · apply sphere_integrable
    exact ((cont G hg).mul (P.density_continuous hg P.firstC2)).div_const 4
  · intro u
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact roundedAbs4_density hf he u _ _ (P.firstCurvature u).posSemidef (P.secondCurvature u).posSemidef


theorem roundedAbs4_test_limit {F : Point 4 → ℝ} (hf : SphereC2 F)
    (μ : Measure (Dir 4)) [IsFiniteMeasure μ] {ε : ℕ → ℝ}
    (hp : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun j => ∫ u : Dir 4, roundedAbs4 F (ε j) u.val ∂μ) atTop
      (𝓝 (∫ u : Dir 4, |F u.val| ∂μ)) := by
  have cont (G : Point 4 → ℝ) (hg : SphereC2 G) : Continuous (fun u : Dir 4 => G u.val) :=
    continuous_iff_continuousAt.mpr (fun u => (hg u).continuousAt.comp continuous_subtype_val.continuousAt)
  apply movingIntegral (fun _ => μ) (fun u : Dir 4 => |F u.val|) _ ε (μ.real univ) _
    (fun j => (hp j).le) hε (fun _ => le_rfl)
  · intro j u
    obtain ⟨hl,hr⟩ := roundedAbs4_bounds F (hp j) u
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [hr]
  · exact fun _ => sphere_integrable μ (cont F hf).abs
  · exact fun j => sphere_integrable μ (cont _ (roundedAbs4_smooth hf (hp j)))
  · exact tendsto_const_nhds

end AFEquality
