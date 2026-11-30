import AFEquality.VariationBound4

open MeasureTheory Set Filter
open scoped Topology

noncomputable section
namespace AFEquality.C2Body4

private def ball : C2Body4 := ⟨euclideanBall 4,ballSupport_C2 (euclideanBall_isUnit 4)⟩

private theorem ballNhds : (ball.val : Set (Point 4)) ∈ 𝓝 0 := by
  have hd : Continuous (fun x : Point 4 => dot x x) := by unfold dot; fun_prop
  have h : dot (0:Point 4) 0 < 1 := by simp [dot]
  filter_upwards [hd.continuousAt.eventually_lt (continuousAt_const (y := (1:ℝ))) h] with x hx
  exact (euclideanBall_isUnit _ _).mpr hx.le

private theorem zero_add_mem (X Y : C2Body4) (hx : (0:Point 4) ∈ X.val) (hy : (0:Point 4) ∈ Y.val) :
    (0:Point 4) ∈ (X+Y).val := ⟨0,hx,0,hy,zero_add _⟩

private def defect (W K : C2Body4) := form W K K K - form K W K K

/-- The one-sided first variation is exact in a summand direction because
the two summands have nonnegative defects whose sum vanishes. -/
private theorem summand_defect (W P : C2Body4) (hw : (0:Point 4) ∈ W.val)
    (hp : (0:Point 4) ∈ P.val) : defect W ((W+ball)+P) = 0 := by
  let K := (W+ball)+P
  have order : K.val = parallelBody (W.val+P.val) 1 := by
    simp [K,ball,parallelBody,add_right_comm]
  have hk : (K.val : Set (Point 4)) ∈ 𝓝 0 := by
    apply mem_of_superset ballNhds
    intro x hx
    exact ⟨x,⟨0,hw,x,hx,zero_add _⟩,0,hp,add_zero _⟩
  have normal : Function.Injective (fun u : Dir 4 => supportGradient K.val u.val) := by
    rw [order]
    exact parallel_gradient_injective _ one_pos (W+P).smooth
  have nonneg (T : C2Body4) (ht : (0:Point 4) ∈ T.val) : 0 ≤ defect T K := by
    have v := firstVariation_upper K T hk ht normal
    have s := actual_mixedQ_symmetrized T K K K
    unfold defect
    linarith only [v,s]
  have h1 := nonneg W hw
  have h2 := nonneg (ball+P) (zero_add_mem _ _ (mem_of_mem_nhds ballNhds) hp)
  have sumzero : defect W K + defect (ball+P) K = 0 := by
    have e : W+(ball+P) = K := (add_assoc _ _ _).symm
    have z : defect (W+(ball+P)) K = 0 := by rw [e]; exact sub_self _
    dsimp only [defect] at z ⊢
    rw [form_add₁ W (ball+P) K K K,form_add₂ K W (ball+P) K K] at z
    linarith only [z]
  change defect W K = 0
  linarith only [sumzero,h1,h2]

private theorem centered_reciprocity (W X : C2Body4) (hw : (0:Point 4) ∈ W.val)
    (hx : (0:Point 4) ∈ X.val) : form W X X X = form X W X X := by
  let Y := W+ball
  have z0 : (0:Point 4) ∈ (0:C2Body4).val := by change (0:Point 4) ∈ ({0}:Set (Point 4)); simp
  have d₀ : defect W Y = 0 := by simpa only [add_zero] using summand_defect W 0 hw z0
  have d₁ := summand_defect W X hw hx
  have d₂ := summand_defect W (X+X) hw (zero_add_mem _ _ hx hx)
  have d₃ := summand_defect W ((X+X)+X) hw (zero_add_mem _ _ (zero_add_mem _ _ hx hx) hx)
  change defect W (Y+X) = 0 at d₁
  change defect W (Y+(X+X)) = 0 at d₂
  change defect W (Y+((X+X)+X)) = 0 at d₃
  simp only [defect,form_add₁,form_add₂,form_add₃,form_add₄] at d₀ d₁ d₂ d₃
  linarith only [d₀,d₁,d₂,d₃]

private def translate (v : Point 4) (K : C2Body4) : C2Body4 :=
  ⟨pointBody v + K.val, fun u => by
    rw [ambientSupport_add,ambientSupport_pointBody]
    exact (pointFunctional v).contDiff.contDiffAt.add (K.smooth u)⟩

private theorem translate_first (v : Point 4) (A B C D : C2Body4) :
    form (translate v A) B C D = form A B C D := by
  let density := fun u : Dir 4 => disc3 (B.H u) (C.H u) (D.H u)
  have cd : Continuous density := by
    have hb := tangentHessian_continuous B.smooth
    have hc := tangentHessian_continuous C.smooth
    have hd := tangentHessian_continuous D.smooth
    unfold density disc3
    fun_prop
  unfold form
  change (∫ u, supportFn (pointBody v+A.val) u * density u ∂sphereArea 4) = _
  simp_rw [support_add_body,point_support,add_mul]
  have i₁ : Integrable (fun u : Dir 4 => dot v u.val * density u) (sphereArea 4) :=
    sphere_integrable _ (((dot_continuous v).comp continuous_subtype_val).mul cd)
  have i₂ : Integrable (fun u : Dir 4 => supportFn A.val u * density u) (sphereArea 4) :=
    sphere_integrable _ ((supportFn_continuous A.val).mul cd)
  have cent : (∫ u, dot v u.val * density u ∂sphereArea 4) = 0 := curvature_centroid v B C D
  rw [integral_add i₁ i₂,cent,zero_add]

private theorem translate_matrix (v : Point 4) (K : C2Body4) (u : Dir 4) :
    (translate v K).H u = K.H u := translate_support_matrix K.val K.smooth v u

/-- The nonsymmetric-looking curvature integral actually has full reciprocity
on four genuine C² bodies. No positivity of the Hessians is required. -/
theorem actual_mixedQ_curvature (A B C D : C2Body4) :
    4 * mixedQ (m := 2) ![C.val,D.val] A.val B.val = form A B C D := by
  apply mixedQ_of_first_variation
  intro W X
  obtain ⟨w,hw⟩ := W.val.nonempty
  obtain ⟨x,hx⟩ := X.val.nonempty
  have centered (Y : C2Body4) (y : Point 4) (hy : y ∈ Y.val) : (0:Point 4) ∈ (translate (-y) Y).val :=
    ⟨-y,rfl,y,hy,neg_add_cancel y⟩
  have e := centered_reciprocity (translate (-w) W) (translate (-x) X) (centered _ _ hw) (centered _ _ hx)
  simp only [translate_first] at e
  simpa only [form,translate_matrix] using e

theorem geometric_first_variation (K W : C2Body4) :
    HasDerivWithinAt (fun t : ℝ => realVolume (K.val+t • W.val)) (form W K K K) (Ici 0) 0 :=
  curvature_iff_geometric_first_variation.mp actual_mixedQ_curvature K W

end AFEquality.C2Body4
