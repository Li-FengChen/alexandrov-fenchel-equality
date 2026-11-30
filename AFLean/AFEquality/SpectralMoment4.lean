import AFEquality.FilteredReplacement4

open MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace AFEquality.SmoothPair4

/-- Homogeneous spherical tests, including smooth regularizations of virtual bodies. -/
def homogeneousTests4 : Submodule ℝ (Point 4 → ℝ) where
  carrier := {F | SphereC2 F ∧ homogeneousTest F}
  zero_mem' := ⟨fun _ => contDiffAt_const,fun _ _ _ => by simp⟩
  add_mem' := by
    rintro F G ⟨hF,Fh⟩ ⟨hG,Gh⟩
    exact ⟨fun u => (hF u).add (hG u),fun r hr x => by simp [Fh r hr,Gh r hr,mul_add]⟩
  smul_mem' := by
    rintro a F ⟨hF,Fh⟩
    exact ⟨fun u => (hF u).const_smul a,fun r hr x => by simp [Fh r hr,smul_eq_mul,mul_left_comm]⟩

def bodyTest (T : C2Body4) : homogeneousTests4 :=
  ⟨T.h,T.smooth,fun r hr x => support_positive_homogeneous T.val r hr x⟩

/-- Paired continuous tests as elements of the actual weighted Hilbert space. -/
def testEmbeddings (P : SmoothPair4) :
    (homogeneousTests4 →ₗ[ℝ] P.hilbert4) × (homogeneousTests4 →ₗ[ℝ] P.hilbert4) :=
  let J : homogeneousTests4 →ₗ[ℝ] C(Dir 4,ℝ) := {
    toFun f := ⟨fun u => f.val u.val,continuous_iff_continuousAt.mpr (fun u =>
      (f.property.1 u).continuousAt.comp continuous_subtype_val.continuousAt)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let A : homogeneousTests4 →ₗ[ℝ] C(Dir 4,ℝ) := {
    toFun f := ⟨P.operator f.val,P.operator_continuous f.property.1⟩
    map_add' f g := by
      ext u
      simpa only [one_smul,one_mul] using
        P.operator_linear_combination f.property.1 g.property.1 1 1 u
    map_smul' r f := by
      ext u
      simpa only [zero_smul,zero_mul,add_zero,smul_eq_mul] using
        P.operator_linear_combination f.property.1 f.property.1 r 0 u }
  let i := (ContinuousMap.toLp (E := ℝ) 2 (P.weightedMeasure (sphereArea 4)) ℝ).toLinearMap
  (i.comp J,i.comp A)

/-- The same geometric eigenbasis can be used in the absolute moment and filtered
replacement arguments, because their Hilbert-space representatives agree. -/
def homogeneousOfVirtual (f : virtualTests4) : homogeneousTests4 := by
  refine ⟨f.val,?_⟩
  obtain ⟨X,Y,h⟩ := f.property
  rw [h]
  refine ⟨fun u => (X.smooth u).sub (Y.smooth u),?_⟩
  intro r hr x
  simp only [Pi.sub_apply]
  change ambientSupport X.val (r • x) - ambientSupport Y.val (r • x) = _
  rw [support_positive_homogeneous _ _ hr,support_positive_homogeneous _ _ hr]
  change r*X.h x-r*Y.h x = r*(X.h x-Y.h x)
  ring

theorem diagonal_on_virtual (P : SmoothPair4) {ι : Type*} (b : HilbertBasis ι ℝ P.hilbert4)
    (l : ι → ℝ) (diag : ∀ (z : homogeneousTests4) i,
      ⟪b i,P.testEmbeddings.2 z⟫_ℝ = l i * ⟪b i,P.testEmbeddings.1 z⟫_ℝ) :
    ∀ z i, ⟪b i,P.operatorMap z⟫_ℝ = l i * ⟪b i,P.valueMap z⟫_ℝ :=
  fun z i => diag (homogeneousOfVirtual z) i

private theorem inner_test (P : SmoothPair4) (f g : homogeneousTests4) :
    ⟪P.testEmbeddings.1 f,P.testEmbeddings.2 g⟫_ℝ = P.smoothQ f.val g.val := by
  simp only [testEmbeddings,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,ContinuousMap.inner_toLp]
  apply integral_congr_ae (Filter.Eventually.of_forall fun _ => ?_)
  simp [mul_comm]

/-- One possibly positive mode suffices for Schwarz at every positive test direction,
including directions different from the reference defining the weight. -/
private theorem spectral_primitive {ι V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J A : V →ₗ[ℝ] H) (b : HilbertBasis ι ℝ H) (l : ι → ℝ) (top : ι)
    (neg : ∀ i, i ≠ top → l i ≤ 0) (diag : ∀ z i, ⟪b i,A z⟫_ℝ = l i * ⟪b i,J z⟫_ℝ) :
    let q := (innerₗ H).compl₁₂ J A
    (∀ x y, q x y = q y x) ∧ ∀ T, 0 < q T T → ∀ z, q z T = 0 → q z z ≤ 0 := by
  let q := (innerₗ H).compl₁₂ J A
  let c := fun z : V => ⟪b top,J z⟫_ℝ
  have hs (x y : V) :
      HasSum (fun i => l i * (⟪b i,J x⟫_ℝ * ⟪b i,J y⟫_ℝ)) (q x y) := by
    convert b.hasSum_inner_mul_inner (J x) (A y) using 1
    ext i
    rw [real_inner_comm (J x),diag]
    ring
  have symm (x y : V) : q x y = q y x :=
    (hs x y).unique (by simpa only [mul_comm ⟪b _,J y⟫_ℝ ⟪b _,J x⟫_ℝ] using hs y x)
  have nonpos (x : V) (hx : c x=0) : q x x ≤ 0 := by
    apply hasSum_le _ (hs x x) hasSum_zero
    intro i
    by_cases eq : i=top
    · subst i; change l top * (c x * c x) ≤ 0; simp [hx]
    · exact mul_nonpos_of_nonpos_of_nonneg (neg _ eq) (mul_self_nonneg _)
  refine ⟨symm,?_⟩
  intro T hT z hz
  change 0 < q T T at hT
  change q z T = 0 at hz
  change q z z ≤ 0
  have ht : c T ≠ 0 := fun h => (not_lt_of_ge (nonpos T h)) hT
  let w := c T • z - c z • T
  have hw : c w = 0 := by simp [c,w,inner_sub_right,real_inner_smul_right,mul_comm]
  have h := nonpos w hw
  simp only [w,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    symm T z,hz,mul_zero,sub_zero,zero_sub] at h
  apply le_of_not_gt
  intro bad
  nlinarith only [h,mul_pos (sq_pos_of_ne_zero ht) bad,mul_nonneg (sq_nonneg (c z)) hT.le]

/-- The four-dimensional absolute moment bound (E1) follows from the old
operator's spectral diagonalization on the actual homogeneous test space. -/
theorem absolute_moment_of_spectral_basis (P : SmoothPair4) {ι : Type*}
    (b : HilbertBasis ι ℝ P.hilbert4) (l : ι → ℝ) (top : ι)
    (neg : ∀ i, i ≠ top → l i ≤ 0)
    (diag : ∀ (z : homogeneousTests4) i,
      ⟪b i,P.testEmbeddings.2 z⟫_ℝ = l i * ⟪b i,P.testEmbeddings.1 z⟫_ℝ)
    (F : homogeneousTests4) (T U : C2Body4) (hT : 0 < P.smoothQ T.h T.h) :
    (P.absMoment F.val U)^2 ≤
      (2*(P.absMoment F.val T)^2/P.smoothQ T.h T.h-P.smoothQ F.val F.val)*
      (2*(P.smoothQ U.h T.h)^2/P.smoothQ T.h T.h-P.smoothQ U.h U.h) := by
  let q := (innerₗ P.hilbert4).compl₁₂ P.testEmbeddings.1 P.testEmbeddings.2
  have qp (x y : homogeneousTests4) : q x y = P.smoothQ x.val y.val := P.inner_test x y
  obtain ⟨symm,pr⟩ := spectral_primitive P.testEmbeddings.1 P.testEmbeddings.2 b l top neg diag
  have pos : 0 < q (bodyTest T) (bodyTest T) := by rw [qp]; exact hT
  have h := energySq_nonneg q symm (bodyTest T) (bodyTest U) pos (pr _ pos)
  simp only [energySq,qp,bodyTest] at h
  apply P.absolute_moment_from_homogeneous F.property.1 F.property.2 T U _ h
  intro L hL hhom
  let z : homogeneousTests4 := ⟨L,hL,hhom⟩
  simpa only [energySq,qp,bodyTest,z] using
    formSchwarz q symm (bodyTest T) pos (pr _ pos) z (bodyTest U)

end AFEquality.SmoothPair4
