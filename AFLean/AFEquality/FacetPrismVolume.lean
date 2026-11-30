import AFEquality.FlatFaceAtoms

open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
namespace AFEquality

private theorem dot_flip' {n : ℕ} (x y : Point n) : dot x y=dot y x := by simp only [dot,mul_comm]

private def frameAssembly {n : ℕ} {w : Dir (n+1)} (F : FacetFrame w) :
    Point (n+1) →ₗ[ℝ] Point (n+1) :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) 0).smulRight w.val +
    F.lift.toLinearMap.comp (LinearMap.pi (fun i : Fin n => LinearMap.proj i.succ))

private theorem assembly_value {n : ℕ} {w : Dir (n+1)} (F : FacetFrame w) (v : Point (n+1)) :
    frameAssembly F v = v 0 • w.val+F.lift (fun i => v i.succ) := rfl

private theorem assembly_preserves_dot {n : ℕ} {w : Dir (n+1)} (F : FacetFrame w)
    (v z : Point (n+1)) : dot (frameAssembly F v) (frameAssembly F z)=dot v z := by
  let y : Point n := fun i => v i.succ
  let t : Point n := fun i => z i.succ
  have expand (a b p q : Point (n+1)) :
      dot (a+b) (p+q)=dot p a+dot p b+(dot q a+dot q b) := by
    rw [←normalLinear_apply,map_add,normalLinear_apply,normalLinear_apply,
      dot_flip' (a+b) p,dot_flip' (a+b) q,←normalLinear_apply p,←normalLinear_apply q,map_add,map_add]
    simp only [normalLinear_apply]
  rw [assembly_value,assembly_value,expand]
  change dot (z 0 • w.val) (v 0 • w.val)+dot (z 0 • w.val) (F.lift y)+
    (dot (F.lift t) (v 0 • w.val)+dot (F.lift t) (F.lift y))=dot v z
  have scaled (a : ℝ) (p q : Point (n+1)) : dot (a • p) q=a*dot p q := by
    simp [dot,Finset.mul_sum,mul_assoc]
  rw [scaled, dot_flip' w.val (v 0 • w.val),scaled,w.property,scaled,F.tangent,
    dot_flip' (F.lift t) (v 0 • w.val),scaled,F.tangent,F.isometry,dot_flip' t y]
  change _ = ∑ i, v i*z i
  rw [Fin.sum_univ_succ]
  change _ = v 0*z 0+dot y t
  ring

/-- Lebesgue measure in the given orthogonal facet chart has Jacobian one. -/
theorem facet_frame_measurePreserving {n : ℕ} {w : Dir (n+1)} (F : FacetFrame w) :
    MeasurePreserving (fun v : Point (n+1) => v 0 • w.val+F.lift (fun i => v i.succ)) := by
  classical
  let A := frameAssembly F
  let M := LinearMap.toMatrix' A
  have gram : M.transpose*M=1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    have e := assembly_preserves_dot F (Pi.single i 1) (Pi.single j 1)
    change dot (A (Pi.single i 1)) (A (Pi.single j 1))=_ at e
    simp only [M,Matrix.transpose_apply,LinearMap.toMatrix'_apply]
    have single (k : Fin (n+1)) : (fun t : Fin (n+1) => if t=k then (1:ℝ) else 0)=Pi.single k 1 := by
      funext t; simp [Pi.single_apply]
    simp only [single]
    calc
      _ = dot (Pi.single i 1 : Point (n+1)) (Pi.single j 1) := by
        exact e
      _ = _ := by simp [dot,Pi.single_apply,ite_mul,eq_comm]
  have sq := congrArg Matrix.det gram
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at sq
  have determinant : M.det=LinearMap.det A := LinearMap.det_toMatrix' A
  rw [determinant] at sq
  have pm := mul_self_eq_one_iff.mp sq
  have absDet : |LinearMap.det A|=1 := by rcases pm with h|h <;> simp [h]
  have nz : LinearMap.det A ≠ 0 := fun h => by simp [h] at absDet
  change MeasurePreserving A
  exact ⟨A.continuous_of_finiteDimensional.measurable,by
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi nz,abs_inv,absDet]; simp⟩

private theorem normal_segment_description {n : ℕ} (x : Point n) :
    (normalSegment x : Set (Point n))=(fun t : ℝ => t • x) '' Icc 0 1 := by
  change closure (convexHull ℝ (({0} : Set (Point n)) ∪ {x}))=_
  rw [singleton_union,convexHull_pair,segment_eq_image]
  simp only [smul_zero,zero_add]
  exact (isCompact_Icc.image (continuous_id.smul continuous_const)).isClosed.closure_eq

/-- The unit prism over a compact convex set in an affine hyperplane has
volume equal to its base volume in the project's orthogonal facet chart. -/
theorem normal_prism_volume {n : ℕ} (w : Dir (n+1)) (T : Body (n+1)) (c : ℝ)
    (level : ∀ x ∈ T, dot w.val x=c) :
    realVolume (normalSegment w.val+T) = realVolume (chartBody (euclideanFacetFrame w).projection T) := by
  let F := euclideanFacetFrame w
  let P := chartBody F.projection T
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  let A := frameAssembly F
  have desc : A ⁻¹' (↑(normalSegment w.val+T) : Set (Point (n+1))) =
      e ⁻¹' (Icc c (c+1) ×ˢ (P : Set (Point n))) := by
    ext z
    let y : Point n := fun i => z i.succ
    change A z ∈ normalSegment w.val+T ↔ z 0 ∈ Icc c (c+1) ∧ (fun i => z ((0 : Fin (n+1)).succAbove i)) ∈ P
    simp only [Fin.zero_succAbove]
    constructor
    · rintro ⟨s,hs,p,hp,eq⟩
      change s ∈ (normalSegment w.val : Set _) at hs
      rw [normal_segment_description] at hs
      obtain ⟨a,ha,rfl⟩ := hs
      change a • w.val+p = z 0 • w.val+F.lift y at eq
      have top := congrArg (normalLinear w.val) eq
      simp only [map_add,map_smul,normalLinear_apply,w.property,F.tangent,smul_eq_mul,
        mul_one,add_zero,level p hp] at top
      refine ⟨⟨by linarith only [ha.1,top],by linarith only [ha.2,top]⟩,p,hp,?_⟩
      have rec := F.reconstruct p
      rw [level p hp] at rec
      have ex : F.lift (F.projection p)=F.lift y := by
        rw [←top,add_smul] at eq
        rw [rec]
        calc
          _ = (a • w.val+p)-(a • w.val+c • w.val) := by abel
          _ = _ := by rw [eq]; abel
      exact (F.rightInv _).symm.trans ((congrArg F.projection ex).trans (F.rightInv _))
    · rintro ⟨h0,p,hp,py⟩
      refine ⟨(z 0-c) • w.val,?_,p,hp,?_⟩
      · change (z 0-c) • w.val ∈ (normalSegment w.val : Set (Point (n+1)))
        rw [normal_segment_description]
        exact ⟨z 0-c,⟨by linarith only [h0.1],by linarith only [h0.2]⟩,rfl⟩
      · change (z 0-c) • w.val+p=z 0 • w.val+F.lift y
        change F.projection p=y at py
        rw [←py,F.reconstruct,level p hp,sub_smul]
        abel
  have prism := (facet_frame_measurePreserving F).measure_preimage
    (normalSegment w.val+T).isCompact.measurableSet.nullMeasurableSet
  change volume (A ⁻¹' _) = _ at prism
  rw [desc] at prism
  have mp := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  rw [mp.measure_preimage (measurableSet_Icc.prod P.isCompact.measurableSet).nullMeasurableSet] at prism
  unfold realVolume
  rw [←prism]
  change ((volume.prod volume) (_ ×ˢ _)).toReal=(volume (P : Set (Point n))).toReal
  rw [Measure.prod_prod,ENNReal.toReal_mul]
  change volume.real (Icc c (c+1))*_=_
  simp

end AFEquality
