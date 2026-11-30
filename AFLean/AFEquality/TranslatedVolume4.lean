import AFEquality.ParallelBodyVolume4

open MeasureTheory Set Filter
open scoped Topology BigOperators Pointwise
noncomputable section
namespace AFEquality

theorem ambientSupport_pointBody (v : Point 4) :
    ambientSupport (pointBody v) = fun x => pointFunctional v x := by
  funext x
  change sSup ((fun y => dot x y) '' {v}) = _
  rw [image_singleton,csSup_singleton,pointFunctional_apply]

theorem translate_support_matrix (K : Body 4) (hc : SphereC2 (ambientSupport K)) (v : Point 4)
    (u : Dir 4) : tangentHessian (ambientSupport (pointBody v+K)) u = tangentHessian (ambientSupport K) u := by
  rw [ambientSupport_add,ambientSupport_pointBody]
  have h := tangentHessian_linear_combination ((pointFunctional v).contDiff.contDiffAt) (hc u) 1 1
  simpa only [one_smul,tangentHessian_linear,zero_add] using h

private theorem translate_smooth (K : Body 4) (hc : SphereC2 (ambientSupport K)) (v : Point 4) :
    SphereC2 (ambientSupport (pointBody v+K)) := by
  intro u
  rw [ambientSupport_add,ambientSupport_pointBody]
  exact (pointFunctional v).contDiff.contDiffAt.add (hc u)

private theorem ball_nhds : (euclideanBall 4 : Set (Point 4)) ∈ 𝓝 0 := by
  have hd : Continuous (fun x : Point 4 => dot x x) := by unfold dot; fun_prop
  have h : dot (0:Point 4) 0 < 1 := by simp [dot]
  filter_upwards [hd.continuousAt.eventually_lt (continuousAt_const (y := (1:ℝ))) h] with x hx
  exact (euclideanBall_isUnit _ _).mpr hx.le

private theorem parallel_contains_interior (K : Body 4) {t : ℝ} (ht : 0 < t) {p : Point 4} (hp : p ∈ K) :
    p ∈ interior (parallelBody K t : Set (Point 4)) := by
  have hb := (set_smul_mem_nhds_zero_iff ht.ne').mpr ball_nhds
  have hsub : ∀ᶠ x : Point 4 in 𝓝 p, x-p ∈ t • (euclideanBall 4 : Set (Point 4)) := by
    apply (continuous_id.sub continuous_const).continuousAt.tendsto.eventually
    simpa using hb
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hsub] with x hx
  exact ⟨p,hp,x-p,hx,add_sub_cancel p x⟩

private theorem centered_shift {A : Body 4} {q : Point 4} (hq : q ∈ interior (A : Set (Point 4))) :
    (pointBody (-q) + A : Set (Point 4)) ∈ 𝓝 0 := by
  have hn : ∀ᶠ y : Point 4 in 𝓝 0, q+y ∈ (A : Set (Point 4)) := by
    have lim : ContinuousAt (fun y : Point 4 => q+y) 0 := continuousAt_const.add continuousAt_id
    apply lim.tendsto.eventually
    simpa using mem_interior_iff_mem_nhds.mp hq
  filter_upwards [hn] with y hy
  exact ⟨-q,rfl,q+y,hy,neg_add_cancel_left q y⟩

/-- Removing the location assumption. Translate by -s p for s in an open
interval about 1 and use the affine dependence of the integral on s. -/
theorem parallel_volume_arbitrary_origin (K : Body 4) (hc : SphereC2 (ambientSupport K))
    {t : ℝ} (ht : 0 < t) :
    4 * realVolume (parallelBody K t) = ∫ u, supportFn (parallelBody K t) u *
      (tangentHessian (ambientSupport (parallelBody K t)) u).det ∂sphereArea 4 := by
  let A := parallelBody K t
  have ha := parallel_smooth K ht.le hc
  obtain ⟨p,hp⟩ := K.nonempty
  have hp' := parallel_contains_interior K ht hp
  let d := fun u : Dir 4 => (tangentHessian (ambientSupport A) u).det
  have dh : Continuous d := (tangentHessian_continuous ha).matrix_det
  let J := ∫ u, dot p u.val * d u ∂sphereArea 4
  let T := ∫ u, supportFn A u * d u ∂sphereArea 4
  have eq (s : ℝ) (hs : s • p ∈ interior (A : Set (Point 4))) :
      4 * realVolume A = (-s)*J + T := by
    let v := -(s • p)
    have e : parallelBody (pointBody v + K) t = pointBody v + A := add_assoc _ _ _
    have h0 : (parallelBody (pointBody v+K) t : Set (Point 4)) ∈ 𝓝 0 := e.symm ▸ centered_shift hs
    have id := parallelBody_volume (pointBody v+K) (translate_smooth K hc v) ht h0
    rw [e,translate_volume] at id
    simp_rw [translate_support_matrix A ha v,support_add_body,point_support,add_mul] at id
    have hv (u : Dir 4) : dot v u.val = (-s)*dot p u.val := by
      simp [dot,v,Finset.mul_sum,smul_eq_mul,mul_assoc]
    simp_rw [hv,mul_assoc] at id
    have c : Continuous (fun u : Dir 4 => dot p u.val * d u) :=
      ((dot_continuous p).comp continuous_subtype_val).mul dh
    have hsplit := integral_add (sphere_integrable (sphereArea 4) (continuous_const.mul c : Continuous (fun u => (-s)*(dot p u.val*d u))))
      (sphere_integrable (sphereArea 4) ((supportFn_continuous A).mul dh))
    change 4*realVolume A = ∫ u, (-s)*(dot p u.val*d u) + supportFn A u*d u ∂sphereArea 4 at id
    rw [hsplit,integral_const_mul] at id
    exact id
  have near : ∀ᶠ s : ℝ in 𝓝 1, s • p ∈ interior (A : Set (Point 4)) := by
    apply (continuous_id.smul continuous_const).continuousAt.tendsto.eventually
    exact isOpen_interior.mem_nhds (by simpa using hp')
  obtain ⟨s,hs,hlt⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (1:ℝ)) (s := Ioi 1))).exists
  have one := eq 1 (by simpa using hp')
  have h := eq s hs
  have zero : (s-1)*J = 0 := by linarith
  have hj := (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr (ne_of_gt hlt))
  change 4*realVolume A = T
  simpa [hj] using one

end AFEquality
