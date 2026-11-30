import AFEquality.TranslatedVolume4

open MeasureTheory Set Filter Metric Matrix
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

/-- Parallel bodies tend to the original body in its actual Hausdorff metric. -/
theorem tendsto_parallel_zero (K : Body 4) : Tendsto (parallelBody K) (𝓝 (0:ℝ)) (𝓝 K) := by
  let B := euclideanBall 4
  obtain ⟨R,hR,hb⟩ := B.isBounded.exists_pos_norm_le
  have hzero : (0 : Point 4) ∈ B := (euclideanBall_isUnit 4 0).mpr (by simp [dot])
  have distbound (r : ℝ) : dist (parallelBody K r) K ≤ |r| * R := by
    rw [←ConvexBody.hausdorffDist_coe]
    apply hausdorffDist_le_of_mem_dist (mul_nonneg (abs_nonneg _) hR.le)
    · rintro x ⟨a,ha,_,⟨b,h_b,rfl⟩,rfl⟩
      refine ⟨a,ha,?_⟩
      simpa [dist_eq_norm,norm_smul,Real.norm_eq_abs] using mul_le_mul_of_nonneg_left (hb b h_b) (abs_nonneg r)
    · intro x hx
      refine ⟨x,⟨x,hx,r • (0:Point 4),Set.smul_mem_smul_set hzero,by simp⟩,?_⟩
      simpa only [dist_self] using mul_nonneg (abs_nonneg r) hR.le
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (div_pos hε hR)] with r hr
  exact (distbound r).trans_lt ((lt_div_iff₀ hR).mp (by simpa [mem_ball,dist_eq_norm] using hr))

theorem parallel_matrix (K : Body 4) (hc : SphereC2 (ambientSupport K))
    {t : ℝ} (ht : 0 ≤ t) (u : Dir 4) :
    tangentHessian (ambientSupport (parallelBody K t)) u =
      tangentHessian (ambientSupport K) u + t • (1 : Mat3) := by
  rw [parallel_support K ht]
  simpa only [one_smul,tangentHessian_unitBall (euclideanBall_isUnit 4)] using
    tangentHessian_linear_combination (hc u) (ballSupport_C2 (euclideanBall_isUnit 4) u) 1 t

/-- Single-body volume formula with no location, full-dimensionality or strict
curvature hypothesis. The approximants have an actual positive ball summand. -/
theorem realVolume_support_det (K : Body 4) (hc : SphereC2 (ambientSupport K)) :
    4 * realVolume K = ∫ u, supportFn K u * (tangentHessian (ambientSupport K) u).det ∂sphereArea 4 := by
  let J : ℝ × Dir 4 → ℝ := fun p => (supportFn K p.2+p.1) *
    (tangentHessian (ambientSupport K) p.2 + p.1 • (1 : Mat3)).det
  have cont : Continuous J := (((supportFn_continuous K).comp continuous_snd).add continuous_fst).mul
    ((((tangentHessian_continuous hc).comp continuous_snd).add
      (continuous_fst.smul (continuous_const (y := (1:Mat3))))).matrix_det)
  let g : C(ℝ,C(Dir 4,ℝ)) := ContinuousMap.curry ⟨J,cont⟩
  have eq (t : ℝ) (ht : 0 < t) : 4*realVolume (parallelBody K t) =
      ∫ u, (g t) u ∂sphereArea 4 := by
    rw [parallel_volume_arbitrary_origin K hc ht]
    apply integral_congr_ae (Eventually.of_forall fun u => ?_)
    change supportFn (parallelBody K t) u * _ = (supportFn K u+t) * _
    have h : supportFn (parallelBody K t) u = supportFn K u + t := by
      simp [parallelBody,support_add_body,support_scale_body _ _ ht.le,unitBall_support (euclideanBall_isUnit 4)]
    rw [h,parallel_matrix K hc ht.le u]
  have lv : Tendsto (fun t => 4*realVolume (parallelBody K t)) (𝓝[>] (0:ℝ)) (𝓝 (4*realVolume K)) :=
    tendsto_const_nhds.mul (((realVolume_continuous 4).tendsto K).comp
      ((tendsto_parallel_zero K).mono_left nhdsWithin_le_nhds))
  have li := ((continuous_sphere_integral (sphereArea 4)).comp g.continuous).continuousAt
      (x := (0:ℝ))
  have ev : (fun t => 4*realVolume (parallelBody K t)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun t => ∫ u, (g t) u ∂sphereArea 4) := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
    exact eq t ht
  have same := tendsto_nhds_unique (lv.congr' ev) (li.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [g,J] using same

namespace C2Body4

/-- Symmetrized curvature formula for the actual mixed volume of four C²
support functions, including lower-dimensional bodies. -/
theorem actual_mixedQ_symmetrized (A B C D : C2Body4) :
    16 * mixedQ (m := 2) ![C.val,D.val] A.val B.val =
      form A B C D + form B A C D + form C A B D + form D A B C :=
  mixedQ_symmetrized (fun T => realVolume_support_det T.val T.smooth) A B C D

/-- Only reciprocity of the first two slots remains to identify one integral. -/
theorem actual_mixedQ_of_reciprocity
    (reciprocity : ∀ W X Y Z : C2Body4, form W X Y Z = form X W Y Z)
    (A B C D : C2Body4) : 4 * mixedQ (m := 2) ![C.val,D.val] A.val B.val = form A B C D :=
  mixedQ_curvature (fun T => realVolume_support_det T.val T.smooth) reciprocity A B C D

end C2Body4
end AFEquality
