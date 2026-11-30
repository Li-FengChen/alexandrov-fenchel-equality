import AFEquality.BallSupportInclusion
import AFEquality.PlanarMixedPositive

open Set Filter MeasureTheory
open scoped Topology BigOperators NNReal ENNReal
noncomputable section
namespace AFEquality

/-- Realize a finite positive support-number formula by its atomic measure. -/
theorem area_of_weighted_normals {m : ℕ} {ι : Type*} [Fintype ι]
    (C : Fin m → Body (m+2)) (Z : Body (m+2))
    (u : ι → Dir (m+2)) (w : ι → ℝ≥0)
    (formula : ∀ X, ((m+2:ℕ):ℝ)*mixedQ C X Z=∑ i,(w i:ℝ)*supportFn X (u i)) :
    representsArea C Z (∑ i, w i • Measure.dirac (u i)) := by
  classical
  refine ⟨inferInstance,fun X => ?_⟩
  have integrable (i : ι) : Integrable (supportFn X) (w i • Measure.dirac (u i)) :=
    sphere_integrable _ (supportFn_continuous X)
  rw [integral_finset_sum_measure (fun i _ => integrable i),formula]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ x, supportFn X x ∂((w i : ℝ≥0∞) • Measure.dirac (u i))) = _
  rw [integral_smul_measure,integral_dirac]
  rfl

/-- Extend mixed area representation by one ambient dimension. Facet weights
come from positive mixed volumes in the lower dimension. -/
theorem areaFamily_of_lower_nonnegative_and_fan {m : ℕ}
    (lower : ∀ (G : Fin m → Body (m+2)) (P Q : Body (m+2)), 0 ≤ mixedQ G P Q) (face : FanFaceSum m)
    (C : Fin (m+1) → Body (m+3)) : areaFamily C := by
  classical
  intro Z
  obtain ⟨k,V,origin,_,_⟩ := coordinate_simplex_in (n := m+2) (U := univ) univ_mem
  let T := fanVertexHull V.vertex
  have fin : FiniteHull T := ⟨range V.vertex,finite_range _,rfl⟩
  let A : Fin (m+2) → Body (m+3) := Fin.cons Z C
  obtain ⟨Aj,lim,charts,_⟩ := simultaneous_fan_sequence T A fin origin
  let Cj (j : ℕ) (i : Fin (m+1)) := Aj j i.succ
  let Zj (j : ℕ) := Aj j 0
  have represent (j : ℕ) : ∃ μ, representsArea (Cj j) (Zj j) μ := by
    let D := (charts j).some
    let F (i : Fin D.count) (X : Body (m+3)) :=
      chartBody (euclideanFacetFrame (D.u i)).projection (exposedFaceBody (D.u i) X)
    let subs (i : Fin D.count) (h : Fin m) := F i (Cj j h.succ)
    let w (i : Fin D.count) : ℝ≥0 :=
      ⟨mixedQ (subs i) (F i (Zj j)) (F i (Cj j 0)),lower _ _ _⟩
    apply Exists.intro _ (area_of_weighted_normals (Cj j) (Zj j) D.u w ?_)
    intro X
    have rows : Fin.cons (α := fun _ : Fin (m+1) => Body (m+3)) (Cj j 0)
        (fun h => Cj j h.succ)=Cj j := funext (Fin.cases rfl (fun _ => rfl))
    have h := face D.u D.k D.V (fun i => Cj j i.succ) (fun i => D.bodies i.succ.succ)
      X (Zj j) (Cj j 0) (D.bodies 0) (D.bodies (0 : Fin (m+1)).succ)
    rw [rows] at h
    rw [h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((m+3:ℕ):ℝ)*(supportFn X (D.u i)*((w i:ℝ)/((m:ℝ)+3)))=(w i:ℝ)*supportFn X (D.u i)
    push_cast
    field_simp
    ring
  choose μj rep using represent
  exact (existsUnique_area_of_hausdorff (euclideanBall_isUnit _) Cj Zj μj rep
    (fun i => by simpa only [Cj,A,Fin.cons_succ] using (tendsto_pi_nhds.mp lim i.succ))
    (by simpa only [Zj,A,Fin.cons_zero] using (tendsto_pi_nhds.mp lim 0))).exists

/-- The facet formulas in ambient dimensions three and higher already
construct all their positive area measures, with no planar formula. -/
theorem higher_area_of_facets (faces : ∀ m, PolytopeFaceSum m) :
    ∀ m (C : Fin (m+1) → Body (m+3)), areaFamily C := by
  intro m
  induction m with
  | zero =>
    exact areaFamily_of_lower_nonnegative_and_fan planar_mixed_nonnegative
      (fan_face_sum_of_polytopes (faces 0))
  | succ m ih =>
    exact areaFamily_of_lower_nonnegative_and_fan
      (fun G => areaFamily.nonneg_body _ (ih G)) (fan_face_sum_of_polytopes (faces (m+1)))

/-- Hausdorff-dense finite hulls for one arbitrary body, including a point. -/
theorem finiteHull_sequence {n : ℕ} (X : Body n) :
    ∃ Xj : ℕ → Body n, (∀ j, FiniteHull (Xj j)) ∧ Tendsto Xj atTop (𝓝 X) := by
  let e (j : ℕ) := (1:ℝ)/((j:ℝ)+1)
  have pe (j) : 0 < e j := by dsimp [e]; positivity
  choose Xj finite _ _ close using fun j =>
    finite_hull_net X finite_empty (empty_subset _) (pe j)
  exact ⟨Xj,finite,tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) close tendsto_one_div_add_atTop_nhds_zero_nat)⟩

/-- Ordinary AF on finite hulls extends to arbitrary compact convex bodies
by joint continuity of volume polarization in all slots. -/
theorem ordinaryAF_of_finite_hulls {m : ℕ}
    (finiteAF : ∀ (C : Fin m → Body (m+2)) (X Y : Body (m+2)),
      (∀ i, FiniteHull (C i)) → FiniteHull X → FiniteHull Y →
      mixedQ C X X*mixedQ C Y Y ≤ (mixedQ C X Y)^2)
    (C : Fin m → Body (m+2)) : OrdinaryAF C := by
  intro X Y
  choose Cj cf clim using fun i => finiteHull_sequence (C i)
  obtain ⟨Xj,xf,xlim⟩ := finiteHull_sequence X
  obtain ⟨Yj,yf,ylim⟩ := finiteHull_sequence Y
  have limit {P Q : Body (m+2)} {Pj Qj : ℕ → Body (m+2)}
      (p : Tendsto Pj atTop (𝓝 P)) (q : Tendsto Qj atTop (𝓝 Q)) :
      Tendsto (fun j => mixedQ (fun i => Cj i j) (Pj j) (Qj j)) atTop (𝓝 (mixedQ C P Q)) := by
    let f : ((Fin m → Body (m+2)) × Body (m+2) × Body (m+2)) → ℝ :=
      fun s => mixedQ s.1 s.2.1 s.2.2
    have cont : Continuous f := mixedQ_continuous
      (fun i => (continuous_apply i).comp continuous_fst)
      (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
    have hc : Tendsto (fun j i => Cj i j) atTop (𝓝 C) := tendsto_pi_nhds.mpr clim
    have joint := hc.prodMk_nhds (p.prodMk_nhds q)
    change Tendsto (f ∘ (fun j => ((fun i => Cj i j),Pj j,Qj j))) atTop (𝓝 (f (C,P,Q)))
    exact (cont.tendsto (C,P,Q)).comp joint
  exact le_of_tendsto_of_tendsto' ((limit xlim xlim).mul (limit ylim ylim)) ((limit xlim ylim).pow 2)
    (fun j => finiteAF _ _ _ (fun i => cf i j) (xf j) (yf j))

end AFEquality
