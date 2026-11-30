import AFEquality.FiniteEuclideanInputs

open Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

/-- The support functions of a polytope and its exposed face coincide in
some neighborhood of the exposing direction. This includes positive-dimensional faces. -/
theorem polytope_agrees_near_face {n : ℕ} (T : Body n) (finite : FiniteHull T) (w : Dir n) :
    ∀ᶠ v in 𝓝 w, supportFn T v=supportFn (exposedFaceBody w T) v := by
  classical
  let F := exposedFaceBody w T
  obtain ⟨A,fa,desc⟩ := finite
  have sub : A ⊆ (T : Set (Point n)) := desc ▸ subset_convexHull ℝ A
  obtain ⟨x,hx⟩ := F.nonempty
  have peak := ((mem_exposedFaceBody ..).mp hx).2
  have flip (v : Dir n) (z : Point n) : dot v.val z=dot z v.val := by simp only [dot,mul_comm]
  have cont (z : Point n) : Continuous (fun v : Dir n => dot v.val z) := by
    simpa only [dot,mul_comm] using (dot_continuous z).comp continuous_subtype_val
  letI := fa.fintype
  have bound (y : A) : ∀ᶠ v : Dir n in 𝓝 w, dot v.val y.val ≤ supportFn F v := by
    by_cases hy : y.val ∈ F
    · exact Eventually.of_forall fun v => (flip v _).trans_le (point_le_support F _ hy v)
    have neq : dot w.val y.val ≠ supportFn T w :=
      fun eq => hy ((mem_exposedFaceBody ..).mpr ⟨sub y.property,eq⟩)
    have strict := ((flip w _).trans_le (point_le_support T _ (sub y.property) w)).lt_of_ne neq
    have near : ∀ᶠ v : Dir n in 𝓝 w, dot v.val y.val < dot v.val x :=
      (isOpen_lt (cont _) (cont _)).mem_nhds (strict.trans_eq peak.symm)
    exact near.mono fun v h => h.le.trans ((flip v x).trans_le (point_le_support F _ hx v))
  filter_upwards [eventually_all.mpr bound] with v hv
  apply le_antisymm
  · apply csSup_le (T.nonempty.image _)
    rintro _ ⟨z,hz,rfl⟩
    have inHalf (a : Point n) (ha : a ∈ A) : normalLinear v.val a ≤ supportFn F v := by
      rw [normalLinear_apply]; exact hv ⟨a,ha⟩
    have upper := convexHull_min inHalf (convex_halfSpace_le (normalLinear v.val).isLinear (supportFn F v))
      (desc ▸ hz)
    change normalLinear v.val z ≤ supportFn F v at upper
    simpa only [normalLinear_apply] using upper
  · apply csSup_le (F.nonempty.image _)
    rintro _ ⟨z,hz,rfl⟩
    exact (flip v z).trans_le (point_le_support T _ ((mem_exposedFaceBody ..).mp hz).1 v)

private theorem moment_exchange_slot {m : ℕ} (area : ∀ C : Fin m → Body (m+2), areaFamily C)
    (C : Fin m → Body (m+2)) (i : Fin m) (T : Body (m+2)) (g : supportDifferences (m+2)) :
    areaFamily.moment C (area C) T g =
      areaFamily.moment (Function.update C i T) (area _) (C i) g := by
  have exchange (X : Body (m+2)) : mixedQ C X T=mixedQ (Function.update C i T) X (C i) := by
    rw [mixedQ_comm C X T,mixedQ_swap_slot C i T X,mixedQ_comm (Function.update C i T)]
  obtain ⟨X,Y,rfl⟩ := write_diff g
  simp only [map_sub,areaFamily.moment_body,exchange]

private theorem moment_local {m : ℕ} (C : Fin m → Body (m+2)) (rep : areaFamily C)
    (P F : Body (m+2)) (inc : (F : Set (Point (m+2))) ⊆ P) (g : supportDifferences (m+2))
    (ng : ∀ v, 0 ≤ g.val v) (localEq : ∀ v, g.val v ≠ 0 → supportFn P v=supportFn F v) :
    areaFamily.moment C rep P g=areaFamily.moment C rep F g := by
  let h := ofBody P-ofBody F
  have nh (v : Dir (m+2)) : 0 ≤ h.val v := by
    change 0 ≤ supportFn P v-supportFn F v
    apply sub_nonneg.mpr
    apply csSup_le (F.nonempty.image _)
    rintro _ ⟨z,hz,rfl⟩
    exact (show dot v.val z=dot z v.val by simp only [dot,mul_comm]).trans_le (point_le_support P _ (inc hz) v)
  have zero := form_zero_of_disjoint C rep g h ng nh (fun v => by
    rcases eq_or_ne (g.val v) 0 with e | e
    · exact Or.inl e
    · exact Or.inr (sub_eq_zero.mpr (localEq v e)))
  change areaFamily.form C rep g (ofBody P-ofBody F)=0 at zero
  simpa only [map_sub,areaFamily.form_body_right,sub_eq_zero] using zero

/-- All slots localize simultaneously on a neighborhood of an arbitrary
direction. No AF inequality or mixed-volume face formula enters the proof. -/
theorem local_moment_on_exposed_faces {m : ℕ}
    (area : ∀ C : Fin m → Body (m+2), areaFamily C)
    (C : Fin m → Body (m+2)) (Z : Body (m+2)) (fc : ∀ i, FiniteHull (C i)) (fz : FiniteHull Z)
    (w : Dir (m+2)) : ∃ U ∈ 𝓝 w, ∀ (g : supportDifferences (m+2)), (∀ v, 0 ≤ g.val v) →
      (∀ v ∉ U, g.val v=0) → areaFamily.moment C (area C) Z g =
        areaFamily.moment (fun i => exposedFaceBody w (C i)) (area _) (exposedFaceBody w Z) g := by
  classical
  let F := exposedFaceBody w
  let U := {v : Dir (m+2) | supportFn Z v=supportFn (F Z) v ∧ ∀ i, supportFn (C i) v=supportFn (F (C i)) v}
  have near : U ∈ 𝓝 w := (polytope_agrees_near_face Z fz w).and
    (eventually_all.mpr (fun i => polytope_agrees_near_face (C i) (fc i) w))
  refine ⟨U,near,?_⟩
  intro g ng cutoff
  have inside {v} (nonzero : g.val v ≠ 0) : v ∈ U := not_not.mp (fun outside => nonzero (cutoff v outside))
  have inc (P : Body (m+2)) : (F P : Set (Point (m+2))) ⊆ P := fun _ h => ((mem_exposedFaceBody ..).mp h).1
  let H (s : Finset (Fin m)) (i : Fin m) := if i ∈ s then F (C i) else C i
  have go (s : Finset (Fin m)) : areaFamily.moment C (area C) Z g =
      areaFamily.moment (H s) (area _) Z g := by
    induction s using Finset.induction_on with
    | empty => simp [H]
    | @insert i s fresh ih =>
      have update : H (insert i s)=Function.update (H s) i (F (C i)) := by
        funext j
        by_cases eq : j=i
        · subst j; simp [H]
        · simp [H,eq,Function.update_of_ne eq]
      rw [ih,update,moment_exchange_slot area (H s) i Z g,
        moment_exchange_slot area (Function.update (H s) i (F (C i))) i Z g,
        Function.update_idem,Function.update_self,show H s i=C i by simp [H,fresh]]
      exact moment_local _ _ _ _ (inc _) g ng (fun _ nz => (inside nz).2 i)
  have top : H Finset.univ=fun i => F (C i) := by funext i; simp [H]
  have allSlots := go Finset.univ
  rw [top] at allSlots
  exact allSlots.trans (moment_local _ _ _ _ (inc _) g ng (fun _ nz => (inside nz).1))

/-- The four-dimensional localization is unconditional in the concrete
mixed-volume model, because the four-dimensional measures already exist. -/
theorem local_mixed_area_on_faces4 (C D Z : Body 4)
    (fc : FiniteHull C) (fd : FiniteHull D) (fz : FiniteHull Z) (w : Dir 4) :
    ∃ U ∈ 𝓝 w, ∀ g : supportDifferences 4, (∀ v, 0 ≤ g.val v) → (∀ v ∉ U, g.val v=0) →
      (∫ v, g.val v ∂actualMixedArea4 C D Z) =
        ∫ v, g.val v ∂actualMixedArea4 (exposedFaceBody w C) (exposedFaceBody w D) (exposedFaceBody w Z) := by
  have area (G : Fin 2 → Body 4) : areaFamily G := by
    have eq : G=![G 0,G 1] := by funext i; fin_cases i <;> rfl
    rw [eq]
    exact fun X => ⟨_,actualMixedArea4_represents _ _ X⟩
  obtain ⟨U,near,eq⟩ := local_moment_on_exposed_faces (m := 2) area ![C,D] Z
    (fun i => by fin_cases i; exact fc; exact fd) fz w
  let F := exposedFaceBody w
  have rows : (fun i : Fin 2 => F (![C,D] i))=![F C,F D] := by funext i; fin_cases i <;> rfl
  have measureEq (A B X : Body 4) : (area ![A,B] X).choose=actualMixedArea4 A B X :=
    representsArea_unique (euclideanBall_isUnit _) (area ![A,B] X).choose_spec (actualMixedArea4_represents ..)
  refine ⟨U,near,fun g ng outside => ?_⟩
  have h := eq g ng outside
  change (∫ v, g.val v ∂(area ![C,D] Z).choose)/4 =
    (∫ v, g.val v ∂(area (fun i => F (![C,D] i)) (F Z)).choose)/4 at h
  rw [rows,measureEq,measureEq] at h
  linarith only [h]

/-- A nonnegative virtual support with value one at the chosen point,
bounded by one everywhere and vanishing outside the prescribed open set. -/
theorem unit_virtual_cap {n : ℕ} {U : Set (Dir n)} (op : IsOpen U) {w : Dir n} (hw : w ∈ U) :
    ∃ g : supportDifferences n, g.val w=1 ∧ (∀ v, g.val v ∈ Icc 0 1) ∧ ∀ v ∉ U, g.val v=0 := by
  obtain ⟨p,high,off⟩ := point_cap_separates (S := Uᶜ) op.isClosed_compl (not_not.mpr hw)
  let B := euclideanBall n
  let b := ofBody B
  let g := ((dot p w.val-1)⁻¹) • (ofBody (bodyHull B (pointBody p))-b)
  have bval v : b.val v=1 := unitBall_support (euclideanBall_isUnit _) v
  have gv (v) : g.val v=(dot p w.val-1)⁻¹*(max 1 (dot p v.val)-1) := by
    change _*(supportFn (bodyHull B (pointBody p)) v-supportFn B v)=_
    rw [support_hull_body,unitBall_support (euclideanBall_isUnit _),point_support]
  have gw : g.val w=1 := by rw [gv,max_eq_right high.le,inv_mul_cancel₀ (sub_ne_zero.mpr high.ne')]
  have nonneg (v) : 0 ≤ g.val v := by
    rw [gv]
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr high.le)) (sub_nonneg.mpr (le_max_left ..))
  let f := (1/2:ℝ) • (b+g-absVal (b-g))
  have fv (v) : f.val v=min 1 (g.val v) := by
    change (1/2:ℝ)*(b.val v+g.val v-|b.val v-g.val v|)=_
    rw [bval]
    rcases le_total 1 (g.val v) with e|e
    · rw [abs_of_nonpos (sub_nonpos.mpr e),min_eq_left e]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr e),min_eq_right e]; ring
  exact ⟨f,by rw [fv,gw,min_self],fun v => (fv v).symm ▸
    ⟨le_min zero_le_one (nonneg v),min_le_left ..⟩,
    fun v no => by rw [fv,gv,max_eq_left (off v no),sub_self,mul_zero,min_eq_right zero_le_one]⟩

/-- Local agreement on the nonnegative virtual tests identifies an atom of
two finite measures. No absolute continuity or atomicity hypothesis. -/
theorem atom_eq_of_local_virtual_tests {n : ℕ} (μ ν : Measure (Dir n))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (w : Dir n) {U : Set (Dir n)} (near : U ∈ 𝓝 w)
    (same : ∀ g : supportDifferences n, (∀ v, 0 ≤ g.val v) → (∀ v ∉ U, g.val v=0) →
      (∫ v, g.val v ∂μ)=∫ v, g.val v ∂ν) : μ.real {w}=ν.real {w} := by
  classical
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp near
  let r (j : ℕ) := (1:ℝ)/((j:ℝ)+1)
  have pos (j) : 0 < r j := by dsimp [r]; positivity
  choose g gw bounds out using fun j =>
    unit_virtual_cap (op.inter (Metric.isOpen_ball (x := w) (ε := r j))) ⟨mem,Metric.mem_ball_self (pos j)⟩
  let f := ({w} : Set (Dir n)).indicator (1 : Dir n → ℝ)
  have lim (v : Dir n) : Tendsto (fun j => (g j).val v) atTop (𝓝 (f v)) := by
    by_cases eq : v=w
    · subst v; simp only [gw,f,Set.indicator_of_mem (mem_singleton w),Pi.one_apply]
      exact tendsto_const_nhds
    have shrink : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have small := shrink.eventually_lt_const (dist_pos.mpr eq)
    apply tendsto_const_nhds.congr'
    filter_upwards [small] with j hj
    rw [show f v=0 from Set.indicator_of_not_mem (show v ∉ ({w} : Set _) from eq) _]
    exact (out j v (fun h => (not_lt_of_ge hj.le) (Metric.mem_ball.mp h.2))).symm
  have integralLimit (θ : Measure (Dir n)) [IsFiniteMeasure θ] :
      Tendsto (fun j => ∫ v, (g j).val v ∂θ) atTop (𝓝 (θ.real {w})) := by
    rw [←integral_indicator_one (μ := θ) (measurableSet_singleton w)]
    exact tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => (continuous_val (g j)).aestronglyMeasurable) (integrable_const _)
      (fun j => Eventually.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (bounds j v).1]; exact (bounds j v).2)
      (Eventually.of_forall lim)
  apply tendsto_nhds_unique (integralLimit μ)
  exact (integralLimit ν).congr' (Eventually.of_forall fun j => (same (g j)
    (fun v => (bounds j v).1) (fun v h => out j v (fun hv => h (sub hv.1)))).symm)

/-- For any four-dimensional finite hulls, each atomic mass is unchanged
when all three measuring bodies are replaced by their exposed faces. -/
theorem exposed_face_atom4 (C D Z : Body 4) (fc : FiniteHull C) (fd : FiniteHull D)
    (fz : FiniteHull Z) (w : Dir 4) :
    (actualMixedArea4 C D Z).real {w} =
    (actualMixedArea4 (exposedFaceBody w C) (exposedFaceBody w D) (exposedFaceBody w Z)).real {w} := by
  let F := exposedFaceBody w
  letI := (actualMixedArea4_represents C D Z).1
  letI := (actualMixedArea4_represents (F C) (F D) (F Z)).1
  obtain ⟨U,near,localEq⟩ := local_mixed_area_on_faces4 C D Z fc fd fz w
  exact atom_eq_of_local_virtual_tests _ _ w near localEq

end AFEquality
