import AFEquality.NormalPrism

open Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

private theorem local_integrals {m : ℕ} (area : ∀ A : Fin m → Body (m+2), areaFamily A)
    (C : Fin m → Body (m+2)) (Z : Body (m+2)) (fc : ∀ i, FiniteHull (C i)) (fz : FiniteHull Z)
    (w : Dir (m+2)) :
    ∃ U ∈ 𝓝 w, ∀ g : supportDifferences (m+2), (∀ v, 0 ≤ g.val v) → (∀ v ∉ U, g.val v=0) →
      (∫ v, g.val v ∂(area C Z).choose)=
      ∫ v, g.val v ∂(area (fun i => exposedFaceBody w (C i)) (exposedFaceBody w Z)).choose := by
  obtain ⟨U,h,loc⟩ := local_moment_on_exposed_faces area C Z fc fz w
  refine ⟨U,h,fun g pos off => ?_⟩
  have eq := loc g pos off
  change _ / ((m+2:ℕ):ℝ) = _ / ((m+2:ℕ):ℝ) at eq
  exact (div_left_inj' (show ((m+2:ℕ):ℝ) ≠ 0 by positivity)).mp eq

/-- In any dimension where the mixed area measures have been constructed,
a support direction of a finite polytope tuple has strictly positive mass. -/
theorem polytope_support_atom_ne_zero {m : ℕ} (area : ∀ A : Fin m → Body (m+2), areaFamily A)
    (C : Fin m → Body (m+2)) (Z : Body (m+2)) (fc : ∀ i, FiniteHull (C i)) (fz : FiniteHull Z)
    (w : Dir (m+2)) (hw : w ∈ measureSupport (area C Z).choose) :
    (area C Z).choose.real {w} ≠ 0 := by
  let μ := (area C Z).choose
  let F := exposedFaceBody w
  let ν := (area (fun i => F (C i)) (F Z)).choose
  let rep := (area (fun i => F (C i)) (F Z)).choose_spec
  letI : IsFiniteMeasure μ := (area C Z).choose_spec.1
  letI : IsFiniteMeasure ν := rep.1
  obtain ⟨U,near,same⟩ := local_integrals area C Z fc fz w
  have atomic := atom_eq_of_local_virtual_tests μ ν w near same
  intro zero
  have atom : ν {w}=0 := (measureReal_eq_zero_iff (measure_ne_top ν {w})).mp (atomic.symm.trans zero)
  have ae : ∀ᵐ v ∂ν, v ≠ w := by rw [ae_iff]; simpa using atom
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp near
  let O := {v : Dir (m+2) | 0 < dot w.val v.val}
  have openO : IsOpen O := isOpen_lt continuous_const ((dot_continuous w.val).comp continuous_subtype_val)
  have inO : w ∈ O := by change 0 < dot w.val w.val; rw [w.property]; exact zero_lt_one
  obtain ⟨g,gw,bounds,out⟩ := unit_virtual_cap (op.inter openO) ⟨mem,inO⟩
  have equal := same g (fun v => (bounds v).1) (fun v hv => out v (fun h => hv (sub h.1)))
  have νzero : (∫ v, g.val v ∂ν)=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_on_support ν,ae] with v hv ne
    have minus := (face_measure_two_normals C Z w ν rep hv).resolve_left ne
    apply out v
    intro hit
    have pos : 0 < dot w.val v.val := hit.2
    rw [minus,←normalLinear_apply,map_neg,normalLinear_apply,w.property] at pos
    linarith
  have μzero : (∫ v, g.val v ∂μ)=0 := equal.trans νzero
  have absVal' (v) : |g.val v|=g.val v := abs_of_nonneg (bounds v).1
  have kill := zeroOnSupport μ g.val (continuous_val g) (sphere_integrable _ (continuous_val g).abs)
    (by simpa only [absVal'] using μzero) w hw
  exact one_ne_zero (gw.symm.trans kill)

theorem polytope_mixed_face_atom {m : ℕ} (area : ∀ A : Fin (m+1) → Body (m+3), areaFamily A)
    (H : Fin m → Body (m+3)) (Y Z : Body (m+3)) (fh : ∀ i, FiniteHull (H i))
    (fy : FiniteHull Y) (fz : FiniteHull Z) (w : Dir (m+3)) :
    (area (Fin.cons Z H) Y).choose.real {w} =
      mixedQ (fun j => chartBody (euclideanFacetFrame w).projection (exposedFaceBody w (H j)))
        (chartBody (euclideanFacetFrame w).projection (exposedFaceBody w Y))
        (chartBody (euclideanFacetFrame w).projection (exposedFaceBody w Z)) := by
  let C := Fin.cons (α := fun _ : Fin (m+1) => Body (m+3)) Z H
  let F := exposedFaceBody w
  let μ := (area C Y).choose
  let ν := (area (fun i => F (C i)) (F Y)).choose
  letI : IsFiniteMeasure μ := (area C Y).choose_spec.1
  letI : IsFiniteMeasure ν := (area _ _).choose_spec.1
  have finite : ∀ i, FiniteHull (C i) := Fin.cases fz fh
  obtain ⟨U,near,same⟩ := local_integrals area C Y finite fy w
  have top := atom_eq_of_local_virtual_tests μ ν w near same
  have levels (A : Body (m+3)) : ∃ b : ℝ, ∀ x ∈ F A, dot w.val x=b :=
    ⟨_,fun _ hx => ((mem_exposedFaceBody ..).mp hx).2⟩
  have flat := parallel_face_atom w (fun i => F (C i)) (F Y) ν (area _ _).choose_spec
    (fun i => levels (C i)) (levels Y)
  have rows : (fun i => F (C i))=Fin.cons (α := fun _ : Fin (m+1) => Body (m+3)) (F Z) (fun i => F (H i)) :=
    funext (Fin.cases rfl (fun _ => rfl))
  rw [rows,mixedQ_swap_first_reference] at flat
  change μ.real {w}=_
  rw [top,flat,mixed_normal_prism w _ _ _ (fun i => levels (H i)) (levels Z) (levels Y)]
  exact mixedQ_comm .. 

private theorem interior_of_nonzero_polarization {m : ℕ} (C : Fin m → Body (m+2))
    (Y Z : Body (m+2)) (nonzero : mixedQ C Y Z ≠ 0) :
    (interior (((∑ i,C i)+(Y+Z)) : Set (Point (m+2)))).Nonempty := by
  classical
  by_contra empty
  let T := (∑ i,C i)+(Y+Z)
  have none : interior (T : Set (Point (m+2)))=∅ := not_nonempty_iff_eq_empty.mp empty
  have zero : realVolume T=0 := by
    have null := T.convex.addHaar_frontier (volume : Measure (Point (m+2)))
    rw [frontier,T.isCompact.isClosed.closure_eq,none,Set.diff_empty] at null
    exact congrArg ENNReal.toReal null |>.trans ENNReal.toReal_zero
  apply nonzero
  unfold mixedQ
  apply div_eq_zero_iff.mpr; left
  apply Finset.sum_eq_zero
  intro s _
  let U := ∑ i ∈ s,C i
  let R := ∑ i ∈ Finset.univ \ s,C i
  have add : R+U=∑ i,C i := Finset.sum_sdiff (Finset.subset_univ _) 
  have both : realVolume (U+(Y+Z))=0 := realVolume_zero_of_null_sum _ R (by
    rw [show (U+(Y+Z))+R=(R+U)+(Y+Z) by simp only [add_assoc,add_left_comm,add_comm],add]; exact zero)
  have y : realVolume (U+Y)=0 := realVolume_zero_of_null_sum _ Z (by simpa only [add_assoc] using both)
  have z : realVolume (U+Z)=0 := realVolume_zero_of_null_sum _ Y (by
    rw [show (U+Z)+Y=U+(Y+Z) by simp only [add_assoc,add_left_comm,add_comm]]; exact both)
  have u : realVolume U=0 := realVolume_zero_of_null_sum _ _ both
  change _ * (realVolume (U+(Y+Z))-realVolume (U+Y)-realVolume (U+Z)+realVolume U)=0
  simp [both,y,z,u]

/-- The ordinary mixed-volume face formula follows solely from positive
area representation in the ambient dimension. No AF inequality is used. -/
theorem polytopeFaceSum_of_ambient_area {m : ℕ}
    (area : ∀ G : Fin (m+1) → Body (m+3), areaFamily G) : PolytopeFaceSum m := by
  intro H X Y Z fh fy fz d u inj cover
  let C := Fin.cons (α := fun _ : Fin (m+1) => Body (m+3)) Z H
  let μ := (area C Y).choose
  letI : IsFiniteMeasure μ := (area C Y).choose_spec.1
  let F (w : Dir (m+3)) (A : Body (m+3)) := chartBody (euclideanFacetFrame w).projection (exposedFaceBody w A)
  have finite : ∀ i, FiniteHull (C i) := Fin.cases fz fh
  have atom (w) : μ.real {w}=mixedQ (fun i => F w (H i)) (F w Y) (F w Z) :=
    polytope_mixed_face_atom area H Y Z fh fy fz w
  have sumFace (w : Dir (m+3)) : F w (∑ i,H i) = ∑ i,F w (H i) := by
    have sf (s : Finset (Fin m)) : exposedFaceBody w (∑ i ∈ s,H i) =
        ∑ i ∈ s, exposedFaceBody w (H i) := by
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        ext x
        change x ∈ exposedFaceBody w 0 ↔ x ∈ (0 : Body (m+3))
        rw [mem_exposedFaceBody]
        refine and_iff_left_of_imp (fun hx => ?_)
        have hzero : x=0 := hx
        subst x
        change dot w.val 0=supportFn (pointBody 0) w
        rw [point_support]
        simp [dot]
      | @insert i s fresh ih => rw [Finset.sum_insert fresh,Finset.sum_insert fresh,face_add,ih]
    exact (congrArg (chartBody (euclideanFacetFrame w).projection) (sf Finset.univ)).trans (chart_subsum ..)
  have carried : measureSupport μ ⊆ range u := by
    intro w hw
    apply cover w
    have mass := polytope_support_atom_ne_zero area C Y finite fy w hw
    change μ.real {w} ≠ 0 at mass
    rw [atom] at mass
    have full := interior_of_nonzero_polarization _ _ _ mass
    change (interior ((F w ((∑ i,H i)+(Y+Z))) : Set (Point (m+2)))).Nonempty
    have plus (A B) : F w (A+B)=F w A+F w B := by simp only [F,face_add,chart_add]
    rwa [plus,plus,sumFace]
  have total := (area C Y).choose_spec.2 X
  change (∫ v, supportFn X v ∂μ)=((m+3:ℕ):ℝ)*mixedQ C X Y at total
  rw [integral_eq_sum_on_finite_support μ u inj carried] at total
  have scale : ((m+3:ℕ):ℝ) ≠ 0 := by positivity
  calc
    _ = (∑ i, supportFn X (u i)*μ.real {u i})/((m+3:ℕ):ℝ) := by
      apply (eq_div_iff scale).mpr; rw [total,mul_comm]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [atom,Nat.cast_add,Nat.cast_ofNat]
      ring

theorem polytopeFaceSum_three_unconditional : PolytopeFaceSum 0 :=
  polytopeFaceSum_of_ambient_area spatial_area_unconditional

end AFEquality
