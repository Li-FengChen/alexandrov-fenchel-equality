import AFEquality.FourDimensionalFacetAtoms

open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
namespace AFEquality
open supportDifferences

private theorem atom_nonzero_of_support (C D Z : Body 4) (fc : FiniteHull C) (fd : FiniteHull D)
    (fz : FiniteHull Z) (w : Dir 4) (hw : w ∈ measureSupport (actualMixedArea4 C D Z)) :
    (actualMixedArea4 C D Z).real {w} ≠ 0 := by
  let μ := actualMixedArea4 C D Z
  let F := exposedFaceBody w
  let ν := actualMixedArea4 (F C) (F D) (F Z)
  letI : IsFiniteMeasure μ := (actualMixedArea4_represents C D Z).1
  letI : IsFiniteMeasure ν := (actualMixedArea4_represents (F C) (F D) (F Z)).1
  intro zero
  have atom : ν {w}=0 := (measureReal_eq_zero_iff (measure_ne_top ν {w})).mp ((exposed_face_atom4 C D Z fc fd fz w).symm.trans zero)
  have ae : ∀ᵐ v ∂ν, v ≠ w := by
    rw [ae_iff]; simpa using atom
  obtain ⟨U,near,same⟩ := local_mixed_area_on_faces4 C D Z fc fd fz w
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp near
  let O := {v : Dir 4 | 0 < dot w.val v.val}
  have openO : IsOpen O := isOpen_lt continuous_const ((dot_continuous w.val).comp continuous_subtype_val)
  have inO : w ∈ O := by change 0 < dot w.val w.val; rw [w.property]; exact zero_lt_one
  obtain ⟨g,gw,bounds,out⟩ := unit_virtual_cap (op.inter openO) ⟨mem,inO⟩
  have equal := same g (fun v => (bounds v).1) (fun v hv => out v (fun h => hv (sub h.1)))
  have νzero : (∫ v, g.val v ∂ν)=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_on_support ν,ae] with v hv ne
    have rep : representsArea (m := 2) (fun i => F (![C,D] i)) (F Z) ν := by
      have rows : (fun i : Fin 2 => F (![C,D] i))=![F C,F D] := by funext i; fin_cases i <;> rfl
      rw [rows]; exact actualMixedArea4_represents ..
    have minus := (face_measure_two_normals (m := 2) ![C,D] Z w ν rep hv).resolve_left ne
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

theorem realVolume_zero_of_null_sum {n : ℕ} (A B : Body n) (zero : realVolume (A+B)=0) : realVolume A=0 := by
  obtain ⟨p,hp⟩ := B.nonempty
  have sub : (pointBody p+A : Set (Point n)) ⊆ A+B := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change x=p at hx
    exact ⟨y,hy,x,hx ▸ hp,add_comm ..⟩
  have le := measureReal_mono (μ := (volume : Measure (Point n))) sub (A+B).isCompact.measure_ne_top
  change realVolume (pointBody p+A) ≤ realVolume (A+B) at le
  rw [translate_volume,zero] at le
  exact le.antisymm ENNReal.toReal_nonneg

private theorem interior_of_nonzero_mixed3 (D Y Z : Body 3)
    (nonzero : mixedQ (m := 1) (fun _ => D) Y Z ≠ 0) :
    (interior ((D+(Y+Z)) : Set (Point 3))).Nonempty := by
  by_contra empty
  let T := D+(Y+Z)
  have none : interior (T : Set (Point 3))=∅ := not_nonempty_iff_eq_empty.mp empty
  have zero : realVolume T=0 := by
    have null := T.convex.addHaar_frontier (volume : Measure (Point 3))
    rw [frontier,T.isCompact.isClosed.closure_eq,none,Set.diff_empty] at null
    change (volume (T : Set (Point 3))).toReal=0; simp [null]
  have yz : realVolume (Y+Z)=0 := realVolume_zero_of_null_sum _ D (by simpa only [add_comm (Y+Z) D] using zero)
  have dy : realVolume (D+Y)=0 := realVolume_zero_of_null_sum _ Z (by simpa only [add_assoc] using zero)
  have dz : realVolume (D+Z)=0 := realVolume_zero_of_null_sum _ Y (by simpa only [add_assoc,add_left_comm,add_comm] using
    (show realVolume (D+(Y+Z))=0 from zero))
  have d := realVolume_zero_of_null_sum D _ zero
  have y := realVolume_zero_of_null_sum Y _ yz
  have z := realVolume_zero_of_null_sum Z Y (by simpa only [add_comm Z Y] using yz)
  have origin : realVolume (0 : Body 3)=0 := by change (volume ({0}:Set (Point 3))).toReal=0; simp
  apply nonzero
  unfold mixedQ
  rw [show (Finset.univ : Finset (Fin 1)).powerset={∅,{0}} by decide]
  rw [Finset.sum_insert (by decide : (∅ : Finset (Fin 1)) ∉ ({ {0} } : Finset (Finset (Fin 1)))),Finset.sum_singleton]
  simp only [Finset.sum_empty,Finset.sum_singleton,zero_add,origin,y,z,d,yz,dy,dz,
    show realVolume (D+(Y+Z))=0 from zero,sub_zero,add_zero,mul_zero,zero_div]

theorem integral_eq_sum_on_finite_support {n d : ℕ} (μ : Measure (Dir n)) [IsFiniteMeasure μ]
    (u : Fin d → Dir n) (inj : Function.Injective u) (cover : measureSupport μ ⊆ range u)
    (f : Dir n → ℝ) : (∫ x, f x ∂μ)=∑ i, f (u i)*μ.real {u i} := by
  classical
  let g (i : Fin d) := ({u i}:Set (Dir n)).indicator (fun _ => f (u i))
  have integr (i) : Integrable (g i) μ := (integrable_const _).indicator (measurableSet_singleton _)
  calc
    _ = ∫ x, ∑ i, g i x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_on_support μ] with x hx
      obtain ⟨j,rfl⟩ := cover hx
      rw [Finset.sum_eq_single j]
      · simp [g]
      · intro i _ ne; exact Set.indicator_of_not_mem (fun e => ne (inj (show u j=u i from e).symm)) _
      · simp
    _ = _ := by
      rw [integral_finset_sum _ (fun i _ => integr i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [show (∫ x, g i x ∂μ)=μ.real {u i} • f (u i) from integral_indicator_const _ (measurableSet_singleton _)]
      exact mul_comm .. 

/-- The original four-dimensional facet-formula input, including arbitrary
test bodies X, arbitrary finite generating sets and extra listed normals. -/
theorem polytopeFaceSum_four_unconditional : PolytopeFaceSum 1 := by
  intro H X Y Z hH fy fz d u inj cover
  let D := H 0
  let μ := actualMixedArea4 Z D Y
  letI : IsFiniteMeasure μ := (actualMixedArea4_represents Z D Y).1
  let F (w : Dir 4) (A : Body 4) := chartBody (euclideanFacetFrame w).projection (exposedFaceBody w A)
  have refs : Fin.cons (α := fun _ : Fin 2 => Body 4) Z H=![Z,D] := by funext i; fin_cases i <;> rfl
  have atom (w) : μ.real {w}=mixedQ (m := 1) (fun _ => F w D) (F w Y) (F w Z) :=
    polytope_atom_is_mixed_face_volume4 Z D Y fz (hH 0) fy w
  have carried : measureSupport μ ⊆ range u := by
    intro w hw
    apply cover w
    have nonzero := atom_nonzero_of_support Z D Y fz (hH 0) fy w hw
    rw [←show μ.real {w}=(actualMixedArea4 Z D Y).real {w} from rfl,atom] at nonzero
    have full := interior_of_nonzero_mixed3 (F w D) (F w Y) (F w Z) nonzero
    have row : (∑ j,H j)=D := by simp [D,Fin.sum_univ_one]
    simpa only [row,face_add,chart_add,F] using full
  have total := (actualMixedArea4_represents Z D Y).2 X
  change (∫ v, supportFn X v ∂μ)=4*mixedQ (m := 2) ![Z,D] X Y at total
  rw [integral_eq_sum_on_finite_support μ u inj carried] at total
  rw [refs]
  have row (i) : (fun j => F (u i) (H j))=(fun _ : Fin 1 => F (u i) D) := by
    funext j; exact Subsingleton.elim j 0 ▸ rfl
  simp only [Nat.cast_one]
  change mixedQ (m := 2) ![Z,D] X Y=∑ i, supportFn X (u i)*
    (mixedQ (fun j => F (u i) (H j)) (F (u i) Y) (F (u i) Z)/(1+3:ℝ))
  simp_rw [row,←atom]
  norm_num
  calc
    _ = (∑ i, supportFn X (u i)*μ.real {u i})/4 := by linarith only [total]
    _ = _ := by rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun _ _ => by ring)

end AFEquality
