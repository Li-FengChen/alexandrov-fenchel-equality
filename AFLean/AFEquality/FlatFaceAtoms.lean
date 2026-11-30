import AFEquality.ExposedLocality

open MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

private def onLevel {n : ℕ} (w : Dir n) (K : Body n) : Prop :=
  ∃ c : ℝ, ∀ x ∈ K, normalLinear w.val x=c

private theorem onLevel.add {n : ℕ} {w : Dir n} {K L : Body n} (a : onLevel w K) (b : onLevel w L) :
    onLevel w (K+L) := by
  obtain ⟨c,h⟩ := a
  obtain ⟨d,k⟩ := b
  exact ⟨c+d,fun _ ⟨x,hx,y,hy,e⟩ => e ▸ (map_add ..).trans (congrArg₂ (·+·) (h x hx) (k y hy))⟩

private theorem onLevel.volume_zero {n : ℕ} {w : Dir n} {K : Body n} (level : onLevel w K) :
    realVolume K=0 := by
  obtain ⟨c,h⟩ := level
  obtain ⟨p,hp⟩ := K.nonempty
  let l := normalLinear w.val
  let H := AffineSubspace.mk' p (LinearMap.ker l)
  have sub : (K : Set (Point n)) ⊆ H := by
    intro x hx
    change l (x-p)=0
    rw [map_sub,h x hx,h p hp,sub_self]
  have proper : H ≠ ⊤ := by
    intro eq
    have mem : w.val+p ∈ H := eq ▸ AffineSubspace.mem_top ..
    change l (w.val+p-p)=0 at mem
    rw [add_sub_cancel_right,normalLinear_apply,w.property] at mem
    exact one_ne_zero mem
  change (volume (K : Set (Point n))).toReal=0
  rw [measure_mono_null sub (Measure.addHaar_affineSubspace _ _ proper),ENNReal.toReal_zero]

private theorem mixed_zero_on_parallel_levels {m : ℕ} {w : Dir (m+2)}
    {C : Fin m → Body (m+2)} {X Y : Body (m+2)} (c : ∀ i, onLevel w (C i))
    (x : onLevel w X) (y : onLevel w Y) : mixedQ C X Y=0 := by
  classical
  have summ (s : Finset (Fin m)) : onLevel w (∑ i ∈ s,C i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨0,fun p hp => (show p=(0 : Point (m+2)) from hp) ▸ map_zero _⟩
    | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (c i).add ih
  unfold mixedQ
  apply div_eq_zero_iff.mpr; left
  apply Finset.sum_eq_zero
  intro s _
  simp only [((summ s).add (x.add y)).volume_zero,((summ s).add x).volume_zero,
    ((summ s).add y).volume_zero,(summ s).volume_zero,sub_zero,add_zero,mul_zero]

/-- The segment joining the origin to x. -/
def normalSegment {n : ℕ} (x : Point n) : Body n := bodyHull (pointBody 0) (pointBody x)

private theorem normal_segment_support {n : ℕ} (x : Point n) (v : Dir n) :
    supportFn (normalSegment x) v=max 0 (dot x v.val) := by
  rw [normalSegment,support_hull_body,point_support,point_support]
  simp [dot]

private theorem tangent_segment {n : ℕ} {w : Dir n} {x : Point n}
    (orth : normalLinear w.val x=0) : onLevel w (normalSegment x) := by
  let l := normalLinear w.val
  have inc : (normalSegment x : Set (Point n)) ⊆ {z | l z=0} := by
    apply closure_minimal _ (isClosed_eq l.continuous_of_finiteDimensional continuous_const)
    apply convexHull_min _ (convex_hyperplane l.isLinear 0)
    rintro z (hz|hz)
    · rw [show z=0 from hz]; exact map_zero _
    · exact (show z=x from hz) ▸ orth
  exact ⟨0,fun z hz => inc hz⟩

private theorem measure_on_two_normals {m : ℕ} (w : Dir (m+2)) (C : Fin m → Body (m+2))
    (Z : Body (m+2)) (μ : Measure (Dir (m+2))) (rep : representsArea C Z μ)
    (c : ∀ i, onLevel w (C i)) (z : onLevel w Z) {v : Dir (m+2)} (hv : v ∈ measureSupport μ) :
    v=w ∨ v.val= -w.val := by
  letI := rep.1
  have tangent (x : Point (m+2)) (orth : normalLinear w.val x=0) : dot x v.val ≤ 0 := by
    let f := supportFn (normalSegment x)
    have nonneg u : 0 ≤ f u := by
      change 0 ≤ supportFn (normalSegment x) u
      rw [normal_segment_support]; exact le_max_left .. 
    have iz := rep.2 (normalSegment x)
    rw [mixed_zero_on_parallel_levels c (tangent_segment orth) z,mul_zero] at iz
    have atv := zeroOnSupport μ f (supportFn_continuous _) (sphere_integrable _ (supportFn_continuous _).abs)
      (by simpa only [abs_of_nonneg (nonneg _)] using iz) v hv
    change supportFn (normalSegment x) v=0 at atv
    rw [normal_segment_support] at atv
    exact (le_max_right _ _).trans atv.le
  let a := normalLinear w.val v.val
  let x := v.val-a • w.val
  have orth : normalLinear w.val x=0 := by
    change normalLinear w.val (v.val-a • w.val)=0
    rw [map_sub,map_smul,normalLinear_apply w.val w.val,w.property,smul_eq_mul,mul_one]
    exact sub_self _
  have le := tangent x orth
  have self : dot x x ≤ 0 := by
    rw [←normalLinear_apply x x]
    change normalLinear x (v.val-a • w.val) ≤ 0
    have zt : normalLinear x w.val=0 := by
      simpa only [normalLinear_apply,dot,mul_comm] using orth
    rw [map_sub,map_smul,zt,smul_zero,sub_zero,normalLinear_apply]
    exact le
  have zero : x=0 := by
    funext i
    have k : x i*x i ≤ dot x x := Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    change x i=0
    nlinarith only [self,k,sq_nonneg (x i)]
  have par : v.val=a • w.val := sub_eq_zero.mp zero
  have unit := v.property
  rw [par] at unit
  have sq : a*a=1 := by
    calc
      a*a = a*a*dot w.val w.val := by rw [w.property,mul_one]
      _ = dot (a • w.val) (a • w.val) := by
        simp only [dot,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 1 := unit
  rcases mul_self_eq_one_iff.mp sq with e|e
  · exact Or.inl (Subtype.ext (by simpa [e] using par))
  · exact Or.inr (by simpa [e] using par)

theorem realVolume_zero_of_level {n : ℕ} {w : Dir n} {K : Body n}
    (level : ∃ b : ℝ, ∀ x ∈ K, dot w.val x=b) : realVolume K=0 := by
  apply onLevel.volume_zero (w := w)
  simpa only [onLevel,normalLinear_apply] using level

theorem face_measure_two_normals {m : ℕ} (C : Fin m → Body (m+2)) (Z : Body (m+2)) (w : Dir (m+2))
    (μ : Measure (Dir (m+2)))
    (rep : representsArea (fun i => exposedFaceBody w (C i)) (exposedFaceBody w Z) μ)
    {v : Dir (m+2)} (hv : v ∈ measureSupport μ) : v=w ∨ v.val= -w.val := by
  have level (P : Body (m+2)) : onLevel w (exposedFaceBody w P) := by
    refine ⟨supportFn P w,fun x hx => ?_⟩
    rw [normalLinear_apply]; exact ((mem_exposedFaceBody ..).mp hx).2
  exact measure_on_two_normals w _ _ μ rep (fun i => level (C i)) (level Z) hv

/-- The atom of any represented tuple lying in parallel hyperplanes is its
mixed volume against the unit normal segment, multiplied by the dimension. -/
theorem parallel_face_atom {m : ℕ} (w : Dir (m+2)) (C : Fin m → Body (m+2)) (Z : Body (m+2))
    (μ : Measure (Dir (m+2))) (rep : representsArea C Z μ)
    (c : ∀ i, ∃ b : ℝ, ∀ x ∈ C i, dot w.val x=b) (z : ∃ b : ℝ, ∀ x ∈ Z, dot w.val x=b) :
    μ.real {w}=((m+2:ℕ):ℝ)*mixedQ C (normalSegment w.val) Z := by
  letI := rep.1
  have cl (i) : onLevel w (C i) := by simpa only [onLevel,normalLinear_apply] using c i
  have zl : onLevel w Z := by simpa only [onLevel,normalLinear_apply] using z
  rw [←rep.2,←integral_indicator_one (μ := μ) (measurableSet_singleton w)]
  apply integral_congr_ae
  filter_upwards [ae_on_support μ] with v hv
  rw [normal_segment_support]
  by_cases eq : v=w
  · subst v; simp [w.property]
  · have neg := (measure_on_two_normals w C Z μ rep cl zl hv).resolve_left eq
    rw [Set.indicator_of_not_mem (show v ∉ ({w}:Set _) from eq),neg]
    have e : dot w.val (-w.val)= -1 := by
      rw [←normalLinear_apply]
      rw [map_neg,normalLinear_apply,w.property]
    rw [e]; norm_num

/-- An unconditional formula for each atom of a four-dimensional polytope
tuple, expressed using the original four-dimensional volume polarization. -/
theorem polytope_atom_normal_segment4 (C D Z : Body 4) (fc : FiniteHull C) (fd : FiniteHull D)
    (fz : FiniteHull Z) (w : Dir 4) :
    (actualMixedArea4 C D Z).real {w} =
      4*mixedQ (m := 2) ![exposedFaceBody w C,exposedFaceBody w D]
        (normalSegment w.val) (exposedFaceBody w Z) := by
  rw [exposed_face_atom4 C D Z fc fd fz w]
  let F := exposedFaceBody w
  have level (P : Body 4) : ∃ b : ℝ, ∀ x ∈ F P, dot w.val x=b :=
    ⟨_,fun _ hx => ((mem_exposedFaceBody ..).mp hx).2⟩
  exact parallel_face_atom (m := 2) w ![F C,F D] (F Z) _ (actualMixedArea4_represents ..)
    (fun i => by fin_cases i; exact level C; exact level D) (level Z)

end AFEquality
