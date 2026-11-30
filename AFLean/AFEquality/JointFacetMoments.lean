import AFEquality.PolarizedRay

open Set Filter MeasureTheory
open scoped BigOperators Pointwise Topology NNReal
noncomputable section
namespace AFEquality

private theorem finite_body_sum {n : ℕ} {ι : Type*} (J : Finset ι) (A : ι → Body n)
    (finite : ∀ i,FiniteHull (A i)) : FiniteHull (∑ i ∈ J,A i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using finiteHull_point (0 : Point n)
  | @insert i J hi ih => simpa only [Finset.sum_insert hi] using (finite i).add ih

/-- All the bodies in an arbitrary finite list of tests are represented by
one positive atomic measure. The ambient mixed volume here is already the
unconditional Lebesgue finite difference, and all input polytopes may be flat. -/
theorem joint_polytope_area_moments {m : ℕ} (area : ∀ C : Fin m → Body (m+2), areaFamily C)
    (C : Fin (m+1) → Body (m+3)) (Z : Body (m+3)) (finite : ∀ i,FiniteHull (C i))
    (fz : FiniteHull Z) (J : Finset {X : Body (m+3) // FiniteHull X}) :
    ∃ μ : Measure (Dir (m+3)), IsFiniteMeasure μ ∧ ∀ X ∈ J,
      (∫ u,supportFn X.val u ∂μ)=((m+3:ℕ):ℝ)*mixedQ C X.val Z := by
  classical
  let A : Fin (m+2) → Body (m+3) := Fin.cons Z C
  have fa : ∀ j,FiniteHull (A j) := Fin.cases fz finite
  obtain ⟨_,V,zero,_,_⟩ := coordinate_simplex_in (n := m+2) (U := univ) univ_mem
  let T := fanVertexHull V.vertex
  let S := (∑ j,A j)+∑ X ∈ J,X.val
  obtain ⟨p,hp⟩ := S.nonempty
  let Q := pointBody (-p)
  let W := Q+S+T
  have fs : FiniteHull S := (finite_body_sum Finset.univ A fa).add (finite_body_sum J Subtype.val Subtype.property)
  have fw : FiniteHull W := ((finiteHull_point (-p)).add fs).add ⟨range V.vertex,finite_range _,rfl⟩
  have sub : (T : Set (Point (m+3))) ⊆ W := by
    have qs : (0 : Point (m+3)) ∈ Q+S := ⟨-p,rfl,p,hp,neg_add_cancel p⟩
    exact fun x hx => ⟨0,qs,x,hx,zero_add x⟩
  obtain ⟨d,u,rows,positive,strict⟩ := irredundant_finite_hull W fw (interior_mono sub zero)
  let M (i : Fin d) := bodyDifference (fun j => facetChartHom (u i) (A j)) realVolume
  have posM (i) : 0≤M i := by
    have nonneg := anchored_top_nonnegative area (fun j => facetChartHom (u i) (A j)) 0
    simpa only [zero_add,M] using nonneg
  let w (i : Fin d) : ℝ≥0 := ⟨M i/((m+2).factorial:ℝ),div_nonneg (posM i) (by positivity)⟩
  refine ⟨∑ i,w i • Measure.dirac (u i),inferInstance,?_⟩
  intro D hd
  let X := D.val
  let F (e : ℝ) := bodyDifference A (fun B => realVolume (e • W+B+X)-realVolume (e • W+B))
  have cont : Continuous F := by
    unfold F bodyDifference
    apply continuous_finset_sum
    intro s _
    apply continuous_const.mul
    exact ((realVolume_continuous _).comp (((body_dilation_continuous W).add continuous_const).add continuous_const)).sub
      ((realVolume_continuous _).comp ((body_dilation_continuous W).add continuous_const))
  have cover (e : ℝ) (he : 0<e) (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) (I : Finset (Fin (m+2))) :
      ∃ (R : Body (m+3)) (k : ℝ),0<k ∧ (e • W+((∑ j ∈ I,A j)+s • X))+R=k • W := by
    let tail := ∑ Y ∈ J.erase D, Y.val
    let rest := ∑ j ∈ Iᶜ,A j
    have all := Finset.sum_add_sum_compl I A
    have split : X+tail=∑ Y ∈ J,Y.val := Finset.add_sum_erase J _ hd
    have dil : s • X+(1-s) • X=X := by
      rw [←positive_scalars_add_body X _ _ hs.1 (sub_nonneg.mpr hs.2.le),
        add_sub_cancel s 1,one_smul]
    refine ⟨rest+(1-s) • X+tail+Q+T,e+1,by positivity,?_⟩
    rw [positive_scalars_add_body W _ _ he.le zero_le_one,one_smul,add_assoc]
    apply congrArg (fun B => e • W+B)
    calc
      _ = Q+(((∑ j ∈ I,A j)+rest)+((s • X+(1-s) • X)+tail))+T := by simp only [add_comm,add_left_comm,add_assoc]
      _ = W := by rw [dil,split,show (∑ j ∈ I,A j)+rest=∑ j,A j from all]
  let v := ∑ i,supportFn X (u i)*M i
  have all (e : ℝ) (he : 0<e) : F e=v :=
    mixed_increment_on_shared_rows area W X A u rows positive strict he (cover e he)
  have lim : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0)) := cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have exact0 : F 0=v := tendsto_nhds_unique lim (tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with e he using (all e he).symm))
  have zeroW : (0:ℝ) • W=0 := SetLike.ext' (Set.zero_smul_set W.nonempty)
  have raw : F 0=((m+3).factorial:ℝ)*mixedQ C X Z := by
    dsimp only [F]; rw [zeroW]; simp only [zero_add]
    rw [←bodyDifference_cons,top_difference_mixedQ]
  have count := raw.symm.trans exact0
  have int (i) : Integrable (supportFn X) (w i • Measure.dirac (u i)) :=
    sphere_integrable _ (supportFn_continuous X)
  change (∫ z,supportFn X z ∂(∑ i,w i • Measure.dirac (u i)))=_
  rw [integral_finset_sum_measure (fun i _ => int i)]
  have atom (i) : (∫ z,supportFn X z ∂(w i • Measure.dirac (u i)))=
      (supportFn X (u i)*M i)/((m+2).factorial:ℝ) := by
    change (∫ z,supportFn X z ∂((w i : ENNReal) • Measure.dirac (u i)))=_
    rw [integral_smul_measure,integral_dirac]
    change M i/_*supportFn X (u i)=_; ring
  simp_rw [atom,←Finset.sum_div]
  change v/((m+2).factorial:ℝ)=((m+3:ℕ):ℝ)*mixedQ C X Z
  rw [←count,Nat.factorial_succ (m+2),Nat.cast_mul]
  field_simp
  ring

end AFEquality
