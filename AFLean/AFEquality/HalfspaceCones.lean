import AFEquality.VertexCriterion4

open Set Filter
open scoped BigOperators Topology
noncomputable section
namespace AFEquality

def halfspaceRegion {n : ℕ} {ι : Type*} (u : ι → Dir n) (h : ι → ℝ) : Set (Point n) :=
  {x | ∀ i, dot (u i).val x ≤ h i}

def normalLinear {n : ℕ} (a : Point n) : Point n →ₗ[ℝ] ℝ :=
  ∑ i : Fin n, a i • LinearMap.proj i

theorem normalLinear_apply {n : ℕ} (a x : Point n) : normalLinear a x = dot a x := by
  simp [normalLinear,dot,LinearMap.sum_apply,smul_eq_mul]

theorem coordinates_of_linear {n : ℕ} (F : Point n →ₗ[ℝ] ℝ) (x : Point n) :
    dot x (fun j => F (Pi.single j 1)) = F x := by
  classical
  have eq : ∑ j : Fin n, x j • (Pi.single j 1 : Point n) = x := by
    ext j; simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
  conv_rhs => rw [←eq]
  simp [dot,map_sum,map_smul,smul_eq_mul]

/-- A direction pointing weakly inside each active half-space is genuinely
feasible for all sufficiently small positive steps. Finiteness is essential. -/
theorem eventually_feasible_direction {n : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Dir n) (h : ι → ℝ) {x d : Point n} (feas : x ∈ halfspaceRegion u h)
    (slope : ∀ i, dot (u i).val x=h i → dot (u i).val d ≤ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), x+t • d ∈ halfspaceRegion u h := by
  apply eventually_all.mpr
  intro i
  have expand (t : ℝ) : dot (u i).val (x+t • d) = dot (u i).val x+t*dot (u i).val d := by
    simp only [←normalLinear_apply,map_add,map_smul,smul_eq_mul]
  rcases (feas i).lt_or_eq with strict|eq
  · have cont : Continuous (fun t : ℝ => dot (u i).val x+t*dot (u i).val d) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have bound : ∀ᶠ t in 𝓝 (0:ℝ), dot (u i).val x+t*dot (u i).val d < h i :=
      (cont.tendsto 0).eventually (gt_mem_nhds (by simpa using strict))
    filter_upwards [bound.filter_mono nhdsWithin_le_nhds] with t ht
    exact (expand t).trans_le ht.le
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
    rw [expand,eq]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (slope i eq))

/-- At a maximizing point with independent incident normals forming a basis,
the coordinates of the objective in that basis are all nonnegative. -/
theorem maximizing_normal_cone {n : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Dir n) (h : ι → ℝ) (x : Point n) (w : Dir n)
    (feas : x ∈ halfspaceRegion u h)
    (best : ∀ y ∈ halfspaceRegion u h, dot w.val y ≤ dot w.val x)
    (b : Basis {i // dot (u i).val x=h i} ℝ (Point n))
    (ray : ∀ i, b i=(u i.val).val) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i • (u i).val = w.val) ∧
      ∀ i, 0 < c i → dot (u i).val x = h i := by
  classical
  let active (i : ι) := dot (u i).val x=h i
  let I := {i // active i}
  let a (i : I) := (b.repr w.val) i
  have nonneg (j : I) : 0 ≤ a j := by
    let F := -(b.coord j)
    let d : Point n := fun i => F (Pi.single i 1)
    have value (z : Point n) : dot z d = F z := coordinates_of_linear F z
    have inward (i) (hit : active i) : dot (u i).val d ≤ 0 := by
      rw [value,←ray ⟨i,hit⟩]
      simp [F,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
      split <;> norm_num
    obtain ⟨t,inside,ht⟩ := ((eventually_feasible_direction u h feas inward).and
      (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
    have le := best _ inside
    have expand : dot w.val (x+t • d)=dot w.val x+t*dot w.val d := by
      simp only [←normalLinear_apply,map_add,map_smul,smul_eq_mul]
    rw [expand,value] at le
    change dot w.val x+t*(-a j) ≤ dot w.val x at le
    exact neg_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith only [le] : t*(-a j) ≤ 0) ht)
  let c (i : ι) : ℝ := if hi : active i then a ⟨i,hi⟩ else 0
  refine ⟨c,fun i => ?_,?_,fun i hi => ?_⟩
  · by_cases hit : active i
    · simpa [c,hit] using nonneg ⟨i,hit⟩
    · simp [c,hit]
  · rw [←Fintype.sum_subtype_add_sum_subtype active (fun i => c i • (u i).val)]
    have used : (∑ i : I, c i.val • (u i.val).val) = w.val := by
      convert b.sum_repr w.val using 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [c,dif_pos i.property,ray,a]
      rfl
    have unused : (∑ i : {i // ¬ active i}, c i.val • (u i.val).val) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [c,i.property]
    rw [used,unused,add_zero]
  · by_cases hit : active i
    · exact hit
    · simp [c,hit] at hi

/-- Derive the covering of all sphere directions from equality between the
vertex-hull and half-space descriptions. No normal-cone covering premise. -/
theorem facet_cover_of_descriptions {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (u : ι → Dir n) (p : κ → Point n) (h : ι → ℝ)
    (description : (fanVertexHull p : Set (Point n)) = halfspaceRegion u h)
    (bases : ∀ v, Basis {i // dot (u i).val (p v)=h i} ℝ (Point n))
    (rays : ∀ v i, bases v i=(u i.val).val) :
    ∀ w, ∃ v c, facetCone u p h v w c := by
  classical
  intro w
  obtain ⟨v,_,maximal⟩ := Finset.exists_max_image Finset.univ (fun v => dot w.val (p v)) Finset.univ_nonempty
  have inside : p v ∈ halfspaceRegion u h := description ▸ subset_convexHull ℝ _ (mem_range_self v)
  have best (y) (hy : y ∈ halfspaceRegion u h) : dot w.val y ≤ dot w.val (p v) := by
    rw [←description] at hy
    apply (normalLinear_apply w.val y).symm.trans_le
    apply convexHull_min (s := range p) (t := {z | normalLinear w.val z ≤ dot w.val (p v)}) _
      (convex_halfSpace_le (normalLinear _).isLinear _) hy
    rintro _ ⟨j,rfl⟩
    exact (normalLinear_apply ..).trans_le (maximal j (Finset.mem_univ _))
  obtain ⟨c,low,sum,on⟩ := maximizing_normal_cone u h (p v) w inside best (bases v) (rays v)
  exact ⟨v,c,low,sum,on⟩

end AFEquality
