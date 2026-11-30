import AFEquality.SmoothDensity4

open Set Filter Metric Matrix
open scoped Topology Pointwise NNReal
noncomputable section
namespace AFEquality

private abbrev B := euclideanBall 4

/-- The Hausdorff metric on Body uses coordinate sup norm. In four dimensions
a Euclidean ball of radius 2d contains the coordinate sup-norm d-ball. -/
private theorem contains_by_distance (K A : Body 4) {r : ℝ} (hr : 0 < r) (hd : 2*dist K A ≤ r) :
    (K : Set (Point 4)) ⊆ parallelBody A r := by
  intro x hx
  obtain ⟨y,hy,distxy⟩ := exists_close_point K A hx
  let z := x-y
  have nn : ‖z‖ ≤ dist K A := by simpa [z,dist_eq_norm] using distxy
  have co (i : Fin 4) : |z i| ≤ dist K A := (show |z i| ≤ ‖z‖ from norm_le_pi_norm z i).trans nn
  have q (i : Fin 4) : (z i)^2 ≤ (dist K A)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (z i)) dist_nonneg).mpr (co i)
  have sz : dot z z ≤ r^2 := by
    simp only [dot,Fin.sum_univ_four,←sq]
    have bd : (2*dist K A)^2 ≤ r^2 := (sq_le_sq₀ (by positivity) hr.le).mpr hd
    linarith only [bd,q 0,q 1,q 2,q 3]
  have mem : r⁻¹ • z ∈ B := by
    apply (euclideanBall_isUnit 4 _).mpr
    have e : dot (r⁻¹ • z) (r⁻¹ • z) = (r^2)⁻¹ * dot z z := by
      simp only [dot,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [← inv_pow]
      ring
    rw [e,inv_mul_le_iff₀ (sq_pos_of_pos hr)]
    simpa using sz
  refine ⟨y,hy,z,?_,by dsimp [z]; abel⟩
  exact ⟨_,mem,smul_inv_smul₀ hr.ne' z⟩

/-- A sequence of outer approximations with C-infinity homogeneous supports
off the origin and positive curvature. Both inclusions hold at every index. -/
theorem outer_approximation4 (K : Body 4) :
    ∃ (T : ℕ → C2Body4) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun j => (T j).val) atTop (𝓝 K) ∧
      ∀ j, 0 < ε j ∧ (K : Set (Point 4)) ⊆ (T j).val ∧
        ((T j).val : Set (Point 4)) ⊆ parallelBody K (ε j) ∧
        smoothSupport4 (T j).val ∧ ∀ u, ((T j).H u).PosDef := by
  obtain ⟨A,lim⟩ := exists_all_orders_hausdorff4 K
  let r := fun j : ℕ => 2*dist (A j).val.val K + 1/((j:ℝ)+1)
  have pos (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have close (j : ℕ) : 2*dist (A j).val.val K ≤ r j := by
    dsimp [r]
    exact le_add_of_nonneg_right (by positivity)
  have limr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (((tendsto_const_nhds (x := (2:ℝ))).mul
      (lim.dist (tendsto_const_nhds (x := K)))).add tendsto_one_div_add_atTop_nhds_zero_nat)
  let T := fun j => (⟨parallelBody (A j).val.val (r j),
    parallel_smooth _ (pos j).le (A j).val.smooth⟩ : C2Body4)
  have addlim := lim.add ((tendsto_parallel_zero (0:Body 4)).comp limr)
  have limT : Tendsto (fun j => (T j).val) atTop (𝓝 K) := by
    simpa [T,parallelBody,Function.comp_def] using addlim
  refine ⟨T,fun j => r j+r j,by simpa using limr.add limr,limT,?_⟩
  intro j
  refine ⟨add_pos (pos _) (pos _),contains_by_distance _ _ (pos _) (by simpa [dist_comm K] using close j),?_,?_,?_⟩
  · have s := contains_by_distance (A j).val.val K (pos j) (close j)
    have merge : (r j) • B+(r j) • B = (r j+r j) • B := by
      let c : ℝ≥0 := ⟨r j,(pos j).le⟩
      change c • B+c • B = (c+c) • B
      rw [add_smul]
    change ((A j).val.val+r j • B : Set (Point 4)) ⊆ (K+(r j+r j) • B : Body 4)
    rw [←merge,←add_assoc]
    exact Set.add_subset_add s Subset.rfl
  · intro u n
    change ContDiffAt ℝ n (ambientSupport (parallelBody _ _)) u.val
    rw [parallel_support _ (pos j).le]
    exact ((A j).property u n).add ((ball_all_orders4 u n).const_smul (r j))
  · intro u
    change (tangentHessian (ambientSupport (parallelBody _ _)) u).PosDef
    rw [parallel_matrix _ (A j).val.smooth (pos j).le]
    apply Matrix.PosDef.posSemidef_add (tangentHessian_support_posSemidef ((A j).val.smooth u))
    rw [show (r j) • (1 : Mat3) = Matrix.diagonal (fun _ => r j) by
      ext i k; by_cases h : i=k <;> simp [Matrix.one_apply,Matrix.diagonal,h]]
    exact Matrix.posDef_diagonal_iff.mpr (fun _ => pos j)

end AFEquality
