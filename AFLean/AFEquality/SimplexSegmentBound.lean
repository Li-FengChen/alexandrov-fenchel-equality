import AFEquality.ReferenceSlots
import AFEquality.TerminalAxisPassage

open Set MeasureTheory Metric Filter
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

/-- A positive weighted sum of absolute coordinates in a dual basis controls
the norm. There is no assumption on a family of varying area measures. -/
theorem basis_absolute_lower {n : ℕ} [Nonempty (Fin n)] (u : Fin n → Point n)
    (b : Basis (Fin n) ℝ (Point n)) (hb : ∀ i, b i=u i)
    (w : Fin n → ℝ) (pos : ∀ i, 0 < w i) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Point n, c*‖v‖ ≤ ∑ i, w i*|dot v (u i)| := by
  classical
  let S (v : Point n) := ∑ i, w i*|dot v (u i)|
  have cont : Continuous S := by
    apply continuous_finset_sum
    intro i _
    have swap (v : Point n) : dot v (u i)=dot (u i) v := by simp only [dot,mul_comm]
    exact continuous_const.mul ((by simpa only [swap] using dot_continuous (u i) :
      Continuous (fun v => dot v (u i))).abs)
  have positive {v : Point n} (hv : v ≠ 0) : 0 < S v := by
    by_contra h
    have bound (i) := (Finset.single_le_sum (f := fun i => w i*|dot v (u i)|)
      (fun j _ => mul_nonneg (pos j).le (abs_nonneg _)) (Finset.mem_univ i)).trans (le_of_not_gt h)
    have ortho (i) : dot v (u i)=0 := abs_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right (bound i) (pos i)) (abs_nonneg _))
    let F : Point n →ₗ[ℝ] ℝ := ∑ j : Fin n, v j • LinearMap.proj j
    have val (x : Point n) : F x = dot v x := by simp [F,dot,LinearMap.sum_apply,smul_eq_mul]
    have vanish : F=0 := b.ext fun i => by rw [val,hb,ortho]; rfl
    apply hv
    funext j
    have z := val (Pi.single j 1)
    simpa [vanish,dot,Pi.single_apply,mul_ite] using z.symm
  have unit : (sphere (0 : Point n) 1).Nonempty := by
    let j := Classical.choice (inferInstance : Nonempty (Fin n))
    exact ⟨Pi.single j 1,by simp [mem_sphere,Pi.norm_single]⟩
  obtain ⟨x,hx,least⟩ := (isCompact_sphere (0 : Point n) 1).exists_isMinOn unit cont.continuousOn
  have xnorm : ‖x‖=1 := by simpa [mem_sphere] using hx
  have xn : x ≠ 0 := by intro z; simp [z] at xnorm
  refine ⟨S x,positive xn,fun v => ?_⟩
  by_cases z : v=0
  · simp [z,dot]
  have nv := norm_pos_iff.mpr z
  have invp := inv_pos.mpr nv
  have member : ‖v‖⁻¹ • v ∈ sphere (0 : Point n) 1 := by
    simp [mem_sphere,norm_smul,Real.norm_eq_abs,abs_of_pos invp,nv.ne']
  have scaled : S (‖v‖⁻¹ • v) = ‖v‖⁻¹*S v := by
    unfold S
    have sv (i) : dot (‖v‖⁻¹ • v) (u i)=‖v‖⁻¹*dot v (u i) := by
      simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    simp only [sv,abs_mul,abs_of_pos invp,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  have h : S x ≤ S (‖v‖⁻¹ • v) := least member
  rw [scaled,←div_eq_inv_mul] at h
  exact (le_div_iff₀ nv).mp h

/-- Uniform translation coercivity for every tuple containing the fixed
simplex, obtained from its real-body face formula and reference monotonicity. -/
theorem common_simplex_segment_lower {m : ℕ} (T : Body (m+2))
    (u : Fin (m+2) → Dir (m+2)) (e : Dir (m+2)) (w : Fin (m+2) → ℝ) (d : ℝ)
    (b : Basis (Fin (m+2)) ℝ (Point (m+2))) (hb : ∀ i, b i=(u i).val)
    (pw : ∀ i, 0 < w i) (pd : 0 ≤ d)
    (formula : ∀ X, ((m+2:ℕ):ℝ)*mixedQ (m := m) (fun _ => T) X T =
      (∑ i, w i*supportFn X (u i))+d*supportFn X e)
    (area : ∀ H : Fin m → Body (m+2), areaFamily H) :
    ∃ c : ℝ, 0 < c ∧ ∀ (C : Fin m → Body (m+2)), (∀ i, (T : Set (Point (m+2))) ⊆ C i) →
      ∀ v : Point (m+2), c*‖v‖ ≤ ((m+2:ℕ):ℝ)*mixedQ C (symmetricSegment v) T := by
  obtain ⟨c,p,lower⟩ := basis_absolute_lower (fun i => (u i).val) b hb w pw
  refine ⟨c,p,fun C inside v => ?_⟩
  have mono := mul_le_mul_of_nonneg_left
    (referencewise_mono (fun _ => T) C area inside (symmetricSegment v) T) (by positivity : 0 ≤ ((m+2:ℕ):ℝ))
  apply (lower v).trans (le_trans ?_ mono)
  rw [formula]
  simp only [segment_support]
  exact le_add_of_nonneg_right (mul_nonneg pd (abs_nonneg _))

/-- Once the references contain the same simplex, its ordinary face formula
replaces the uniform segment bound in the all-dimensional limit theorem. -/
theorem fixed_simplex_all_supports {m : ℕ} (C : Fin m → Body (m+2))
    (area : ∀ H : Fin m → Body (m+2), areaFamily H) (B T K L : Body (m+2))
    (ball : isUnitBall B) (u : Fin (m+2) → Dir (m+2)) (e : Dir (m+2))
    (w : Fin (m+2) → ℝ) (d : ℝ) (b : Basis (Fin (m+2)) ℝ (Point (m+2)))
    (hb : ∀ i, b i=(u i).val) (pw : ∀ i, 0 < w i) (pd : 0 ≤ d)
    (formula : ∀ X, ((m+2:ℕ):ℝ)*mixedQ (m := m) (fun _ => T) X T =
      (∑ i, w i*supportFn X (u i))+d*supportFn X e)
    (af : ∀ X Y, mixedQ C X X*mixedQ C Y Y ≤ (mixedQ C X Y)^2)
    (pos : 0 < mixedQ C T T) (a : ℝ)
    (diag : areaFamily.form C (area C) (supportDifferences.ofBody K-a • supportDifferences.ofBody L)
      (supportDifferences.ofBody K-a • supportDifferences.ofBody L) = 0)
    (Cj : ℕ → Fin m → Body (m+2)) (Kj Lj : ℕ → Body (m+2))
    (inside : ∀ j i, (T : Set (Point (m+2))) ⊆ Cj j i)
    (refs : ∀ i, Tendsto (fun j => Cj j i) atTop (𝓝 (C i)))
    (hk : Tendsto Kj atTop (𝓝 K)) (hl : Tendsto Lj atTop (𝓝 L))
    (v : ℕ → Point (m+2))
    (small : Tendsto (fun j => areaFamily.moment (Cj j) (area (Cj j)) T
      (supportDifferences.absVal ((supportDifferences.ofBody (Kj j)-a • supportDifferences.ofBody (Lj j))-
        supportDifferences.ofBody (pointBody (v j))))) atTop (𝓝 0)) :
    ∃ z : Point (m+2), ∀ Z : Body (m+2), fits K L (area C Z).choose a z := by
  obtain ⟨k,pk,lower⟩ := common_simplex_segment_lower T u e w d b hb pw pd formula area
  exact fixed_terminal_all_supports C (area C) B T K L ball af pos a diag Cj Kj Lj
    (fun j => area (Cj j)) refs hk hl k pk (fun j => lower (Cj j) (inside j)) v small

end AFEquality
