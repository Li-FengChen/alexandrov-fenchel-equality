import AFEquality.PolarizationNormalization
import AFEquality.PolytopePyramidSum
import Mathlib.Algebra.Group.ForwardDiff

open MeasureTheory Set
open scoped BigOperators Pointwise NNReal fwdDiff
noncomputable section
namespace AFEquality

private theorem power_increment (p : ℕ) :
    fwdDiff (1:ℕ) (fun t : ℕ => (t:ℝ)^p)=
      ∑ j ∈ Finset.range p, ((p.choose j:ℕ):ℝ) • (fun t : ℕ => (t:ℝ)^j) := by
  funext t
  simp only [fwdDiff,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [add_pow,Finset.sum_range_succ]
  simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_one,add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem top_difference (k p : ℕ) (le : p ≤ k) (t : ℕ) :
    (fwdDiff (1:ℕ))^[k] (fun t : ℕ => (t:ℝ)^p) t =
      if p=k then (k.factorial:ℝ) else 0 := by
  induction k generalizing p with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero le; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply,power_increment,fwdDiff_iter_finset_sum]
    simp only [Finset.sum_apply,fwdDiff_iter_const_smul,Pi.smul_apply,smul_eq_mul]
    by_cases eq : p=k+1
    · subst p
      rw [Finset.sum_range_succ,if_pos rfl,ih k le_rfl,if_pos rfl]
      have z : (∑ j ∈ Finset.range k, (((k+1).choose j:ℕ):ℝ)*
          (fwdDiff (1:ℕ))^[k] (fun t : ℕ => (t:ℝ)^j) t)=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have lt := Finset.mem_range.mp hj
        rw [ih j lt.le,if_neg lt.ne,mul_zero]
      rw [z,zero_add,Nat.choose_succ_self_right,Nat.factorial_succ,Nat.cast_mul]
    · rw [if_neg eq]
      apply Finset.sum_eq_zero
      intro j hj
      have lt : j<k := lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega)
      rw [ih j lt.le,if_neg lt.ne,mul_zero]

private theorem diagonal_difference {n : ℕ} (W : Body n) (k : ℕ) (f : Body n → ℝ) :
    bodyDifference (fun _ : Fin k => W) f =
      (fwdDiff (1:ℕ))^[k] (fun t : ℕ => f (t • W)) 0 := by
  induction k generalizing f with
  | zero => simp [bodyDifference]
  | succ k ih =>
    have rows : (fun _ : Fin (k+1) => W)=Fin.cons W (fun _ : Fin k => W) := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    rw [rows,bodyDifference_cons,ih,Function.iterate_succ_apply]
    congr 2

private theorem volume_nsmul {n : ℕ} (W : Body n) (t : ℕ) :
    realVolume (t • W)=(t:ℝ)^n*realVolume W := by
  rw [←Nat.cast_smul_eq_nsmul ℝ≥0 t W]
  unfold realVolume
  change (volume ((t:ℝ) • (W : Set (Point n)))).toReal=_
  rw [Measure.addHaar_smul_of_nonneg volume (Nat.cast_nonneg t),
    Module.finrank_fin_fun,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]

/-- The diagonal of the volume polarization equals Lebesgue volume, in
every dimension at least two, with no mixed area or AF hypotheses. -/
theorem mixedQ_diagonal_volume {m : ℕ} (W : Body (m+2)) :
    mixedQ (m := m) (fun _ => W) W W=realVolume W := by
  let C : Fin m → Body (m+2) := fun _ => W
  let Z := Fin.cons (α := fun _ : Fin (m+2) => Body (m+2)) W (Fin.cons W C)
  have raw : mixedQ C W W=bodyDifference Z realVolume/(m+2).factorial := by
    dsimp only [Z]; rw [bodyDifference_cons,bodyDifference_cons]
    unfold mixedQ bodyDifference
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    simp only [add_assoc]; ring
  have same : Z=fun _ => W := by
    funext i; refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun _ => rfl) j
  rw [show mixedQ (fun _ => W) W W=mixedQ C W W from rfl,raw,same,diagonal_difference]
  have vol : (fun t : ℕ => realVolume (t • W))=
      realVolume W • (fun t : ℕ => (t:ℝ)^(m+2)) := by
    funext t; rw [volume_nsmul]; exact mul_comm .. 
  rw [vol,fwdDiff_iter_const_smul]
  simp only [Pi.smul_apply,smul_eq_mul,top_difference _ _ le_rfl,if_pos rfl]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))


/-- The measure with Euclidean facet-area weights has the correct integral
for the diagonal test body, directly from the finite-difference definition. -/
theorem mixedQ_diagonal_facet_measure {m : ℕ} (W : Body (m+2)) (finite : FiniteHull W)
    (zero : (0 : Point (m+2)) ∈ interior (W : Set (Point (m+2)))) :
    ∃ (d : ℕ) (u : Fin d → Dir (m+2)) (w : Fin d → ℝ≥0),
      (W : Set (Point (m+2)))=halfspaceRegion u (fun i => supportFn W (u i)) ∧
      (∀ i, (w i:ℝ)=realVolume (chartBody (euclideanFacetFrame (u i)).projection
        (exposedFaceBody (u i) W))) ∧
      (∫ v, supportFn W v ∂(∑ i, w i • Measure.dirac (u i)))=
        ((m+2:ℕ):ℝ)*mixedQ (m := m) (fun _ => W) W W := by
  classical
  obtain ⟨d,u,rows,identity⟩ := finite_hull_diagonal_facets W finite zero
  let w (i : Fin d) : ℝ≥0 := ⟨realVolume (chartBody (euclideanFacetFrame (u i)).projection
      (exposedFaceBody (u i) W)), ENNReal.toReal_nonneg⟩
  refine ⟨d,u,w,rows,fun _ => rfl,?_⟩
  have int (i : Fin d) : Integrable (supportFn W) (w i • Measure.dirac (u i)) :=
    sphere_integrable _ (supportFn_continuous W)
  rw [integral_finset_sum_measure (fun i _ => int i),mixedQ_diagonal_volume,identity]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ v, supportFn W v ∂((w i : ENNReal) • Measure.dirac (u i)))=_
  rw [integral_smul_measure,integral_dirac]
  exact mul_comm ..


/-- Mixed volume on the ray generated by one body, including zero dilation. -/
theorem mixedQ_diagonal_dilation {m : ℕ} (W : Body (m+2)) {a : ℝ} (ha : 0≤a) :
    mixedQ (m := m) (fun _ => W) (a • W) W=a*realVolume W := by
  let q := m+2
  let C : Fin m → Body (m+2) := fun _ => W
  let f (T : Body (m+2)) := realVolume (T+a • W)-realVolume T
  have first : mixedQ C (a • W) W=bodyDifference (Fin.cons W C) f/q.factorial := by
    rw [bodyDifference_cons]
    unfold mixedQ f bodyDifference
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    simp only [add_assoc,add_comm W (a • W)]; ring
  have rows : Fin.cons W C=fun _ => W := by
    funext i; exact Fin.cases rfl (fun _ => rfl) i
  have scales (t : ℕ) : realVolume (t • W+a • W)=((t:ℝ)+a)^q*realVolume W := by
    let r : ℝ≥0 := ⟨a,ha⟩
    rw [←Nat.cast_smul_eq_nsmul ℝ≥0 t W]
    change realVolume ((t:ℝ≥0) • W+r • W)=_
    rw [←add_smul]
    unfold realVolume
    change (volume (((t:ℝ)+a) • (W : Set (Point (m+2))))).toReal=_
    rw [Measure.addHaar_smul_of_nonneg _ (by positivity),Module.finrank_fin_fun,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  let c (j : ℕ) := realVolume W*((q.choose j:ℕ):ℝ)*a^(q-j)
  have expansion : (fun t : ℕ => f (t • W))=
      ∑ j ∈ Finset.range q,c j • (fun t : ℕ => (t:ℝ)^j) := by
    funext t
    change realVolume (t • W+a • W)-realVolume (t • W)=_
    rw [scales,volume_nsmul,add_pow,Finset.sum_range_succ]
    simp only [Nat.choose_self,Nat.sub_self,pow_zero,mul_one,Nat.cast_one,add_mul]
    change _+(t:ℝ)^q*realVolume W-(t:ℝ)^q*realVolume W=_
    rw [add_sub_cancel_right,Finset.sum_mul]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _; dsimp only [c]; ring
  rw [show mixedQ (fun _ => W) (a • W) W=mixedQ C (a • W) W from rfl,first,rows,diagonal_difference,expansion,
    fwdDiff_iter_finset_sum]
  simp only [Finset.sum_apply,fwdDiff_iter_const_smul,Pi.smul_apply,smul_eq_mul]
  change (∑ j ∈ Finset.range ((m+1)+1),c j*(fwdDiff (1:ℕ))^[m+1] (fun t : ℕ => (t:ℝ)^j) 0)/q.factorial=_
  rw [Finset.sum_range_succ]
  have vanish : (∑ j ∈ Finset.range (m+1),c j*(fwdDiff (1:ℕ))^[m+1] (fun t : ℕ => (t:ℝ)^j) 0)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have lt := Finset.mem_range.mp hj
    rw [top_difference _ _ lt.le,if_neg lt.ne,mul_zero]
  rw [vanish,zero_add,top_difference _ _ le_rfl,if_pos rfl]
  dsimp only [c,q]
  rw [Nat.choose_succ_self_right,show m+2-(m+1)=1 by omega,pow_one]
  apply (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr
  rw [Nat.factorial_succ (m+1),Nat.cast_mul]
  ring

end AFEquality
