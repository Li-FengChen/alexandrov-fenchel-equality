import AFEquality.NumericalInduction

open scoped BigOperators
noncomputable section
namespace AFEquality

/-- Unnormalized polarization, also applicable to functions on bodies
other than Lebesgue volume. The zero body is the neutral element. -/
def bodyDifference {n k : ℕ} (A : Fin k → Body n) (f : Body n → ℝ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset,
    (-1:ℝ)^(k-s.card)*f (∑ i ∈ s,A i)

open private AFEquality.split_subsets from AFEquality.NormalPrism in
theorem bodyDifference_cons {n k : ℕ} (A : Fin k → Body n) (Z : Body n) (f : Body n → ℝ) :
    bodyDifference (Fin.cons Z A) f = bodyDifference A (fun T => f (T+Z)-f T) := by
  classical
  let W := Fin.cons (α := fun _ : Fin (k+1) => Body n) Z A
  let g (s : Finset (Fin (k+1))) := (-1:ℝ)^(k+1-s.card)*f (∑ i ∈ s,W i)
  change (∑ s ∈ Finset.univ.powerset,g s) = _
  rw [AFEquality.split_subsets g]
  apply Finset.sum_congr rfl
  intro s _
  let e := Fin.succEmb k
  have fresh : (0 : Fin (k+1)) ∉ s.map e := by simp [e]
  have row : (∑ i ∈ s.map e,W i)=∑ i ∈ s,A i := by rw [Finset.sum_map]; rfl
  have le : s.card ≤ k := (Finset.card_le_univ s).trans_eq (Fintype.card_fin k)
  have alt : (-1:ℝ)^(k+1-s.card) = -(-1:ℝ)^(k-s.card) := by
    rw [show k+1-s.card=(k-s.card)+1 by omega,pow_succ]; ring
  change g (s.map e)+g (insert 0 (s.map e))=_
  simp only [g,Finset.sum_insert fresh,Finset.card_insert_of_not_mem fresh,Finset.card_map,
    row,show W 0=Z from rfl,Nat.add_sub_add_right,alt]
  rw [add_comm Z]; ring

/-- The exact alternating-volume normalization in the polytope inversion
formula. The sum ranges over all nonempty subsets, including when some
bodies are points or the same body occurs in several slots. -/
theorem mixedQ_inversion {m : ℕ} (C : Fin m → Body (m+2)) (X Z : Body (m+2)) :
    mixedQ C X Z =
      (∑ s ∈ ((Finset.univ : Finset (Fin (m+2))).powerset.erase ∅),
        (-1:ℝ)^(m+2+s.card)*realVolume (∑ i ∈ s,(Fin.cons (α := fun _ : Fin (m+2) => Body (m+2)) X (Fin.cons (α := fun _ : Fin (m+1) => Body (m+2)) Z C)) i)) /
          (m+2).factorial := by
  let A := Fin.cons (α := fun _ : Fin (m+2) => Body (m+2)) X (Fin.cons Z C)
  have norm : mixedQ C X Z=bodyDifference A realVolume/(m+2).factorial := by
    dsimp only [A]; rw [bodyDifference_cons,bodyDifference_cons]
    unfold mixedQ bodyDifference
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    simp only [add_assoc,add_comm Z X]; ring
  rw [norm]; congr 1
  let f (s : Finset (Fin (m+2))) := (-1:ℝ)^(m+2+s.card)*realVolume (∑ i ∈ s,A i)
  have origin : realVolume (0 : Body (m+2))=0 := by
    change (MeasureTheory.volume ({0} : Set (Point (m+2)))).toReal=0; simp
  have empty : f ∅=0 := by simp [f,origin]
  change bodyDifference A realVolume = ∑ s ∈ Finset.univ.powerset.erase ∅,f s
  rw [Finset.sum_erase_eq_sub (Finset.mem_powerset.mpr (Finset.empty_subset _)),empty,sub_zero]
  apply Finset.sum_congr rfl
  intro s _
  have le : s.card ≤ m+2 := (Finset.card_le_univ s).trans_eq (Fintype.card_fin _)
  have sign : (-1:ℝ)^(m+2+s.card)=(-1:ℝ)^(m+2-s.card) := by
    rw [show m+2+s.card=(m+2-s.card)+2*s.card by omega,pow_add,pow_mul]
    norm_num
  simp only [f,sign]

end AFEquality
