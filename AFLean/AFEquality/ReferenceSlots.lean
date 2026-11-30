import AFEquality.ReferenceSymmetry
import AFEquality.VirtualMoment

open scoped BigOperators
noncomputable section
namespace AFEquality

set_option maxHeartbeats 900000 in
/-- Exchange any indicated reference, not just the head of a tuple, with the
first test body. This is a symmetry of the raw volume polarization. -/
theorem mixedQ_swap_slot {m : ℕ} (C : Fin m → Body (m+2)) (i : Fin m)
    (X Y : Body (m+2)) : mixedQ C X Y = mixedQ (Function.update C i X) (C i) Y := by
  classical
  let U := Finset.univ.erase i
  have hu : (Finset.univ : Finset (Fin m)) = insert i U :=
    (Finset.insert_erase (Finset.mem_univ i)).symm
  have card : U.card=m-1 := by simp [U,Finset.card_erase_of_mem]
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  unfold mixedQ
  congr 1
  rw [hu,Finset.sum_powerset_insert (Finset.not_mem_erase i _),
    Finset.sum_powerset_insert (Finset.not_mem_erase i _),←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have sub : s ⊆ U := Finset.mem_powerset.mp hs
  have hi : i ∉ s := fun h => Finset.not_mem_erase i _ (sub h)
  have sl := (Finset.card_le_card sub).trans_eq card
  have same : (∑ j ∈ s, Function.update C i X j) = ∑ j ∈ s, C j := by
    apply Finset.sum_congr rfl
    intro j hj
    have ne : j ≠ i := fun e => hi (e ▸ hj : i ∈ s)
    exact Function.update_of_ne ne .. 
  have sign : (-1:ℝ)^(m-s.card) = -(-1:ℝ)^(m-(s.card+1)) := by
    rw [show m-s.card=m-(s.card+1)+1 by omega,pow_succ]; ring
  simp only [Finset.card_insert_of_not_mem hi,Finset.sum_insert hi,Function.update_self,same,sign]
  simp only [add_assoc,add_left_comm,add_comm]; ring

/-- Simultaneous monotonicity in all reference slots using only area
representation, with no smoothness, nondegeneracy, or AF hypothesis. -/
theorem referencewise_mono {m : ℕ} (C D : Fin m → Body (m+2))
    (area : ∀ H : Fin m → Body (m+2), areaFamily H)
    (nested : ∀ i, (C i : Set (Point (m+2))) ⊆ D i) (X Y : Body (m+2)) :
    mixedQ C X Y ≤ mixedQ D X Y := by
  classical
  let H (s : Finset (Fin m)) (i : Fin m) := if i ∈ s then D i else C i
  have changed (s : Finset (Fin m)) : mixedQ C X Y ≤ mixedQ (H s) X Y := by
    induction s using Finset.induction_on with
    | empty => simp [H]
    | @insert i s hi ih =>
      apply ih.trans
      have changeSlot : H (insert i s) = Function.update (H s) i (D i) := by
        funext j
        by_cases e : j=i
        · subst j; rw [Function.update_self]; simp [H]
        · simp [Function.update_of_ne e,H,e]
      rw [changeSlot,mixedQ_swap_slot (H s) i X Y,
        mixedQ_swap_slot (Function.update (H s) i (D i)) i X Y,
        Function.update_idem,Function.update_self]
      apply areaFamily.body_mono _ (area _) Y
      simpa [H,hi] using nested i
  simpa [H] using changed Finset.univ

end AFEquality
