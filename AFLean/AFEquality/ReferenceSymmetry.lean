import AFEquality.Geometry
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

open scoped BigOperators
noncomputable section
namespace AFEquality

private theorem swap_cube {G : Type*} [AddCommMonoid G] (F : G → ℝ) (k : ℝ) (S X Y R : G) :
    (-k) * (F (S+(X+Y))-F (S+X)-F (S+Y)+F S) +
    k * (F ((R+S)+(X+Y))-F ((R+S)+X)-F ((R+S)+Y)+F (R+S)) =
    (-k) * (F (S+(R+Y))-F (S+R)-F (S+Y)+F S) +
    k * (F ((X+S)+(R+Y))-F ((X+S)+R)-F ((X+S)+Y)+F (X+S)) := by
  simp only [add_assoc,add_left_comm,add_comm]; ring

/-- Swap a body in the tested pair with the first reference. This symmetry
comes directly from the signed Lebesgue volume formula for every dimension. -/
theorem mixedQ_swap_first_reference {m : ℕ} (H : Fin m → Body (m+3))
    (X Y R : Body (m+3)) :
    mixedQ (Fin.cons R H) X Y = mixedQ (Fin.cons X H) R Y := by
  classical
  let U := (Finset.univ : Finset (Fin (m+1))).erase 0
  have hn : (0 : Fin (m+1)) ∉ U := Finset.not_mem_erase _ _
  have hu : (Finset.univ : Finset (Fin (m+1))) = insert 0 U :=
    (Finset.insert_erase (Finset.mem_univ _)).symm
  have card : U.card = m := by
    simp [U,Finset.card_erase_of_mem]
  unfold mixedQ
  congr 1
  rw [hu,Finset.sum_powerset_insert hn,Finset.sum_powerset_insert hn,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have sub := Finset.mem_powerset.mp hs
  have hz : (0 : Fin (m+1)) ∉ s := fun h => hn (sub h)
  have le : s.card ≤ m := (Finset.card_le_card sub).trans_eq card
  have equalS : (∑ j ∈ s, Fin.cons R H j) = ∑ j ∈ s, Fin.cons X H j := by
    apply Finset.sum_congr rfl
    intro j hj
    refine Fin.cases ?_ (fun _ => ?_) j hj
    · intro no; exact (hz no).elim
    · intro _; rfl
  have sign : (-1:ℝ)^((m+1)-s.card) = -(-1:ℝ)^((m+1)-(s.card+1)) := by
    rw [show (m+1)-s.card = ((m+1)-(s.card+1))+1 by omega,pow_succ]; ring
  simp only [Finset.card_insert_of_not_mem hz,Finset.sum_insert hz,Fin.cons_zero,equalS,sign]
  exact swap_cube realVolume _ _ X Y R

end AFEquality
