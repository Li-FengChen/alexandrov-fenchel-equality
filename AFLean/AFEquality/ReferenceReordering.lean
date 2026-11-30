import AFEquality.ReferenceSlots
import AFEquality.SimplexMoment

open scoped BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

/-- Relabeling the references preserves their mixed volume, directly by a
bijection of the subsets in its polarized volume definition. -/
theorem mixedQ_reindex {m : ℕ} (C : Fin m → Body (m+2)) (e : Equiv.Perm (Fin m)) (A B : Body (m+2)) :
    mixedQ (C ∘ e) A B=mixedQ C A B := by
  classical
  unfold mixedQ
  congr 1
  simp only [Finset.powerset_univ]
  apply Fintype.sum_equiv e.finsetCongr
  intro s
  simp [Equiv.finsetCongr_apply,Finset.sum_map,Function.comp_def]

theorem moment_of_equal_mixed_forms {m : ℕ} {C D : Fin m → Body (m+2)}
    (rq : areaFamily C) (rp : areaFamily D) (eq : ∀ X Y, mixedQ C X Y=mixedQ D X Y)
    (T : Body (m+2)) : areaFamily.moment C rq T=areaFamily.moment D rp T := by
  apply LinearMap.ext
  intro f
  obtain ⟨X,Y,rfl⟩ := write_diff f
  simp only [map_sub,areaFamily.moment_body,eq]

theorem form_of_equal_mixed_forms {m : ℕ} {C D : Fin m → Body (m+2)}
    (rq : areaFamily C) (rp : areaFamily D) (eq : ∀ X Y, mixedQ C X Y=mixedQ D X Y) :
    areaFamily.form C rq=areaFamily.form D rp := by
  apply LinearMap.ext
  intro x; apply LinearMap.ext; intro y
  obtain ⟨U,V,rfl⟩ := write_diff y
  simp only [map_sub,areaFamily.form_body_right,moment_of_equal_mixed_forms rq rp eq]

/-- The first k references have been replaced by T. Original positions are
kept throughout the iteration. -/
def replacedRefs {n m : ℕ} (C : Fin m → Body n) (T : Body n) (k : ℕ) (j : Fin m) : Body n :=
  if j.val < k then T else C j

/-- Successive rows of the actual replacement sequence can be permuted to
(R,H) and (T,H) by the same transposition, with exactly the same tail H. -/
theorem adjacent_reference_rows {m n : ℕ} (C : Fin (m+1) → Body n) (T : Body n) (i : Fin (m+1)) :
    ∃ (e : Equiv.Perm (Fin (m+1))) (H : Fin m → Body n),
      replacedRefs C T i.val ∘ e = Fin.cons (C i) H ∧
      replacedRefs C T (i.val+1) ∘ e = Fin.cons T H ∧
      ∀ j, H j=T ∨ ∃ l, H j=C l := by
  classical
  let e := Equiv.swap 0 i
  let H (j : Fin m) := replacedRefs C T i.val (e j.succ)
  refine ⟨e,H,?_,?_,?_⟩
  · funext j; refine Fin.cases ?_ (fun _ => rfl) j
    simp [e,replacedRefs]
  · funext j; refine Fin.cases ?_ (fun j => ?_) j
    · simp [e,replacedRefs]
    · have ne : e j.succ ≠ i := by
        have origin : e 0=i := Equiv.swap_apply_left _ _
        intro h; exact Fin.succ_ne_zero j (e.injective (h.trans origin.symm))
      have vne : (e j.succ).val ≠ i.val := fun h => ne (Fin.ext h)
      have cut : (e j.succ).val < i.val+1 ↔ (e j.succ).val < i.val := by omega
      change (if (e j.succ).val < i.val+1 then T else C (e j.succ)) = (if (e j.succ).val < i.val then T else C (e j.succ))
      exact if_congr cut rfl rfl
  · intro j
    dsimp only [H,replacedRefs]
    split <;> simp

end AFEquality
