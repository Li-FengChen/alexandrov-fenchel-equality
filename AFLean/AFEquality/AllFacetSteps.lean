import AFEquality.ReferenceReordering
import AFEquality.IntrinsicGeometry

open Set
open scoped BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

abbrev OrdinaryAF {m : ℕ} (C : Fin m → Body (m+2)) :=
  ∀ X Y, mixedQ C X X*mixedQ C Y Y ≤ (mixedQ C X Y)^2

def terminalEnergy {m : ℕ} (C : Fin m → Body (m+2)) (r : areaFamily C)
    (T : Body (m+2)) (f : supportDifferences (m+2)) : ℝ :=
  Real.sqrt (mixedQ C T T * energySq (areaFamily.form C r) (ofBody T) f)

def terminalError {m : ℕ} (C : Fin m → Body (m+2)) (r : areaFamily C)
    (T : Body (m+2)) (f : supportDifferences (m+2)) (v : Point (m+2)) : ℝ :=
  areaFamily.moment C r T (absVal (f-ofBody (pointBody v)))

/-- Raw geometry for one simple fan. The only mixed-volume identity in this
structure is the actual facet sum for compatible polytopes and arbitrary X. -/
structure ReplacementChart {m : ℕ} {ι : Type*} [Fintype ι] (C : Fin (m+1) → Body (m+3))
    (T : Body (m+3)) (u : ι → Dir (m+3)) (E : (ι → ℝ) →ₗ[ℝ] supportDifferences (m+3)) where
  P : ι → Point (m+3) →L[ℝ] Point (m+2)
  good : Body (m+3) → Prop
  target : good T
  refs : ∀ j, good (C j)
  ray : ∀ x i, (E x).val (u i)=x i
  realize : ∀ X, good X → E (fun i => supportFn X (u i))=ofBody X
  span : ∀ x, ∃ a b, x=a-b ∧ (∃ A, good A ∧ E a=ofBody A) ∧ (∃ B, good B ∧ E b=ofBody B)
  zero : (0 : Point (m+3)) ∈ T
  inside : ∀ j, (T : Set (Point (m+3))) ⊆ C j
  positive : ∀ j i, 0 < supportFn (C j) (u i)
  full : ∀ j i, (interior (chartBody (P i) (exposedFaceBody (u i) (C j)) : Set (Point (m+2)))).Nonempty
  face : ∀ (H : Fin m → Body (m+3)), (∀ j, good (H j)) → ∀ X Y Z, good Y → good Z →
    mixedQ (Fin.cons Z H) X Y = ∑ i, supportFn X (u i) *
      (mixedQ (fun j => chartBody (P i) (exposedFaceBody (u i) (H j)))
        (chartBody (P i) (exposedFaceBody (u i) Y)) (chartBody (P i) (exposedFaceBody (u i) Z))/(m+3:ℝ))

theorem ReplacementChart.head_step {m : ℕ} {ι : Type*} [Fintype ι] {C T u E}
    (S : ReplacementChart (m := m) (ι := ι) C T u E)
    (area : ∀ G : Fin (m+1) → Body (m+3), areaFamily G) (af : ∀ G : Fin (m+1) → Body (m+3), OrdinaryAF G)
    (areaL : ∀ G : Fin m → Body (m+2), areaFamily G) (afL : ∀ G : Fin m → Body (m+2), OrdinaryAF G)
    (i : Fin (m+1)) (H : Fin m → Body (m+3)) (ok : ∀ j, S.good (H j)) (pos : 0 < mixedQ (Fin.cons T H) T T)
    (x : ι → ℝ) :
    let A := Fin.cons (C i) H
    let B := Fin.cons T H
    ∃ y : ι → ℝ, terminalEnergy B (area B) T (E y) ≤ 9*terminalEnergy A (area A) T (E x) ∧
      ∀ v, terminalError A (area A) T (E x) v ≤
        8*(mixedQ A T T /mixedQ B T T)*terminalEnergy A (area A) T (E x) +
        2*(mixedQ A T T /mixedQ B T T)*terminalError B (area B) T (E y) v := by
  intro A B
  let R := C i
  have pr : 0 < mixedQ B R R := by
    apply pos.trans_le ((areaFamily.body_mono B (area B) T (S.inside i)).trans ?_)
    rw [mixedQ_comm B R T]
    exact areaFamily.body_mono B (area B) R (S.inside i)
  have nested : ∀ j, (B j : Set (Point (m+3))) ⊆ A j := Fin.cases (S.inside i) (fun _ => Subset.rfl)
  have qr := pr.trans_le (referencewise_mono B A area nested R R)
  obtain ⟨y,_,go,back⟩ := polytope_forward_reverse R T H u S.P S.good (S.refs i) S.target E
    S.ray S.realize S.span S.zero (S.inside i) (S.positive i) (S.full i) (area A) (area B)
    (fun _ => areaL _) qr pr pos (af A) (af B) (fun _ => afL _) (S.face H ok) x
  have together := intrinsic_geometric_step R T H (area A) (area B) (S.inside i)
    (af A) (af B) pos (E x) (E y) go back
  exact ⟨y,by simpa only [terminalEnergy,terminalError,areaFamily.form_body_body] using together⟩

/-- In dimensions n=m+3, replace all n-2 real references on the same
interpolation chart. The input is a classical face identity, not an error
bound for any intermediate stage. The terminal translation is chosen once. -/
theorem all_references_facet_estimate {m : ℕ} {ι : Type*} [Fintype ι] {C T u E}
    (S : ReplacementChart (m := m) (ι := ι) C T u E)
    (area : ∀ G : Fin (m+1) → Body (m+3), areaFamily G) (af : ∀ G : Fin (m+1) → Body (m+3), OrdinaryAF G)
    (areaL : ∀ G : Fin m → Body (m+2), areaFamily G) (afL : ∀ G : Fin m → Body (m+2), OrdinaryAF G)
    (axis : 0 < mixedQ (m := m+1) (fun _ => T) T T)
    (rays : Fin (m+3) → Dir (m+3)) (w : Dir (m+3)) (basis : Basis (Fin (m+3)) ℝ (Point (m+3)))
    (hb : ∀ i, basis i=(rays i).val)
    (supp : ∀ z ∈ measureSupport (area (fun _ => T) T).choose, z=w ∨ ∃ i, z=rays i)
    (x : ι → ℝ) :
    ∃ v, terminalError C (area C) T (E x) v ≤
      ((18:ℝ)^(m+1)+8*∑ k ∈ Finset.range (m+1), (18:ℝ)^k)*
      (mixedQ C T T /mixedQ (m := m+1) (fun _ => T) T T)*terminalEnergy C (area C) T (E x) := by
  classical
  let A (k : ℕ) := replacedRefs C T k
  let b (k : ℕ) := mixedQ (A k) T T
  let U (k : ℕ) (f : ι → ℝ) := terminalEnergy (A k) (area (A k)) T (E f)
  let J (k : ℕ) (f : ι → ℝ) (v : Point (m+3)) := terminalError (A k) (area (A k)) T (E f) v
  have start : A 0=C := by ext1 j; simp [A,replacedRefs]
  have finish : A (m+1)=fun _ => T := by ext1 j; simp [A,replacedRefs,j.isLt]
  have nested (k j) : (T : Set (Point (m+3))) ⊆ A k j := by
    dsimp only [A,replacedRefs]; split <;> first | exact Subset.rfl | exact S.inside j
  have pos (k) : 0 < b k := axis.trans_le (referencewise_mono _ _ area (nested k) T T)
  have mono (k) (_ : k < m+1) : b (k+1) ≤ b k := by
    apply referencewise_mono _ _ area _ T T
    intro j
    by_cases cut : j.val < k
    · simp only [A,replacedRefs,if_pos cut,if_pos (Nat.lt_succ_of_lt cut),Subset.rfl]
    · simp only [A,replacedRefs,if_neg cut]
      split <;> first | exact S.inside j | exact Subset.rfl
  have re (G F : Fin (m+1) → Body (m+3)) (eq : ∀ X Y, mixedQ G X Y=mixedQ F X Y) (f : ι → ℝ) :
      terminalEnergy G (area G) T (E f)=terminalEnergy F (area F) T (E f) ∧
      ∀ v, terminalError G (area G) T (E f) v=terminalError F (area F) T (E f) v := by
    simp only [terminalEnergy,terminalError,eq,form_of_equal_mixed_forms (area G) (area F) eq,
      moment_of_equal_mixed_forms (area G) (area F) eq,true_and,implies_true]
  have step (k : ℕ) (hk : k < m+1) (f) : ∃ g, U (k+1) g ≤ 9*U k f ∧
      ∀ v, J k f v ≤ 8*(b k/b (k+1))*U k f+2*(b k/b (k+1))*J (k+1) g v := by
    let i : Fin (m+1) := ⟨k,hk⟩
    obtain ⟨e,H,old,new,tail⟩ := adjacent_reference_rows C T i
    have eqO (X Y) : mixedQ (Fin.cons (C i) H) X Y=mixedQ (A k) X Y := old ▸ mixedQ_reindex (A k) e X Y
    have eqN (X Y) : mixedQ (Fin.cons T H) X Y=mixedQ (A (k+1)) X Y := new ▸ mixedQ_reindex (A (k+1)) e X Y
    have good (j) : S.good (H j) := by
      rcases tail j with h | ⟨l,h⟩
      · rw [h]; exact S.target
      · rw [h]; exact S.refs l
    obtain ⟨g,go,back⟩ := S.head_step area af areaL afL i H good ((eqN T T).symm ▸ pos (k+1)) f
    have ro := re _ _ eqO f
    have rn := re _ _ eqN g
    exact ⟨g,by simpa only [U,ro.1,rn.1] using go,fun v => by
      simpa only [J,U,b,ro.1,ro.2 v,rn.2 v,eqO T T,eqN T T] using back v⟩
  have last (f : ι → ℝ) : ∃ v, J (m+1) f v ≤ U (m+1) f := by
    dsimp only [J,U]
    rw [finish]
    simpa only [terminalError,terminalEnergy,areaFamily.form_body_body] using
      simplex_terminal_energy (m := m+1) (fun _ => T) (area _) T rays w basis hb supp (af _) axis (E f)
  have fit := telescoping_facet_fit (m+1) b U J pos mono (fun _ _ => Real.sqrt_nonneg _) step last x
  simpa only [J,U,b,start,finish] using fit

end AFEquality
