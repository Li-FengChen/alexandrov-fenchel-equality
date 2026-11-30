import AFEquality.Rectangles

open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace AFEquality

/-- The four-dimensional box [0,t] × [0,1]³. When t>0 it is full dimensional. -/
def edge4 (t : ℝ) : Point 4 := Fin.cons t (fun _ => 1)

theorem edge4_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ edge4 t := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ht
  · change (0 : ℝ) ≤ 1
    norm_num

def box4 (t : ℝ) (ht : 0 ≤ t) : Body 4 := rect (edge4 t) (edge4_nonneg t ht)

theorem boxVolume {n : ℕ} (a : Point n) (ha : 0 ≤ a) :
    realVolume (rect a ha) = ∏ i, a i := by
  change (volume (Icc (0 : Point n) a)).toReal = _
  rw [Real.volume_Icc_pi_toReal ha]
  simp

/-- Genuine Euclidean mixed volume of four boxes; C and D can be different. -/
theorem mixed4_boxes (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    mixedQ (m := 2) ![box4 c hc,box4 d hd] (box4 a ha) (box4 b hb) = (a+b+c+d)/4 := by
  have hsub : (Finset.univ : Finset (Fin 2)).powerset =
      {∅, {0}, {1}, {0,1}} := by decide
  have h0 : realVolume (0 : Body 4) = 0 := by
    change (volume ({0} : Set (Point 4))).toReal = 0
    simp
  unfold mixedQ
  rw [hsub]
  simp (disch := decide) [Finset.sum_insert, box4, rect_add, boxVolume, edge4, Fin.prod_univ_succ, h0, Nat.factorial]
  ring

theorem fourDimensional_deficit (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    let C : Fin 2 → Body 4 := ![box4 c hc,box4 d hd]
    let K := box4 a ha
    let L := box4 b hb
    mixedQ C K L^2 - mixedQ C K K * mixedQ C L L = (a-b)^2/16 := by
  dsimp only
  rw [mixed4_boxes,mixed4_boxes,mixed4_boxes]
  ring

theorem fourDimensional_equality_iff (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    let C : Fin 2 → Body 4 := ![box4 c hc,box4 d hd]
    let K := box4 a ha
    let L := box4 b hb
    mixedQ C K L^2 = mixedQ C K K * mixedQ C L L ↔ a = b := by
  dsimp only
  have h := fourDimensional_deficit a b c d ha hb hc hd
  dsimp only at h
  constructor
  · intro e
    rw [e,sub_self] at h
    nlinarith [sq_nonneg (a-b)]
  · intro e
    subst b
    ring

end AFEquality
