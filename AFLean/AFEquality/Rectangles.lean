import AFEquality.Geometry

open MeasureTheory Set
open scoped BigOperators Pointwise
noncomputable section
namespace AFEquality

/-- A family where the mixed volume can be evaluated without any analytic
interface: closed, origin-anchored rectangles in the Euclidean plane. -/
def rect {n : ℕ} (a : Point n) (ha : 0 ≤ a) : Body n :=
  ⟨Icc 0 a, convex_Icc _ _, isCompact_Icc, ⟨0, le_rfl, ha⟩⟩

theorem rect_add {n : ℕ} (a b : Point n) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rect a ha + rect b hb = rect (a+b) (add_nonneg ha hb) := by
  ext z
  change (∃ x ∈ Icc (0 : Point n) a, ∃ y ∈ Icc (0 : Point n) b, x+y=z) ↔ z ∈ Icc 0 (a+b)
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨add_nonneg hx.1 hy.1, add_le_add hx.2 hy.2⟩
  · intro hz
    let x : Point n := fun i => min (z i) (a i)
    refine ⟨x, ⟨fun i => le_min (hz.1 i) (ha i), fun i => min_le_right _ _⟩, z-x, ⟨?_,?_⟩, ?_⟩
    · intro i
      exact sub_nonneg.mpr (min_le_left _ _)
    · intro i
      change z i - min (z i) (a i) ≤ b i
      rcases le_total (z i) (a i) with hh | hh
      · simpa [min_eq_left hh] using hb i
      · rw [min_eq_right hh]
        have hi : z i ≤ a i+b i := hz.2 i
        linarith
    · ext i
      change x i + (z i - x i) = z i
      ring

theorem rect_volume (a : Point 2) (ha : 0 ≤ a) :
    realVolume (rect a ha) = a 0 * a 1 := by
  change (volume (Icc (0 : Point 2) a)).toReal = _
  rw [Real.volume_Icc_pi_toReal ha]
  simp [Fin.prod_univ_two]

theorem rect_mixed (a b : Point 2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (C : Fin 0 → Body 2) :
    mixedQ C (rect a ha) (rect b hb) = (a 0*b 1+a 1*b 0)/2 := by
  have h0 : realVolume (0 : Body 2) = 0 := by
    change (volume ({0} : Set (Point 2))).toReal = 0
    simp
  simp [mixedQ, h0, rect_add, rect_volume, Nat.factorial, Finset.univ_eq_empty]
  ring

/-- Exact formula for the deficit, for actual rectangles and the very same
mixedQ as in PaperTheorem. No mixed-volume or spectral hypothesis. -/
theorem rect_deficit (a b : Point 2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (C : Fin 0 → Body 2) :
    let K := rect a ha
    let L := rect b hb
    (mixedQ C K L)^2 - mixedQ C K K * mixedQ C L L =
      (a 0*b 1-a 1*b 0)^2/4 := by
  dsimp only
  rw [rect_mixed, rect_mixed, rect_mixed]
  ring

theorem rect_equality_iff (a b : Point 2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (C : Fin 0 → Body 2) :
    let K := rect a ha
    let L := rect b hb
    ((mixedQ C K L)^2 = mixedQ C K K*mixedQ C L L) ↔ a 0*b 1=a 1*b 0 := by
  dsimp only
  have h := rect_deficit a b ha hb C
  dsimp only at h
  constructor
  · intro e
    rw [e,sub_self] at h
    nlinarith [sq_nonneg (a 0*b 1 - a 1*b 0)]
  · intro e
    rw [e,sub_self] at h
    linarith

end AFEquality
