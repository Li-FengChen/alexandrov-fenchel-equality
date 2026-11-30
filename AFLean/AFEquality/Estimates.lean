import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Checked scalar estimates used in Sections 2--5. Real, rather than floating-point,
arithmetic is used throughout. The spectral theorem is not assumed by the arithmetic. -/
noncomputable section
namespace AFEquality

/-- Squared Schwarz inequality (4) after splitting off the one positive direction.
The Gram inequality on the negative summand is an explicit hypothesis. -/
theorem lorentzSchwarz (a b x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hg : z^2 ≤ x*y) : (a*b-z)^2 ≤ (a^2+x)*(b^2+y) := by
  rcases eq_or_lt_of_le hy with h | h
  · have hz : z = 0 := by nlinarith [sq_nonneg z]
    rw [← h, hz]
    nlinarith [mul_nonneg hx (sq_nonneg b)]
  · by_contra! hn
    have bad := mul_pos h (sub_pos.mpr hn)
    have pos := mul_nonneg (show 0 ≤ b^2+y by positivity) (sub_nonneg.mpr hg)
    nlinarith only [bad, pos, sq_nonneg (a*y+b*z)]

/-- Scalar version of the change of direction (5). -/
theorem changeDirection (s ss v u t : ℝ) (hu : 0 < u)
    (hm : s^2 ≤ v*t) (hd : -ss ≤ v) :
    2*s^2/u-ss ≤ (1+2*t/u)*v := by
  calc
    _ ≤ 2*(v*t)/u + v := by
      rw [sub_eq_add_neg]
      exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) hu.le) hd
    _ = _ := by ring

/-- Energy and squared operator energy of a mode retained in [-1,0]. -/
def retained (l w : ℝ) : ℝ := if -1 ≤ l ∧ l ≤ 0 then l^2*w else 0

/-- L² mass of a discarded mode. The unique positive eigenvalue is 1. -/
def discarded (l w : ℝ) : ℝ := if -1 ≤ l ∧ l ≤ 0 then 0 else w

theorem modeBounds (l w : ℝ) (hw : 0 ≤ w) (hl : l = 1 ∨ l ≤ 0) :
    0 ≤ retained l w ∧ retained l w ≤ |l| *w ∧
    0 ≤ discarded l w ∧ discarded l w ≤ |l| *w := by
  by_cases h : -1 ≤ l ∧ l ≤ 0
  · rw [retained, discarded, if_pos h, if_pos h, abs_of_nonpos h.2]
    have hsq : l^2 ≤ -l := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ l+1 by linarith [h.1]) h.2]
    exact ⟨by positivity, mul_le_mul_of_nonneg_right hsq hw, le_rfl, mul_nonneg (neg_nonneg.mpr h.2) hw⟩
  · rw [retained, discarded, if_neg h, if_neg h]
    have h1 : 1 ≤ |l| := by
      rcases hl with he | he
      · simp [he]
      · rw [abs_of_nonpos he]
        have hlt : l < -1 := lt_of_not_ge (fun hge => h ⟨hge,he⟩)
        linarith
    exact ⟨le_rfl, by positivity, hw, by simpa using mul_le_mul_of_nonneg_right h1 hw⟩

/-- Infinite sums, including eigenvalues accumulating arbitrarily near 0. -/
theorem spectralTruncation {ι : Type*} (l w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hl : ∀ i, l i = 1 ∨ l i ≤ 0) (hs : Summable (fun i => |l i| *w i)) :
    (∑' i, retained (l i) (w i)) ≤ (∑' i, |l i| *w i) ∧
    (∑' i, discarded (l i) (w i)) ≤ (∑' i, |l i| *w i) := by
  have h := fun i => modeBounds (l i) (w i) (hw i) (hl i)
  have hr := Summable.of_nonneg_of_le (fun i => (h i).1) (fun i => (h i).2.1) hs
  have he := Summable.of_nonneg_of_le (fun i => (h i).2.2.1) (fun i => (h i).2.2.2) hs
  exact ⟨hr.tsum_le_tsum (fun i => (h i).2.1) hs,
    he.tsum_le_tsum (fun i => (h i).2.2.2) hs⟩

/-- Forward and reverse constants in Lemma 5, with the form divided by
the volume of the unit ball. Input inequalities correspond respectively
to (13), the integrated (10), (4), (5), (7) and the L¹ triangle inequality.
The variables for the reverse direction are evaluated at any one fixed linear fit. -/
theorem replacementEstimates (C d oldQ newQ ag mix newNorm mass newMass pNorm pR : ℝ)
    (hC : 1 ≤ C) (hd : 0 ≤ d) (hOld : -d^2 ≤ oldQ) (hAg : ag ≤ d^2)
    (hBochner : oldQ-newQ ≤ ag) (hMix : |mix| ≤ C*d)
    (hNew : newNorm ≤ C*Real.sqrt (2*mix^2-newQ))
    (hI : 0 ≤ newMass)
    (hP : pNorm ≤ Real.sqrt (2*newMass^2-newQ)) (hR : pR ≤ C*pNorm)
    (hTri : mass ≤ C*d+pR) :
    -2*d^2 ≤ newQ ∧ newNorm ≤ (2*C*(C+1))*d ∧ mass ≤ 3*C*(newMass+d) := by
  have hC0 : 0 ≤ C := by linarith
  have hQ : -2*d^2 ≤ newQ := by linarith
  have hmixSq : mix^2 ≤ (C*d)^2 := by
    have h' := mul_self_le_mul_self (abs_nonneg mix) hMix
    simpa [← sq, sq_abs] using h'
  have rootBound (x y : ℝ) (hy : 0 ≤ y) (hxy : x ≤ y^2) : Real.sqrt x ≤ y := by
    calc
      _ ≤ Real.sqrt (y^2) := Real.sqrt_le_sqrt hxy
      _ = y := Real.sqrt_sq hy
  have h1 : Real.sqrt (2*mix^2-newQ) ≤ 2*(C+1)*d := by
    apply rootBound _ _ (by positivity)
    nlinarith only [hQ, hmixSq, sq_nonneg (C*d), sq_nonneg d,
      mul_nonneg hC0 (sq_nonneg d)]
  have h2 : Real.sqrt (2*newMass^2-newQ) ≤ 2*(newMass+d) := by
    apply rootBound _ _ (by positivity)
    nlinarith only [hQ, sq_nonneg newMass, sq_nonneg d, mul_nonneg hI hd]
  refine ⟨hQ, hNew.trans ?_, hTri.trans ?_⟩
  · calc
      _ ≤ C*(2*(C+1)*d) := mul_le_mul_of_nonneg_left h1 hC0
      _ = _ := by ring
  · have hu := hR.trans (mul_le_mul_of_nonneg_left (hP.trans h2) hC0)
    nlinarith only [hu, mul_nonneg hC0 hI]

/-- Finite backwards iteration of (11)--(12). The terminal witness v is
returned unchanged; no compactness or convergence of per-step fits is assumed. -/
theorem commonFit {V : Type*} (m : ℕ) (energy : ℕ → ℝ) (err : ℕ → V → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (forward : ∀ i < m, energy (i+1) ≤ C*energy i)
    (reverse : ∀ i < m, ∀ v, err i v ≤ C*(energy i+err (i+1) v))
    (v : V) (A : ℝ) (hA : 0 ≤ A) (last : err m v ≤ A*energy m) :
    ∃ D : ℝ, 0 ≤ D ∧ err 0 v ≤ D*energy 0 ∧
      D = (fun x : ℝ => C*(1+x*C))^[m] A := by
  induction m generalizing A with
  | zero => exact ⟨A, hA, last, rfl⟩
  | succ m ih =>
    have hnext : err m v ≤ (C*(1+A*C))*energy m := by
      have hE := mul_le_mul_of_nonneg_left (forward m (Nat.lt_succ_self m)) hA
      calc
        err m v ≤ C*(energy m+err (m+1) v) := reverse m (Nat.lt_succ_self m) v
        _ ≤ C*(energy m+A*(C*energy m)) :=
          mul_le_mul_of_nonneg_left (add_le_add_left (last.trans hE) _) hC
        _ = _ := by ring
    obtain ⟨D,hD,hbound,heq⟩ := ih (fun i hi => forward i (Nat.lt_succ_of_lt hi))
      (fun i hi => reverse i (Nat.lt_succ_of_lt hi)) (C*(1+A*C)) (by positivity) hnext
    exact ⟨D,hD,hbound,by simpa [Function.iterate_succ_apply] using heq⟩

/-- Exact normalization in Section 6. -/
theorem normalizeEquality (kk kl ll : ℝ) (hkl : 0 < kl) (hll : 0 < ll)
    (heq : kl^2 = kk*ll) :
    0 < kl/ll ∧ kl-(kl/ll)*ll = 0 ∧ kk-2*(kl/ll)*kl+(kl/ll)^2*ll=0 := by
  refine ⟨div_pos hkl hll, ?_, ?_⟩
  · field_simp
  · field_simp [ne_of_gt hll]
    nlinarith [heq]

end AFEquality
