import AFEquality.FitLimit4
import AFEquality.OuterApproximation4

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AFEquality

private abbrev B := standardBall4.val
abbrev BodyTuple4 := Body 4 × Body 4 × Body 4 × Body 4

/-- The polynomial q(B,B) N_{q,B}(h_K-a h_L)^2, with no division by
a potentially small mixed volume. Tuple order is (C,D,K,L). -/
def radicalDefect4 (a : ℝ) (T : BodyTuple4) : ℝ :=
  let q := mixedQ (m := 2) ![T.1,T.2.1]
  let K := T.2.2.1
  let L := T.2.2.2
  2*(q K B-a*q L B)^2-q B B*(q K K-2*a*q K L+a^2*q L L)

theorem radicalDefect4_continuous (a : ℝ) : Continuous (radicalDefect4 a) := by
  let refs := fun T : BodyTuple4 => ![T.1,T.2.1]
  have cr (i : Fin 2) : Continuous (fun T => refs T i) := by
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
  have cq {X Y : BodyTuple4 → Body 4} (hx : Continuous X) (hy : Continuous Y) :
      Continuous (fun t => mixedQ (refs t) (X t) (Y t)) := mixedQ_continuous cr hx hy
  have hK : Continuous (fun T : BodyTuple4 => T.2.2.1) := by fun_prop
  have hL : Continuous (fun T : BodyTuple4 => T.2.2.2) := by fun_prop
  have hB : Continuous (fun _ : BodyTuple4 => B) := continuous_const
  exact (continuous_const.mul (((cq hK hB).sub (continuous_const.mul (cq hL hB))).pow 2)).sub
    ((cq hB hB).mul (((cq hK hK).sub (continuous_const.mul (cq hK hL))).add
      (continuous_const.mul (cq hL hL))))

/-- Proportionality is equality of actual Borel measures with the positive
real scaling represented in ENNReal. All test bodies are allowed. -/
theorem radical_of_proportional_measures4 (C D K L : Body 4) (a : ℝ) (ha : 0 ≤ a)
    (prop : actualMixedArea4 C D K = ENNReal.ofReal a • actualMixedArea4 C D L)
    (Z : Body 4) : mixedQ (m := 2) ![C,D] K Z = a*mixedQ ![C,D] L Z := by
  have h := (actualMixedArea4_represents C D K).2 Z
  rw [prop,integral_smul_measure,ENNReal.toReal_ofReal ha,smul_eq_mul,
    (actualMixedArea4_represents C D L).2] at h
  rw [mixedQ_comm _ K Z,mixedQ_comm _ L Z]
  norm_num at h
  linarith only [h]

theorem radicalDefect4_eq_zero (C D K L : Body 4) (a : ℝ)
    (rad : ∀ Z : Body 4, mixedQ (m := 2) ![C,D] K Z = a*mixedQ ![C,D] L Z) :
    radicalDefect4 a (C,D,K,L) = 0 := by
  change 2*(mixedQ _ K B-a*mixedQ _ L B)^2-mixedQ _ B B*
    (mixedQ _ K K-2*a*mixedQ _ K L+a^2*mixedQ _ L L)=0
  rw [rad B,rad K,mixedQ_comm _ L K,rad L]
  ring

/-- C-infinity support off zero and positive definite tangential Hessian. -/
def regularBody4 (X : Body 4) : Prop :=
  ∃ T : C2Body4, T.val=X ∧ smoothSupport4 X ∧ ∀ u, (T.H u).PosDef

private theorem regular_sequence (X : Body 4) :
    ∃ s : ℕ → Body 4, Tendsto s atTop (𝓝 X) ∧ ∀ j, regularBody4 (s j) := by
  obtain ⟨T,_,_,lim,h⟩ := outer_approximation4 X
  exact ⟨fun j => (T j).val,lim,fun j => ⟨T j,rfl,(h j).2.2.2⟩⟩

/-- For proportional mixed areas a local error modulus on smooth,
positive-curvature tuples alone suffices. No bound on equators, integrals
at the limit, or translation vectors is assumed. -/
theorem fit_of_local_smooth_modulus4 (C D K L : Body 4)
    (hc : (interior (C : Set (Point 4))).Nonempty)
    (hd : (interior (D : Set (Point 4))).Nonempty)
    (a : ℝ) (ha : 0 ≤ a)
    (prop : actualMixedArea4 C D K = ENNReal.ofReal a • actualMixedArea4 C D L)
    (ω : ℝ → ℝ) (zero : Tendsto ω (𝓝 0) (𝓝 0))
    (estimate : ∀ᶠ T : BodyTuple4 in 𝓝 (C,D,K,L),
      regularBody4 T.1 → regularBody4 T.2.1 → regularBody4 T.2.2.1 → regularBody4 T.2.2.2 →
      ∃ v, fitError4 T.1 T.2.1 T.2.2.1 T.2.2.2 a v ≤ ω (radicalDefect4 a T)) :
    ∃ w, fits K L (actualMixedArea4 C D B) a w := by
  obtain ⟨Cj,c,sc⟩ := regular_sequence C
  obtain ⟨Dj,d,sd⟩ := regular_sequence D
  obtain ⟨Kj,x,sx⟩ := regular_sequence K
  obtain ⟨Lj,y,sy⟩ := regular_sequence L
  let T := fun j => (Cj j,Dj j,Kj j,Lj j)
  have lim : Tendsto T atTop (𝓝 (C,D,K,L)) := c.prodMk_nhds (d.prodMk_nhds (x.prodMk_nhds y))
  have z := radicalDefect4_eq_zero C D K L a (radical_of_proportional_measures4 C D K L a ha prop)
  have limE := ((radicalDefect4_continuous a).tendsto _).comp lim
  rw [z] at limE
  have all := (lim.eventually estimate).mono fun j h => h (sc j) (sd j) (sx j) (sy j)
  obtain ⟨N,hN⟩ := eventually_atTop.mp all
  choose v hv using fun j : ℕ => hN (j+N) (Nat.le_add_left N j)
  have tail := tendsto_add_atTop_nat N
  apply (common_fit_iff_approx4 hc hd (c.comp tail) (d.comp tail) (x.comp tail) (y.comp tail) a).mpr
  refine ⟨v,?_⟩
  exact squeeze_zero (fun _ => fitError4_nonneg ..) hv ((zero.comp limE).comp tail)

end AFEquality
