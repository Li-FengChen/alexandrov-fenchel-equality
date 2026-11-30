import AFEquality.FacetAbsoluteMoment
import AFEquality.SmoothCriterion4

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AFEquality
open supportDifferences

private abbrev B := standardBall4.val
abbrev tupleRefs4 (P : BodyTuple4) : Fin 2 → Body 4 := ![P.1,P.2.1]
abbrev pairArea4 (C D : Body 4) : areaFamily (m := 2) ![C,D] :=
  fun Z => ⟨_,actualMixedArea4_represents C D Z⟩
abbrev tupleSupportDiff4 (P : BodyTuple4) (a : ℝ) := ofBody P.2.2.1-a • ofBody P.2.2.2

/-- Normalized absolute residual, measured against an arbitrary fixed test body. -/
def axisFit4 (P : BodyTuple4) (a : ℝ) (T : Body 4) (v : Point 4) : ℝ :=
  (∫ u, |residual P.2.2.1 P.2.2.2 a v u| ∂actualMixedArea4 P.1 P.2.1 T)/4

def signedDiagonal4 (P : BodyTuple4) (a : ℝ) : ℝ :=
  let q := mixedQ (tupleRefs4 P)
  q P.2.2.1 P.2.2.1 - 2*a*q P.2.2.1 P.2.2.2 + a^2*q P.2.2.2 P.2.2.2

def axisDefect4 (P : BodyTuple4) (a : ℝ) (T : Body 4) : ℝ :=
  let q := mixedQ (tupleRefs4 P)
  2*(q P.2.2.1 T-a*q P.2.2.2 T)^2-q T T*signedDiagonal4 P a

theorem tupleMixedQ_continuous4 {X Y : BodyTuple4 → Body 4} (hX : Continuous X) (hY : Continuous Y) :
    Continuous (fun P => mixedQ (tupleRefs4 P) (X P) (Y P)) := by
  apply mixedQ_continuous (K := X) (L := Y) _ hX hY
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd

private theorem continuous_diag (a : ℝ) : Continuous (fun P => signedDiagonal4 P a) := by
  have x : Continuous (fun P : BodyTuple4 => P.2.2.1) := by fun_prop
  have y : Continuous (fun P : BodyTuple4 => P.2.2.2) := by fun_prop
  exact ((tupleMixedQ_continuous4 x x).sub (continuous_const.mul (tupleMixedQ_continuous4 x y))).add
    (continuous_const.mul (tupleMixedQ_continuous4 y y))

private theorem continuous_defect (a : ℝ) (T : Body 4) :
    Continuous (fun P => axisDefect4 P a T) := by
  have x : Continuous (fun P : BodyTuple4 => P.2.2.1) := by fun_prop
  have y : Continuous (fun P : BodyTuple4 => P.2.2.2) := by fun_prop
  have t : Continuous (fun _ : BodyTuple4 => T) := continuous_const
  exact (continuous_const.mul (((tupleMixedQ_continuous4 x t).sub (continuous_const.mul
    (tupleMixedQ_continuous4 y t))).pow 2)).sub ((tupleMixedQ_continuous4 t t).mul (continuous_diag a))

theorem axisFit4_eq_moment (P : BodyTuple4) (a : ℝ) (T : Body 4) (v : Point 4) :
    axisFit4 P a T v = areaFamily.moment (tupleRefs4 P) (pairArea4 P.1 P.2.1) T
      (absVal (tupleSupportDiff4 P a-ofBody (pointBody v))) := by
  have e := (existsUnique_mixedArea4 P.1 P.2.1 T).unique ((pairArea4 P.1 P.2.1 T).choose_spec)
    (actualMixedArea4_represents P.1 P.2.1 T)
  change _ = (∫ u, |supportFn P.2.2.1 u-a*supportFn P.2.2.2 u-supportFn (pointBody v) u|
    ∂(pairArea4 P.1 P.2.1 T).choose)/(2+2:ℕ)
  simp only [e,point_support]; rfl

theorem tuple_form_diagonal4 (P : BodyTuple4) (a : ℝ) :
    areaFamily.form (tupleRefs4 P) (pairArea4 P.1 P.2.1) (tupleSupportDiff4 P a) (tupleSupportDiff4 P a) = signedDiagonal4 P a := by
  simp only [tupleSupportDiff4,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,areaFamily.form_body_body,signedDiagonal4,mixedQ_comm (tupleRefs4 P) P.2.2.2 P.2.2.1]
  ring

/-- Change the test measure for the same translation. There is no bound on v. -/
theorem axisFit4_change (P : BodyTuple4) (a : ℝ) (T U : Body 4) (v : Point 4)
    (af : ∀ X Y, mixedQ (tupleRefs4 P) X X*mixedQ (tupleRefs4 P) Y Y ≤ (mixedQ (tupleRefs4 P) X Y)^2)
    (pos : 0 < mixedQ (tupleRefs4 P) T T) :
    let q := mixedQ (tupleRefs4 P)
    (axisFit4 P a U v)^2 ≤
      (2*(axisFit4 P a T v)^2/q T T-signedDiagonal4 P a)*(2*(q U T)^2/q T T-q U U) := by
  dsimp only
  rw [axisFit4_eq_moment,axisFit4_eq_moment,←tuple_form_diagonal4 P a]
  simpa only [areaFamily.diagonal_sub_point] using
    (areaFamily.absolute_moment_of_AF (tupleRefs4 P) (pairArea4 P.1 P.2.1) af T U pos (tupleSupportDiff4 P a-ofBody (pointBody v)))

/-- For proportional limiting measures, a fixed-axis estimate on a single
approximating sequence implies convergence of its fitted translations and
one translation on the whole support of the limiting ball-test measure. -/
theorem fixed_axis_radical_limit4 {P : BodyTuple4} {Pj : ℕ → BodyTuple4}
    (lim : Tendsto Pj atTop (𝓝 P))
    (hc : (interior (P.1 : Set (Point 4))).Nonempty)
    (hd : (interior (P.2.1 : Set (Point 4))).Nonempty)
    (a : ℝ) (rad : ∀ Z, mixedQ (tupleRefs4 P) P.2.2.1 Z = a*mixedQ (tupleRefs4 P) P.2.2.2 Z)
    (T : Body 4) (pos : 0 < mixedQ (tupleRefs4 P) T T) (M : ℝ) (v : ℕ → Point 4)
    (af : ∀ᶠ j in atTop, ∀ X Y, mixedQ (tupleRefs4 (Pj j)) X X * mixedQ (tupleRefs4 (Pj j)) Y Y ≤
      (mixedQ (tupleRefs4 (Pj j)) X Y)^2)
    (fit : ∀ᶠ j in atTop, axisFit4 (Pj j) a T (v j) ≤
      M*mixedQ (tupleRefs4 (Pj j)) T T*Real.sqrt (axisDefect4 (Pj j) a T)) :
    ∃ w, fits P.2.2.1 P.2.2.2 (actualMixedArea4 P.1 P.2.1 B) a w ∧
      Tendsto v atTop (𝓝 w) := by
  have dz : signedDiagonal4 P a = 0 := by
    dsimp only [signedDiagonal4]; rw [rad P.2.2.1,mixedQ_comm (tupleRefs4 P) P.2.2.2 P.2.2.1,rad P.2.2.2]; ring
  have ez : axisDefect4 P a T = 0 := by simp [axisDefect4,dz,rad T]
  have along (X Y : Body 4) :
      Tendsto (fun j => mixedQ (tupleRefs4 (Pj j)) X Y) atTop (𝓝 (mixedQ (tupleRefs4 P) X Y)) :=
    ((tupleMixedQ_continuous4 (continuous_const (y := X)) (continuous_const (y := Y))).tendsto P).comp lim
  have d := ((continuous_diag a).tendsto P).comp lim
  have e := ((continuous_defect a T).tendsto P).comp lim
  rw [dz] at d
  rw [ez] at e
  have nn (A : Body 4) (j : ℕ) : 0 ≤ axisFit4 (Pj j) a A (v j) :=
    div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)
  have small : Tendsto (fun j => axisFit4 (Pj j) a T (v j)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (nn T)) fit
    simpa using (tendsto_const_nhds (x := M) |>.mul (along T T) |>.mul (Real.continuous_sqrt.continuousAt.tendsto.comp e))
  have ppos := (along T T).eventually (lt_mem_nhds pos)
  have bound := af.and ppos |>.mono fun j h => axisFit4_change (Pj j) a T B (v j) h.1 h.2
  have first := (((tendsto_const_nhds (x := (2:ℝ))).mul (small.pow 2)).div (along T T) pos.ne').sub d
  have last := (((tendsto_const_nhds (x := (2:ℝ))).mul ((along B T).pow 2)).div (along T T) pos.ne').sub (along B B)
  have sqsmall : Tendsto (fun j => (axisFit4 (Pj j) a B (v j))^2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) bound
    simpa using first.mul last
  have balls : Tendsto (fun j => axisFit4 (Pj j) a B (v j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_sq (nn B _),Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp sqsmall
  apply common_fit_limit4 hc hd lim.fst_nhds lim.snd_nhds.fst_nhds
    lim.snd_nhds.snd_nhds.fst_nhds lim.snd_nhds.snd_nhds.snd_nhds a v
  convert (tendsto_const_nhds (x := (4:ℝ))).mul balls using 1
  · ext j
    change _ = 4*((∫ u, |residual _ _ a (v j) u| ∂actualMixedArea4 _ _ B)/4)
    ring_nf
    rfl
  · simp

/-- Measure-proportional version of the fixed-axis passage. -/
theorem fixed_axis_quantitative_limit4 {P : BodyTuple4} {Pj : ℕ → BodyTuple4}
    (lim : Tendsto Pj atTop (𝓝 P))
    (hc : (interior (P.1 : Set (Point 4))).Nonempty)
    (hd : (interior (P.2.1 : Set (Point 4))).Nonempty)
    (a : ℝ) (ha : 0 ≤ a)
    (prop : actualMixedArea4 P.1 P.2.1 P.2.2.1 =
      ENNReal.ofReal a • actualMixedArea4 P.1 P.2.1 P.2.2.2)
    (T : Body 4) (pos : 0 < mixedQ (tupleRefs4 P) T T) (M : ℝ) (v : ℕ → Point 4)
    (af : ∀ᶠ j in atTop, ∀ X Y, mixedQ (tupleRefs4 (Pj j)) X X * mixedQ (tupleRefs4 (Pj j)) Y Y ≤
      (mixedQ (tupleRefs4 (Pj j)) X Y)^2)
    (fit : ∀ᶠ j in atTop, axisFit4 (Pj j) a T (v j) ≤
      M*mixedQ (tupleRefs4 (Pj j)) T T*Real.sqrt (axisDefect4 (Pj j) a T)) :
    ∃ w, fits P.2.2.1 P.2.2.2 (actualMixedArea4 P.1 P.2.1 B) a w ∧
      Tendsto v atTop (𝓝 w) :=
  fixed_axis_radical_limit4 lim hc hd a
    (radical_of_proportional_measures4 P.1 P.2.1 P.2.2.1 P.2.2.2 a ha prop) T pos M v af fit

end AFEquality
