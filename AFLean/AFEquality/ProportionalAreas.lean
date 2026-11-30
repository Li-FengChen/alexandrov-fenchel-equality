import AFEquality.EuclideanLoritz

open MeasureTheory Set
open scoped BigOperators Topology NNReal ENNReal
noncomputable section
namespace AFEquality
open supportDifferences

/-- The prescribed scale of two proportional mixed area measures also
works for one common translation on the entire mixed area support.
No positivity of the mixed volume of K with L is assumed. -/
theorem proportional_areas_common_translation {m : ℕ}
    (C : Fin m → Body (m+2)) (K L : Body (m+2))
    (full : ∀ i,(interior (C i : Set (Point (m+2)))).Nonempty)
    (a : ℝ≥0)
    (equal : euclideanMixedArea C K=a • euclideanMixedArea C L) :
    ∃ v : Point (m+2),∀ u ∈ measureSupport (euclideanMixedArea C (euclideanBall (m+2))),
      supportFn K u=(a:ℝ)*supportFn L u+dot v u.val := by
  let B := euclideanBall (m+2)
  let Y := (a:ℝ) • L
  let rep := all_euclidean_area_families m C
  have add (U V T : Body (m+2)) : mixedQ C (U+V) T=mixedQ C U T+mixedQ C V T := by
    simp only [←areaFamily.form_body_body C rep,ofBody_add,map_add,LinearMap.add_apply]
  have add' (T U V : Body (m+2)) : mixedQ C T (U+V)=mixedQ C T U+mixedQ C T V := by
    rw [mixedQ_comm C T,add,mixedQ_comm C U T,mixedQ_comm C V T]
  have radial (T : Body (m+2)) : mixedQ C K T=mixedQ C Y T := by
    have i := (euclideanMixedArea_spec C K).2 T
    rw [equal] at i
    change (∫ u,supportFn T u ∂((a:ℝ≥0∞) • euclideanMixedArea C L))=_ at i
    rw [integral_smul_measure,(euclideanMixedArea_spec C L).2] at i
    change (a:ℝ)*(((m+2:ℕ):ℝ)*mixedQ C T L)=((m+2:ℕ):ℝ)*mixedQ C T K at i
    have scale : mixedQ C Y T=(a:ℝ)*mixedQ C L T := by
      have support : ofBody Y=(a:ℝ) • ofBody L := ofBody_scale L (a.property : (0:ℝ)≤(a:ℝ))
      rw [←areaFamily.form_body_body C rep Y T,support,map_smul,LinearMap.smul_apply,smul_eq_mul,areaFamily.form_body_body]
    rw [scale,mixedQ_comm C L T,mixedQ_comm C K T]
    have pos : 0<((m+2:ℕ):ℝ) := by positivity
    apply (mul_right_inj' pos.ne').mp
    linarith only [i]
  have ballFull : (interior (B : Set (Point (m+2)))).Nonempty := (ball_point_zero_branch m).1
  have bb := positive_full_mixed (all_euclidean_area_families m) C B B full ballFull ballFull
  have nz (T U : Body (m+2)) := areaFamily.nonneg_body C rep T U
  have yb : 0<mixedQ C (Y+B) B := by rw [add]; exact add_pos_of_nonneg_of_pos (nz ..) bb
  have yr : 0<mixedQ C (Y+B) (Y+B) := by rw [add']; exact add_pos_of_nonneg_of_pos (nz ..) yb
  have rad (T) : mixedQ C (K+B) T=mixedQ C (Y+B) T := by rw [add,add,radial]
  have off := rad (Y+B)
  have self : mixedQ C (K+B) (K+B)=mixedQ C (Y+B) (Y+B) := by
    rw [rad,mixedQ_comm C (Y+B),off]
  have eq : (mixedQ C (K+B) (Y+B))^2=mixedQ C (K+B) (K+B)*mixedQ C (Y+B) (Y+B) := by
    rw [off,self,pow_two]
  obtain ⟨b,v,_,h⟩ := (loritz_positive_actual C (K+B) (Y+B) full (off ▸ yr)).mp eq
  let μ := euclideanMixedArea C B
  have fit : fits (K+B) (Y+B) μ b v := by
    intro u hu; unfold residual; linarith only [h u hu]
  have T : TestMeasure C μ B := ⟨μ,ae_on_support μ,euclideanMixedArea_spec C B⟩
  have factor := pairFromFit fit T
  rw [rad] at factor
  have one : b=1 := by nlinarith only [factor,yb]
  refine ⟨v,?_⟩
  intro u hu
  have e := h u hu
  dsimp only [Y] at e
  rw [support_add_body,support_add_body,support_scale_body L (a:ℝ) a.property,one,one_mul] at e
  linarith only [e]

end AFEquality
