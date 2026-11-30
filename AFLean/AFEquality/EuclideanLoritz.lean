import AFEquality.AllFiniteAreas

open MeasureTheory Set
open scoped BigOperators Topology
noncomputable section
namespace AFEquality

/-- The unique finite positive Euclidean mixed area representing the
Lebesgue mixed volume in each dimension n>=2. -/
def euclideanMixedArea {m : ℕ} (C : Fin m → Body (m+2)) (Z : Body (m+2)) : Measure (Dir (m+2)) :=
  (all_euclidean_area_families m C Z).choose

theorem euclideanMixedArea_spec {m : ℕ} (C : Fin m → Body (m+2)) (Z : Body (m+2)) :
    representsArea C Z (euclideanMixedArea C Z) :=
  (all_euclidean_area_families m C Z).choose_spec

theorem euclideanMixedArea_unique {m : ℕ} (C : Fin m → Body (m+2)) (Z : Body (m+2))
    {μ : Measure (Dir (m+2))} (h : representsArea C Z μ) : μ=euclideanMixedArea C Z :=
  representsArea_unique (euclideanBall_isUnit _) h (euclideanMixedArea_spec C Z)

/-- The closed geometric equality theorem at the actual Euclidean ball
and the actual positive mixed area measure for all n>=2. -/
theorem loritz_positive_actual {m : ℕ} (C : Fin m → Body (m+2)) (K L : Body (m+2))
    (full : ∀ i,(interior (C i : Set (Point (m+2)))).Nonempty) (pos : 0<mixedQ C K L) :
    (mixedQ C K L)^2=mixedQ C K K*mixedQ C L L ↔
      ∃ (a : ℝ) (v : Point (m+2)),0<a ∧
        ∀ u ∈ measureSupport (euclideanMixedArea C (euclideanBall (m+2))),
          supportFn K u=a*supportFn L u+dot v u.val := by
  have H := paper_unconditional m C (euclideanBall (m+2)) K L _ full (euclideanBall_isUnit _)
    (euclideanMixedArea_spec ..) pos
  refine H.trans ?_
  constructor <;> rintro ⟨a,v,ha,h⟩ <;> refine ⟨a,v,ha,fun u hu => ?_⟩
  · have e := h u hu; unfold residual at e; linarith
  · unfold residual; linarith only [h u hu]

/-- If the printed version only requires dim K>0 and allows the other
test body to be a point, the implication from equality to fitting fails.
The ball has nonempty interior; all reference bodies are also unit balls. -/
theorem ball_point_zero_branch (m : ℕ) :
    let B := euclideanBall (m+2)
    let C : Fin m → Body (m+2) := fun _ => B
    let P : Body (m+2) := pointBody 0
    (interior (B : Set (Point (m+2)))).Nonempty ∧
    mixedQ C B P=0 ∧ (mixedQ C B P)^2=mixedQ C B B*mixedQ C P P ∧
    ¬∃ (a : ℝ) (v : Point (m+2)),0<a ∧ fits B P (euclideanMixedArea C B) a v := by
  let B := euclideanBall (m+2)
  let C : Fin m → Body (m+2) := fun _ => B
  let P : Body (m+2) := pointBody 0
  let μ := euclideanMixedArea C B
  let S : Set (Point (m+2)) := {x | dot x x<1}
  have op : IsOpen S := isOpen_lt (continuous_finset_sum _ (fun i _ => (continuous_apply i).mul (continuous_apply i))) continuous_const
  have zero : (0 : Point (m+2)) ∈ S := by simp [S,dot]
  have inB : S ⊆ (B : Set (Point (m+2))) := fun x hx => (euclideanBall_isUnit _ x).mpr (le_of_lt hx)
  have interiorB : (interior (B : Set (Point (m+2)))).Nonempty :=
    ⟨0,interior_mono inB (op.interior_eq.symm ▸ zero)⟩
  have volpos : 0<realVolume B := ENNReal.toReal_pos (measure_mono inB |>.trans_lt' (op.measure_pos volume ⟨0,zero⟩)).ne' B.isCompact.measure_ne_top
  have mixed : mixedQ C B P=0 := (mixedQ_comm C B P).trans (mixedQ_point C B 0)
  refine ⟨interiorB,mixed,?_,?_⟩
  · change (mixedQ C B P)^2=mixedQ C B B*mixedQ C P P
    rw [mixed,mixedQ_point]; ring
  · rintro ⟨a,v,_,fit⟩
    have rep := euclideanMixedArea_spec C B
    have ae : supportFn B =ᵐ[μ] fun u => dot v u.val := by
      filter_upwards [ae_on_support μ] with u hu
      have h := fit u hu
      change supportFn B u-a*supportFn (pointBody 0) u-dot v u.val=0 at h
      simp only [point_support,dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,mul_zero,sub_zero] at h
      exact sub_eq_zero.mp h
    have e := rep.2 B
    rw [show (∫ u,supportFn B u ∂euclideanMixedArea C B)=(∫ u,dot v u.val ∂μ) from integral_congr_ae ae,
      centroid_of_representation rep,show mixedQ C B B=realVolume B from mixedQ_diagonal_volume B] at e
    exact (mul_pos (by positivity : 0<((m+2:ℕ):ℝ)) volpos).ne e

end AFEquality
