import AFEquality.Passage
import Mathlib.Analysis.Convex.Body
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
namespace AFEquality

/-- Coordinates with the Euclidean scalar product. The product topology agrees
with the Euclidean topology; the sphere below is defined using the dot product. -/
abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Body (n : ℕ) := ConvexBody (Point n)
def dot {n : ℕ} (x y : Point n) : ℝ := ∑ i, x i * y i
abbrev Dir (n : ℕ) := {u : Point n // dot u u = 1}

def supportFn {n : ℕ} (K : Body n) (u : Dir n) : ℝ :=
  sSup ((fun x => dot u.val x) '' (K : Set (Point n)))

theorem supportFn_continuous {n : ℕ} (K : Body n) : Continuous (supportFn K) := by
  apply K.isCompact.continuous_sSup (f := fun (u : Dir n) (x : Point n) => dot u.val x)
  change Continuous (fun p : Dir n × Point n => ∑ i, (p.1.val i)*(p.2 i))
  exact continuous_finset_sum _ (fun i _ => ((continuous_apply i).comp
    (continuous_subtype_val.comp continuous_fst)).mul ((continuous_apply i).comp continuous_snd))

def residual {n : ℕ} (K L : Body n) (a : ℝ) (v : Point n) (u : Dir n) : ℝ :=
  supportFn K u - a*supportFn L u - dot v u.val

theorem residual_continuous {n : ℕ} (K L : Body n) (a : ℝ) (v : Point n) :
    Continuous (residual K L a v) := by
  apply Continuous.sub ((supportFn_continuous K).sub (continuous_const.mul (supportFn_continuous L)))
  change Continuous (fun u : Dir n => ∑ i, v i * u.val i)
  exact continuous_finset_sum _ (fun i _ => continuous_const.mul
    ((continuous_apply i).comp continuous_subtype_val))

theorem dot_continuous {n : ℕ} (v : Point n) : Continuous (fun x : Point n => dot v x) := by
  unfold dot
  fun_prop (disch := aesop)

theorem point_le_support {n : ℕ} (K : Body n) (x : Point n) (hx : x ∈ K) (u : Dir n) :
    dot x u.val ≤ supportFn K u := by
  have hswap : dot x u.val = dot u.val x := by
    unfold dot
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [hswap]
  exact le_csSup (K.isCompact.bddAbove_image (dot_continuous u.val).continuousOn) ⟨x,hx,rfl⟩

def realVolume {n : ℕ} (K : Body n) : ℝ := (volume (K : Set (Point n))).toReal

/-- Polarization of Lebesgue volume, grouping the four choices of whether K,L occur.
This is 1/(m+2)! times the iterated Minkowski forward difference of volume at {0}.
The sum over s includes all subsets, including the empty set. -/
def mixedQ {m : ℕ} (C : Fin m → Body (m+2)) (K L : Body (m+2)) : ℝ :=
  (∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
    let T := ∑ i ∈ s, C i
    (-1 : ℝ)^(m-s.card) *
    (realVolume (T+(K+L)) - realVolume (T+K) - realVolume (T+L) + realVolume T)) /
    (m+2).factorial

theorem mixedQ_comm {m : ℕ} (C : Fin m → Body (m+2)) (K L : Body (m+2)) :
    mixedQ C K L = mixedQ C L K := by
  unfold mixedQ
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  rw [add_comm K L]
  ring

def isUnitBall {n : ℕ} (B : Body n) : Prop :=
  ∀ x : Point n, x ∈ B ↔ dot x x ≤ 1

/-- The positive finite measure is specified by the mixed-volume integral
identity for all compact convex test bodies, not by its effect on equality. -/
def representsArea {m : ℕ} (C : Fin m → Body (m+2)) (B : Body (m+2))
    (μ : Measure (Dir (m+2))) : Prop :=
  IsFiniteMeasure μ ∧ ∀ Z : Body (m+2),
    (∫ u, supportFn Z u ∂μ) = ((m+2 : ℕ) : ℝ)*mixedQ C Z B

def fits {n : ℕ} (K L : Body n) (μ : Measure (Dir n)) (a : ℝ) (v : Point n) : Prop :=
  ∀ u ∈ measureSupport μ, residual K L a v u = 0

/-- Exact geometric target. This definition is not an assertion or a proof. -/
def PaperTheorem : Prop :=
  ∀ (m : ℕ) (C : Fin m → Body (m+2)) (B K L : Body (m+2)) (μ : Measure (Dir (m+2))),
    (∀ i, (interior (C i : Set (Point (m+2)))).Nonempty) →
    isUnitBall B → representsArea C B μ → 0 < mixedQ C K L →
    (mixedQ C K L ^ 2 = mixedQ C K K * mixedQ C L L ↔
     ∃ (a : ℝ) (v : Point (m+2)), 0 < a ∧ fits K L μ a v)

/-- Given zero residual integral, continuity proves pointwise agreement on
the full topological support of the actual measure. -/
theorem fit_of_zero_integral {n : ℕ} (K L : Body n) (μ : Measure (Dir n))
    (a : ℝ) (v : Point n) (hi : Integrable (fun u => |residual K L a v u|) μ)
    (hz : (∫ u, |residual K L a v u| ∂μ) = 0) : fits K L μ a v :=
  zeroOnSupport μ _ (residual_continuous K L a v) hi hz

end AFEquality
