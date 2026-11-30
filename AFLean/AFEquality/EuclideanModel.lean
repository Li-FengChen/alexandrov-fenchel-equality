import AFEquality.MeasureGeometry
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.PiL2

open MeasureTheory Set Metric
open scoped Topology ENNReal
noncomputable section
namespace AFEquality

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev coord (n : ℕ) := EuclideanSpace.equiv (Fin n) ℝ

private theorem norm_sq_coord {n : ℕ} (x : E n) :
    ‖x‖^2 = dot (coord n x) (coord n x) := by
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ i, ‖x i‖^2) = ∑ i, x i*x i
  simp [Real.norm_eq_abs,sq_abs,pow_two]

/-- Euclidean ball in the same coordinates and the same body type as mixedQ. -/
def euclideanBall (n : ℕ) : Body n :=
  ⟨coord n '' closedBall 0 1, (convex_closedBall (0 : E n) 1).linear_image (coord n).toLinearMap,
    (isCompact_closedBall _ _).image (coord n).continuous,
    (nonempty_closedBall.mpr (by norm_num : (0:ℝ) ≤ 1)).image _⟩

theorem euclideanBall_isUnit (n : ℕ) : isUnitBall (euclideanBall n) := by
  intro x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [← norm_sq_coord]
    have h : ‖y‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hy
    nlinarith [norm_nonneg y]
  · intro h
    refine ⟨(coord n).symm x, ?_, (coord n).apply_symm_apply x⟩
    rw [mem_closedBall,dist_zero_right]
    have he := norm_sq_coord ((coord n).symm x)
    rw [ContinuousLinearEquiv.apply_symm_apply] at he
    nlinarith

private def dirOfNorm {n : ℕ} (x : sphere (0 : E n) 1) : Dir n :=
  ⟨coord n x.val, by
    rw [← norm_sq_coord]
    have hx : ‖x.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using x.property
    rw [hx,one_pow]⟩

private def normOfDir {n : ℕ} (u : Dir n) : sphere (0 : E n) 1 :=
  ⟨(coord n).symm u.val, by
    rw [mem_sphere,dist_zero_right]
    have h := norm_sq_coord ((coord n).symm u.val)
    rw [ContinuousLinearEquiv.apply_symm_apply,u.property] at h
    nlinarith [norm_nonneg ((coord n).symm u.val)]⟩

/-- Identify the coordinate sphere with the unit sphere of the usual Euclidean norm. -/
def dirHomeomorph (n : ℕ) : sphere (0 : E n) 1 ≃ₜ Dir n where
  toFun := dirOfNorm
  invFun := normOfDir
  left_inv x := Subtype.ext ((coord n).symm_apply_apply x.val)
  right_inv u := Subtype.ext ((coord n).apply_symm_apply u.val)
  continuous_toFun := continuous_induced_rng.mpr ((coord n).continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr ((coord n).symm.continuous.comp continuous_subtype_val)

/-- Coordinate Lebesgue measure transported to the Euclidean norm. -/
def euclideanLebesgue (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  Measure.map (coord n).symm (volume : Measure (Point n))

instance euclideanLebesgue_isHaar (n : ℕ) : (euclideanLebesgue n).IsAddHaarMeasure :=
  (coord n).symm.isAddHaarMeasure_map _

/-- Spherical surface measure from mathlib's polar decomposition of Euclidean
Lebesgue measure, transported to Dir. -/
def sphereArea (n : ℕ) : Measure (Dir n) :=
  Measure.map (dirHomeomorph n) (euclideanLebesgue n).toSphere

instance sphereArea_finite (n : ℕ) : IsFiniteMeasure (sphereArea n) := by
  unfold sphereArea
  infer_instance

theorem sphereArea_mass (n : ℕ) : (sphereArea n).real univ =
    (n:ℝ) * (euclideanLebesgue n).real (ball 0 1) := by
  simp [sphereArea,measureReal_def,Measure.map_apply (dirHomeomorph n).continuous.measurable]

end AFEquality
