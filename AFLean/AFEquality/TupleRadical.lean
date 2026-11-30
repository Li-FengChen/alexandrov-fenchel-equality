import AFEquality.TupleFanApproximation
import AFEquality.AllFacetLimits

open Set Filter
open scoped Topology BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

/-- The ordinary mixed-volume facet identity on any common simple fan.
The first test body X is arbitrary. Projection uses an isometric chart. -/
def FanFaceSum (m : ℕ) : Prop :=
  ∀ {d : ℕ} (u : Fin d → Dir (m+3)) (h : Fin d → ℝ) (V : HalfspaceVertexData u h)
    (H : Fin m → Body (m+3)), (∀ j, bodyOnFan u V.vertex h (H j)) →
    ∀ X Y Z, bodyOnFan u V.vertex h Y → bodyOnFan u V.vertex h Z →
    mixedQ (Fin.cons Z H) X Y = ∑ i, supportFn X (u i) *
      (mixedQ (fun j => chartBody (euclideanFacetFrame (u i)).projection (exposedFaceBody (u i) (H j)))
        (chartBody (euclideanFacetFrame (u i)).projection (exposedFaceBody (u i) Y))
        (chartBody (euclideanFacetFrame (u i)).projection (exposedFaceBody (u i) Z))/(m+3:ℝ))

private theorem positive_support_of_interior {n : ℕ} (K : Body n)
    (hk : (K : Set (Point n)) ∈ 𝓝 0) (u : Dir n) : 0 < supportFn K u := by
  have hn : ∀ᶠ s : ℝ in 𝓝 0, s • u.val ∈ (K : Set (Point n)) := by
    apply (continuous_id.smul continuous_const).continuousAt.tendsto.eventually
    simpa using hk
  obtain ⟨r,hr,hr0⟩ := ((hn.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  have eq : dot (r • u.val) u.val = r := by
    calc
      _ = r * dot u.val u.val := by simp [dot,Finset.mul_sum,smul_eq_mul,mul_assoc]
      _ = r := by rw [u.property,mul_one]
  exact hr0.trans_le (eq ▸ point_le_support K _ hr u)

/-- A usable terminal condition independent of K,L and of all references.
These are the finite-hull, interior, positive volume, and ordinary surface
area data of a fixed simplex in the actual Euclidean mixed-volume model. -/
structure SimplexAxis {m : ℕ} (T : Body (m+3))
    (area : ∀ G : Fin (m+1) → Body (m+3), areaFamily G) where
  finite : FiniteHull T
  origin : (0 : Point (m+3)) ∈ interior (T : Set (Point (m+3)))
  positive : 0 < mixedQ (m := m+1) (fun _ => T) T T
  rays : Fin (m+3) → Dir (m+3)
  extraRay : Dir (m+3)
  basis : Basis (Fin (m+3)) ℝ (Point (m+3))
  normal : ∀ i, basis i=(rays i).val
  support : ∀ z ∈ measureSupport (area (fun _ => T) T).choose, z=extraRay ∨ ∃ i, z=rays i
  weights : Fin (m+3) → ℝ
  extra : ℝ
  posWeights : ∀ i, 0 < weights i
  nonnegExtra : 0 ≤ extra
  formula : ∀ X, ((m+3:ℕ):ℝ)*mixedQ (m := m+1) (fun _ => T) X T =
    (∑ i, weights i*supportFn X (rays i))+extra*supportFn X extraRay

/-- No fan, approximating polytopes, error bound or suggested translation
is supplied to this theorem. It uses a fixed simplex inside the references. -/
theorem radical_of_common_simplex {m : ℕ} (C : Fin (m+1) → Body (m+3))
    (K L B T : Body (m+3)) (ball : isUnitBall B) (a : ℝ) (rad : ∀ Z, mixedQ C K Z=a*mixedQ C L Z)
    (area : ∀ G : Fin (m+1) → Body (m+3), areaFamily G) (af : ∀ G : Fin (m+1) → Body (m+3), OrdinaryAF G)
    (areaL : ∀ G : Fin m → Body (m+2), areaFamily G) (afL : ∀ G : Fin m → Body (m+2), OrdinaryAF G)
    (face : FanFaceSum m) (s : SimplexAxis T area) (inside : ∀ i, (T : Set (Point (m+3))) ⊆ C i) :
    ∃ v : Point (m+3), ∀ Z : Body (m+3), fits K L (area C Z).choose a v := by
  classical
  let A : Fin (m+3) → Body (m+3) := Fin.cons K (Fin.cons (α := fun _ => Body (m+3)) L C)
  obtain ⟨Aj,lim,charts,nested⟩ := simultaneous_fan_sequence T A s.finite s.origin
  let D j := (charts j).some
  let Cj (j : ℕ) (i : Fin (m+1)) := Aj j i.succ.succ
  let Kj (j : ℕ) := Aj j 0
  let Lj (j : ℕ) := Aj j (0 : Fin (m+2)).succ
  have rest (j i) : (T : Set (Point (m+3))) ⊆ Cj j i :=
    nested j i.succ.succ (by simpa only [A,Fin.cons_succ] using inside i)
  have gen (j) := fan_body_generators (D j).u (D j).V.vertex (D j).k (D j).V.feasible
    (D j).V.onFacet (D j).V.bases (D j).V.rays (facet_cover_of_descriptions (D j).u
      (D j).V.vertex (D j).k (D j).V.description (D j).V.bases (D j).V.rays)
  let E j := (gen j).choose
  let S (j) : ReplacementChart (Cj j) T (D j).u (E j) :=
    { P := fun i => (euclideanFacetFrame ((D j).u i)).projection
      good := bodyOnFan (D j).u (D j).V.vertex (D j).k
      target := (D j).terminal
      refs := fun i => (D j).bodies i.succ.succ
      ray := (gen j).choose_spec.1
      realize := (gen j).choose_spec.2.1
      span := (gen j).choose_spec.2.2
      zero := interior_subset s.origin
      inside := rest j
      positive := fun i u => positive_support_of_interior _ (mem_of_superset (mem_interior_iff_mem_nhds.mp s.origin) (rest j i)) _
      full := fun i => (D j).full i.succ.succ
      face := face _ _ (D j).V }
  have proj := tendsto_pi_nhds.mp lim
  exact all_dimensions_radical_of_fan_sequence C K L B T ball a rad area af areaL afL s.positive s.rays s.extraRay
    s.basis s.normal s.support s.weights s.extra s.posWeights s.nonnegExtra s.formula Cj Kj Lj
    (fun i => by simpa only [A,Fin.cons_succ] using proj i.succ.succ)
    (by simpa only [A,Fin.cons_zero] using proj 0)
    (by simpa only [A,Fin.cons_succ,Fin.cons_zero] using proj (0 : Fin (m+2)).succ)
    (fun j => (D j).count) (fun j => (D j).u) E S (fun j => (D j).bodies 0) (fun j => (D j).bodies _)

end AFEquality
