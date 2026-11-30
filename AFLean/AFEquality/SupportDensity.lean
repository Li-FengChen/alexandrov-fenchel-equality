import AFEquality.MeasureGeometry
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

open Set
open scoped BigOperators Pointwise Topology
noncomputable section
namespace AFEquality

private def dotForm {n : ℕ} (u : Point n) : Point n →ₗ[ℝ] ℝ :=
  ∑ i : Fin n, u i • LinearMap.proj i

private theorem dotForm_apply {n : ℕ} (u x : Point n) : dotForm u x = dot u x := by
  simp [dotForm,dot,LinearMap.sum_apply,smul_eq_mul]

private theorem dot_le {n : ℕ} (K : Body n) (u : Dir n) {x : Point n} (hx : x ∈ K) :
    dot u.val x ≤ supportFn K u :=
  le_csSup (K.isCompact.bddAbove_image (dot_continuous u.val).continuousOn) ⟨x,hx,rfl⟩

private theorem support_attained {n : ℕ} (K : Body n) (u : Dir n) :
    ∃ x ∈ K, dot u.val x = supportFn K u := by
  obtain ⟨x,hx,hm⟩ := K.isCompact.exists_isMaxOn K.nonempty (dot_continuous u.val).continuousOn
  refine ⟨x,hx,(dot_le K u hx).antisymm ?_⟩
  exact csSup_le (K.nonempty.image _) (fun _ ⟨y,hy,e⟩ => e ▸ hm hy)

theorem support_add_body {n : ℕ} (K L : Body n) (u : Dir n) :
    supportFn (K+L) u = supportFn K u + supportFn L u := by
  obtain ⟨x,hx,ex⟩ := support_attained K u
  obtain ⟨y,hy,ey⟩ := support_attained L u
  have lin (a b : Point n) : dot u.val (a+b) = dot u.val a + dot u.val b := by
    simp only [← dotForm_apply,map_add]
  apply le_antisymm
  · obtain ⟨z,⟨a,ha,b,hb,rfl⟩,ez⟩ := support_attained (K+L) u
    rw [← ez,lin]
    exact add_le_add (dot_le K _ ha) (dot_le L _ hb)
  · simpa only [lin,ex,ey] using dot_le (K+L) u (Set.add_mem_add hx hy)

theorem support_scale_body {n : ℕ} (K : Body n) (r : ℝ) (hr : 0 ≤ r) (u : Dir n) :
    supportFn (r • K) u = r*supportFn K u := by
  have lin (x : Point n) : dot u.val (r • x) = r*dot u.val x := by
    simp only [← dotForm_apply,map_smul,smul_eq_mul]
  apply le_antisymm
  · obtain ⟨z,⟨x,hx,rfl⟩,ez⟩ := support_attained (r • K) u
    rw [← ez,lin]
    exact mul_le_mul_of_nonneg_left (dot_le K u hx) hr
  · obtain ⟨x,hx,ex⟩ := support_attained K u
    simpa only [lin,ex] using dot_le (r • K) u (Set.smul_mem_smul_set hx)

/-- Closed convex hull of the union. Finite-dimensional boundedness gives compactness. -/
def bodyHull {n : ℕ} (K L : Body n) : Body n :=
  let s := (K : Set (Point n)) ∪ L
  ⟨closure (convexHull ℝ s), (convex_convexHull ℝ s).closure,
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (isBounded_convexHull.mpr (K.isBounded.union L.isBounded)).closure,
    (K.nonempty.mono (subset_union_left.trans (subset_convexHull ℝ s))).closure⟩

theorem support_hull_body {n : ℕ} (K L : Body n) (u : Dir n) :
    supportFn (bodyHull K L) u = max (supportFn K u) (supportFn L u) := by
  let s := (K : Set (Point n)) ∪ L
  let M := max (supportFn K u) (supportFn L u)
  have sub : s ⊆ (bodyHull K L : Set (Point n)) := (subset_convexHull ℝ s).trans subset_closure
  have both : s ⊆ {x | dotForm u.val x ≤ M} := by
    intro x hx
    rw [Set.mem_setOf_eq,dotForm_apply]
    rcases hx with h|h
    · exact (dot_le K u h).trans (le_max_left _ _)
    · exact (dot_le L u h).trans (le_max_right _ _)
  have bound : (bodyHull K L : Set (Point n)) ⊆ {x | dotForm u.val x ≤ M} :=
    closure_minimal (convexHull_min both (convex_halfSpace_le (dotForm u.val).isLinear M))
      (by simpa only [dotForm_apply] using isClosed_le (dot_continuous u.val) (continuous_const (y := M)))
  obtain ⟨z,hz,ez⟩ := support_attained (bodyHull K L) u
  apply le_antisymm
  · simpa only [Set.mem_setOf_eq,dotForm_apply,ez] using bound hz
  · apply max_le
    · obtain ⟨x,hx,ex⟩ := support_attained K u
      exact ex ▸ dot_le (bodyHull K L) u (sub (Or.inl hx))
    · obtain ⟨x,hx,ex⟩ := support_attained L u
      exact ex ▸ dot_le (bodyHull K L) u (sub (Or.inr hx))

theorem unitBall_support {n : ℕ} {B : Body n} (hB : isUnitBall B) (u : Dir n) :
    supportFn B u = 1 := by
  obtain ⟨x,hx,ex⟩ := support_attained B u
  have hx' := (hB x).1 hx
  have hsum : 0 ≤ dot u.val u.val + dot x x - 2*dot u.val x := by
    unfold dot
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg (fun i _ => by nlinarith [sq_nonneg (u.val i-x i)])
  have huu := u.property
  exact le_antisymm (by linarith) (huu ▸ dot_le B u ((hB u.val).2 huu.le))

def virtualSupports (n : ℕ) : Set C(Dir n,ℝ) :=
  {f | ∃ K L : Body n, ∀ u, f u = supportFn K u - supportFn L u}

private theorem virtual_neg {n : ℕ} {f : C(Dir n,ℝ)} (hf : f ∈ virtualSupports n) :
    -f ∈ virtualSupports n := by
  obtain ⟨K,L,h⟩ := hf
  exact ⟨L,K,fun u => by change -f u = _; rw [h]; ring⟩

private theorem virtual_add {n : ℕ} {f g : C(Dir n,ℝ)}
    (hf : f ∈ virtualSupports n) (hg : g ∈ virtualSupports n) : f+g ∈ virtualSupports n := by
  obtain ⟨K,L,h⟩ := hf
  obtain ⟨P,Q,k⟩ := hg
  exact ⟨K+P,L+Q,fun u => by change f u+g u = _; rw [h,k,support_add_body,support_add_body]; ring⟩

private theorem virtual_sup {n : ℕ} {f g : C(Dir n,ℝ)}
    (hf : f ∈ virtualSupports n) (hg : g ∈ virtualSupports n) : f⊔g ∈ virtualSupports n := by
  obtain ⟨K,L,h⟩ := hf
  obtain ⟨P,Q,k⟩ := hg
  refine ⟨bodyHull (K+Q) (P+L), L+Q, fun u => ?_⟩
  change max (f u) (g u) = _
  rw [h,k,support_hull_body,support_add_body,support_add_body,support_add_body]
  rcases le_total (supportFn K u-supportFn L u) (supportFn P u-supportFn Q u) with h|h
  · rw [max_eq_right h,max_eq_right (by linarith)]; ring
  · rw [max_eq_left h,max_eq_left (by linarith)]; ring

private theorem virtual_const {n : ℕ} {B : Body n} (hB : isUnitBall B) (c : ℝ) :
    ContinuousMap.const (Dir n) c ∈ virtualSupports n := by
  refine ⟨max c 0 • B, max (-c) 0 • B, fun u => ?_⟩
  rw [support_scale_body _ _ (le_max_right _ _),support_scale_body _ _ (le_max_right _ _),
    unitBall_support hB]
  change c = _
  rcases le_total c 0 with hc|hc
  · rw [max_eq_right hc, max_eq_left (by linarith)]; ring
  · rw [max_eq_left hc, max_eq_right (by linarith)]; ring

/-- Uniform density of differences of actual support functions on the sphere. -/
theorem virtualSupports_dense {n : ℕ} {B : Body n} (hB : isUnitBall B) :
    closure (virtualSupports n) = Set.univ := by
  classical
  apply ContinuousMap.sublattice_closure_eq_top
  · exact ⟨_,virtual_const hB 0⟩
  · intro f hf g hg
    simpa only [neg_sup,neg_neg] using virtual_neg (virtual_sup (virtual_neg hf) (virtual_neg hg))
  · exact fun _ hf _ hg => virtual_sup hf hg
  · intro values x y
    by_cases h : x=y
    · subst y
      exact ⟨_, virtual_const hB (values x), rfl,rfl⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x.val i ≠ y.val i := by
      by_contra! hall
      exact h (Subtype.ext (funext hall))
    let t := (values x-values y)/(x.val i-y.val i)
    let v : Point n := Pi.single i t
    let a : C(Dir n,ℝ) := ⟨fun u => dot v u.val,(dot_continuous v).comp continuous_subtype_val⟩
    have hv : a ∈ virtualSupports n := by
      exact ⟨pointBody v,pointBody 0,fun u => by simp [a,point_support,dot]⟩
    let c := values x-t*x.val i
    refine ⟨a+ContinuousMap.const _ c, virtual_add hv (virtual_const hB c), ?_, ?_⟩
    all_goals simp only [ContinuousMap.add_apply,ContinuousMap.const_apply]
    all_goals change (∑ j, Pi.single i t j * _) + c = _
    all_goals simp only [Pi.single_apply,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    · dsimp [c]; ring
    · dsimp [c,t]; field_simp [sub_ne_zero.mpr hi]; ring

end AFEquality
