import AFEquality.SmoothSupport4

open Set Filter
open scoped Topology
noncomputable section
namespace AFEquality

/-- Coordinate vector of a covector for the Euclidean dot product. -/
def dualPoint (f : Point 4 →L[ℝ] ℝ) : Point 4 := fun i => f (Pi.single i 1)

theorem dot_dualPoint (f : Point 4 →L[ℝ] ℝ) (x : Point 4) : dot x (dualPoint f) = f x := by
  have e : ∑ i : Fin 4, x i • (Pi.single i 1 : Point 4) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
  conv_rhs => rw [← e]
  simp [dot,dualPoint,map_sum,map_smul,smul_eq_mul]

theorem dualPoint_pointFunctional (p : Point 4) : dualPoint (pointFunctional p) = p := by
  ext i
  simp [dualPoint,pointFunctional_apply,dot,Pi.single_apply]

def supportGradient (K : Body 4) (x : Point 4) : Point 4 := dualPoint (fderiv ℝ (ambientSupport K) x)

/-- At a differentiability point the exposed face consists of the single
Euclidean gradient. Both membership and uniqueness follow from attainment. -/
theorem contact_iff_gradient {K : Body 4} {x : Point 4}
    (hd : DifferentiableAt ℝ (ambientSupport K) x) (p : Point 4) :
    (p ∈ K ∧ dot x p = ambientSupport K x) ↔ p = supportGradient K x := by
  have unique (q : Point 4) (hq : q ∈ K) (e : dot x q = ambientSupport K x) :
      supportGradient K x = q := by
    rw [supportGradient,support_derivative_at_contact hq e hd,dualPoint_pointFunctional]
  constructor
  · rintro ⟨hp,ep⟩
    exact (unique p hp ep).symm
  · rintro rfl
    obtain ⟨q,hq,eq⟩ := ambient_support_attained K x
    rw [unique q hq eq]
    exact ⟨hq,eq⟩

private theorem dot_comm4 (x y : Point 4) : dot x y = dot y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem dot_scale_left (r : ℝ) (x y : Point 4) : dot (r • x) y = r*dot x y := by
  simp [dot,Finset.mul_sum,smul_eq_mul,mul_assoc]

/-- Every boundary point of a full-dimensional body admits a Euclidean unit
supporting direction, including at nonsmooth boundary points. -/
theorem boundary_has_unit_normal (K : Body 4) (hi : (interior (K : Set (Point 4))).Nonempty)
    {p : Point 4} (hp : p ∈ frontier (K : Set (Point 4))) :
    ∃ u : Dir 4, dot u.val p = supportFn K u := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point K.convex.interior isOpen_interior hp.2
  have bdd (q : Point 4) (hq : q ∈ K) : f q ≤ f p := by
    have cl : closure (interior (K : Set (Point 4))) ⊆ {z | f z ≤ f p} := by
      apply closure_minimal (fun z hz => (hf z hz).le)
      exact isClosed_le f.continuous continuous_const
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior hi] at cl
    exact cl (subset_closure hq)
  let v := dualPoint f
  have normpos : 0 < dot v v := by
    have hnn : 0 ≤ dot v v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    by_contra! hz
    obtain ⟨q,hq⟩ := hi
    have hv : v = 0 := by
      ext i
      have h : v i * v i ≤ dot v v :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
      change v i = 0
      nlinarith [sq_nonneg (v i)]
    have trivial (x : Point 4) : f x = 0 := by
      rw [←dot_dualPoint f x,show dualPoint f = 0 from hv]
      simp [dot]
    simpa only [trivial,lt_self_iff_false] using hf q hq
  let r := (Real.sqrt (dot v v))⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr normpos)
  have hu : dot (r • v) (r • v) = 1 := by
    rw [dot_scale_left,dot_comm4 v (r • v),dot_scale_left]
    dsimp [r]
    field_simp [(Real.sqrt_pos.mpr normpos).ne']
  let u : Dir 4 := ⟨r • v,hu⟩
  have val (x : Point 4) : dot u.val x = r * f x := by
    rw [show u.val = r • v from rfl,dot_scale_left,dot_comm4 v x,dot_dualPoint]
  refine ⟨u,le_antisymm ?_ ?_⟩
  · exact le_csSup (K.isCompact.bddAbove_image (dot_continuous u.val).continuousOn)
      ⟨p, K.isCompact.isClosed.closure_eq ▸ hp.1,rfl⟩
  · apply csSup_le (K.nonempty.image _)
    rintro _ ⟨q,hq,rfl⟩
    change dot u.val q ≤ dot u.val p
    rw [val,val]
    exact mul_le_mul_of_nonneg_left (bdd q hq) hr.le

/-- The gradient parametrizes the entire boundary as a set. No regularity
of the inverse normal map, or positivity of curvature, is assumed. -/
theorem supportGradient_range (K : Body 4) (hi : (interior (K : Set (Point 4))).Nonempty)
    (smooth : ∀ u : Dir 4, DifferentiableAt ℝ (ambientSupport K) u.val) :
    Set.range (fun u : Dir 4 => supportGradient K u.val) = frontier (K : Set (Point 4)) := by
  ext p
  constructor
  · rintro ⟨u,rfl⟩
    let q := supportGradient K u.val
    obtain ⟨hq,eq⟩ := (contact_iff_gradient (smooth u) q).2 rfl
    refine ⟨subset_closure hq,?_⟩
    intro hint
    let l := pointFunctional u.val
    have val (z : Point 4) : l z = dot u.val z := (pointFunctional_apply _ _).trans (dot_comm4 _ _)
    have hm : IsLocalMax l q := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hint] with z hz
      rw [val,val,eq]
      exact (pointFunctional_apply _ _).symm ▸ ambient_support_ge K hz u.val
    have e := congrArg (fun L : Point 4 →L[ℝ] ℝ => L u.val) (hm.hasFDerivAt_eq_zero l.hasFDerivAt)
    simp only [ContinuousLinearMap.zero_apply,val,u.property] at e
    exact one_ne_zero e
  · intro hp
    obtain ⟨u,hu⟩ := boundary_has_unit_normal K hi hp
    refine ⟨u,((contact_iff_gradient (smooth u) p).1 ⟨?_,hu⟩).symm⟩
    exact (K.isCompact.isClosed.closure_subset_iff.mpr Subset.rfl) hp.1

end AFEquality
