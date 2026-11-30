import AFEquality.InnerPolytope4

open Set Filter Metric
open scoped Topology BigOperators Pointwise
noncomputable section
namespace AFEquality

private theorem dotFlip {n : ℕ} (a b : Point n) : dot a b = dot b a := by simp only [dot,mul_comm]
private theorem dotScale {n : ℕ} (r : ℝ) (a b : Point n) : dot (r • a) b = r*dot a b := by
  simp [dot,Finset.mul_sum,smul_eq_mul,mul_assoc]

private theorem normalize_normal {n : ℕ} (a : Point n) (ne : a ≠ 0) :
    ∃ (u : Dir n) (r : ℝ), 0 < r ∧ ∀ x, dot u.val x = r*dot a x := by
  have pos : 0 < dot a a := by
    by_contra! hn
    apply ne
    funext i
    have h : a i*a i ≤ dot a a := Finset.single_le_sum (fun j _ => mul_self_nonneg (a j)) (Finset.mem_univ i)
    change a i=0
    nlinarith only [h,hn,sq_nonneg (a i)]
  let r := (Real.sqrt (dot a a))⁻¹
  have pr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr pos)
  have unit : dot (r • a) (r • a) = 1 := by
    rw [dotScale,dotFlip a (r • a),dotScale]
    dsimp [r]; field_simp [(Real.sqrt_pos.mpr pos).ne']
  exact ⟨⟨r • a,unit⟩,r,pr,dotScale r a⟩

def coordinatePolar {n : ℕ} (A : Set (Point n)) : Set (Point n) :=
  {y | ∀ x ∈ A, dot x y ≤ 1}

theorem polar_hull {n : ℕ} (A : Set (Point n)) :
    coordinatePolar (convexHull ℝ A) = coordinatePolar A := by
  ext y; constructor
  · exact fun h a ha => h a (subset_convexHull ℝ A ha)
  · intro h a ha
    have inc : convexHull ℝ A ⊆ {x | normalLinear y x ≤ 1} :=
      convexHull_min (fun b hb => (normalLinear_apply ..).trans_le ((dotFlip y b).trans_le (h b hb)))
        (convex_halfSpace_le (normalLinear y).isLinear _)
    exact (dotFlip a y).trans_le ((normalLinear_apply y a).symm.trans_le (inc ha))

/-- A finite set yields a finite half-space description of its polar; zero
generators are removed before normalizing the rows. All heights are positive. -/
theorem finite_polar_rows {n : ℕ} {A : Set (Point n)} (fa : A.Finite) :
    ∃ (d : ℕ) (u : Fin d → Dir n) (h : Fin d → ℝ), (∀ i, 0 < h i) ∧
      coordinatePolar A = halfspaceRegion u h := by
  classical
  let S := A \ {0}
  letI : Fintype S := (fa.subset diff_subset).fintype
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  have pn (i : Fin (Fintype.card S)) : (e.symm i).val ≠ 0 := (e.symm i).property.2
  choose u r pos eq using fun i => normalize_normal (e.symm i).val (pn i)
  refine ⟨_,u,r,pos,?_⟩
  ext z; constructor
  · intro hz i
    rw [eq]
    exact mul_le_of_le_one_right (pos i).le (hz _ (e.symm i).property.1)
  · intro hz a ha
    by_cases az : a=0
    · simp [az,dot]
    let i := e ⟨a,ha,az⟩
    have le := hz i
    rw [eq] at le
    have scale : dot (e.symm i).val z ≤ 1 :=
      (mul_le_mul_left (pos i)).mp (by simpa using le)
    simpa [i] using scale

theorem bipolar_body {n : ℕ} (W : Body n) (zero : (0 : Point n) ∈ W) :
    coordinatePolar (coordinatePolar (W : Set (Point n))) = (W : Set (Point n)) := by
  ext x
  constructor
  · intro hx
    by_contra bad
    obtain ⟨l,b,sep,lt⟩ := geometric_hahn_banach_closed_point W.convex W.isCompact.isClosed bad
    have pb : 0 < b := by simpa using sep 0 zero
    let d : Point n := fun i => l (Pi.single i 1)
    have coord (z : Point n) : dot z d = l z := coordinates_of_linear l.toLinearMap z
    have val (z : Point n) : dot (b⁻¹ • d) z = b⁻¹*l z := by rw [dotScale,dotFlip d z,coord]
    have y : b⁻¹ • d ∈ coordinatePolar (W : Set (Point n)) := by
      intro z hz
      rw [dotFlip,val,inv_mul_le_iff₀ pb, mul_one]
      exact (sep z hz).le
    have ex := hx _ y
    rw [val,inv_mul_le_iff₀ pb,mul_one] at ex
    exact (not_le_of_gt lt) ex
  · exact fun hx y hy => (dotFlip y x).trans_le (hy x hx)

theorem compact_polar_of_interior {n : ℕ} (W : Body n) (zero : (0 : Point n) ∈ interior (W : Set (Point n))) :
    IsCompact (coordinatePolar (W : Set (Point n))) := by
  obtain ⟨r,pr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp zero)
  have closed : IsClosed (coordinatePolar (W : Set (Point n))) := by
    change IsClosed {z | ∀ a ∈ (W : Set (Point n)), dot a z ≤ 1}
    simp only [setOf_forall]
    exact isClosed_iInter (fun a => isClosed_iInter (fun _ => isClosed_le (dot_continuous a) continuous_const))
  apply (isCompact_closedBall (0 : Point n) r⁻¹).of_isClosed_subset closed
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (inv_pos.mpr pr).le).mpr
  intro i
  have coord (c : ℝ) (hc : |c| ≤ r) : c*z i ≤ 1 := by
    let x : Point n := Pi.single i c
    have xin : x ∈ W := sub (by simpa [x,mem_closedBall,Pi.norm_single,Real.norm_eq_abs] using hc)
    simpa [dot,x,Pi.single_apply,ite_mul] using hz _ xin
  have hi := coord r (by rw [abs_of_pos pr])
  have lo := coord (-r) (by rw [abs_neg,abs_of_pos pr])
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith only [hi,lo,mul_inv_cancel₀ pr.ne',pr]

/-- The polar of a finite hull with the origin in its interior is itself the
convex hull of a finite set of extreme points. -/
theorem finite_polar_hull {n : ℕ} (W : Body n) (fW : FiniteHull W)
    (zero : (0 : Point n) ∈ interior (W : Set (Point n))) :
    ∃ A : Set (Point n), A.Finite ∧ coordinatePolar (W : Set (Point n)) = convexHull ℝ A := by
  obtain ⟨B,fb,eq⟩ := fW
  obtain ⟨d,u,h,_,rows⟩ := finite_polar_rows fb
  let P := coordinatePolar (W : Set (Point n))
  have desc : P=halfspaceRegion u h := by dsimp [P]; rw [eq,polar_hull,rows]
  have finite : (P.extremePoints ℝ).Finite := desc ▸ finite_halfspace_extremes u h
  have cv : Convex ℝ P := by
    change Convex ℝ {z | ∀ a ∈ (W : Set (Point n)), dot a z ≤ 1}
    simp only [setOf_forall]
    exact convex_iInter fun a => convex_iInter fun _ => by
      simpa only [←normalLinear_apply] using convex_halfSpace_le (normalLinear a).isLinear 1
  refine ⟨_,finite,?_⟩
  exact (closure_convexHull_extremePoints (compact_polar_of_interior W zero) cv).symm.trans
    finite.isCompact_convexHull.isClosed.closure_eq

theorem finite_hull_halfspaces {n : ℕ} (W : Body n) (fW : FiniteHull W)
    (zero : (0 : Point n) ∈ interior (W : Set (Point n))) :
    ∃ (d : ℕ) (u : Fin d → Dir n) (h : Fin d → ℝ), (∀ i, 0 < h i) ∧
      (W : Set (Point n))=halfspaceRegion u h := by
  obtain ⟨A,fa,eq⟩ := finite_polar_hull W fW zero
  obtain ⟨d,u,h,pos,rows⟩ := finite_polar_rows fa
  refine ⟨d,u,h,pos,?_⟩
  calc
    (W : Set (Point n)) = coordinatePolar (coordinatePolar (W : Set (Point n))) :=
      (bipolar_body W (interior_subset zero)).symm
    _ = halfspaceRegion u h := by rw [eq,polar_hull,rows]

end AFEquality
