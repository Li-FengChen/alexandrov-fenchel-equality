import AFEquality.AnchoredPolarization

open Set
open scoped Pointwise BigOperators
noncomputable section
namespace AFEquality

theorem dot_normal_upper {n : ℕ} (X : Body n) {x : Point n} (hx : x ∈ X) (u : Dir n) :
    dot u.val x≤supportFn X u := by
  have flip : dot u.val x=dot x u.val := by simp only [dot,mul_comm]
  exact flip.trans_le (point_le_support X x hx u)

private theorem member_of_normal_bounds {n : ℕ} (X : Body n) (x : Point n)
    (h : ∀ u : Dir n,dot u.val x≤supportFn X u) : x ∈ X := by
  let Z := bodyHull X (pointBody x)
  have same : Z=X := by
    apply body_support_injective
    apply Subtype.ext
    funext u
    change supportFn (bodyHull X (pointBody x)) u=supportFn X u
    rw [support_hull_body,point_support,max_eq_left]
    simpa only [dot,mul_comm] using h u
  apply (show x ∈ Z from ?_) |> fun mem => same ▸ mem
  change x ∈ closure (convexHull ℝ ((X : Set (Point n)) ∪ {x}))
  exact subset_closure (subset_convexHull ℝ _ (Or.inr rfl))

/-- A Minkowski summand of a positive dilation inherits the original finite
half-space directions; some of the resulting inequalities may be redundant. -/
theorem summand_halfspaces {n d : ℕ} (W Y R : Body n) (u : Fin d → Dir n)
    (rows : (W : Set (Point n))=halfspaceRegion u (fun i => supportFn W (u i)))
    {k : ℝ} (hk : 0<k) (sum : Y+R=k • W) :
    (Y : Set (Point n))=halfspaceRegion u (fun i => supportFn Y (u i)) := by
  ext x
  constructor
  · exact fun hx i => dot_normal_upper Y hx _
  · intro hx
    apply member_of_normal_bounds Y x
    intro v
    obtain ⟨p,hp⟩ := (exposedFaceBody v R).nonempty
    obtain ⟨pr,top⟩ := (mem_exposedFaceBody ..).mp hp
    have xy (i) : dot (u i).val (x+p) ≤ k*supportFn W (u i) := by
      rw [←support_scale_body W k hk.le,←sum,support_add_body,←normalLinear_apply,map_add,
        normalLinear_apply,normalLinear_apply]
      exact add_le_add (hx i) (dot_normal_upper R pr _)
    have mem : k⁻¹ • (x+p) ∈ W := by
      change _ ∈ (W : Set (Point n)); rw [rows]
      intro i
      rw [←normalLinear_apply,map_smul,smul_eq_mul,normalLinear_apply,←div_eq_inv_mul,div_le_iff₀ hk]
      simpa only [mul_comm] using xy i
    have inside : x+p ∈ Y+R := by
      rw [sum]
      exact ⟨_,mem,show k • (k⁻¹ • (x+p))=x+p by rw [smul_smul,mul_inv_cancel₀ hk.ne',one_smul]⟩
    have le := dot_normal_upper (Y+R) inside v
    rw [support_add_body,←normalLinear_apply,map_add,normalLinear_apply,normalLinear_apply,top] at le
    exact le_of_add_le_add_right le

/-- A positive copy of the base polytope inside a Minkowski sum makes all
its old facet rows irredundant. No simplicity of the polytope is needed. -/
theorem sum_strict_facet_rows {n d : ℕ} (W T : Body n) (u : Fin d → Dir n) {e : ℝ} (he : 0<e)
    (witness : ∀ i, ∃ p : Point n, dot (u i).val p=supportFn W (u i) ∧
      ∀ j,j≠i → dot (u j).val p<supportFn W (u j)) :
    ∀ i, ∃ x : Point n, dot (u i).val x=supportFn (e • W+T) (u i) ∧
      ∀ j,j≠i → dot (u j).val x<supportFn (e • W+T) (u j) := by
  intro i
  obtain ⟨p,hit,miss⟩ := witness i
  obtain ⟨q,hq⟩ := (exposedFaceBody (u i) T).nonempty
  obtain ⟨qt,top⟩ := (mem_exposedFaceBody ..).mp hq
  have row (j) : dot (u j).val (e • p+q)=e*dot (u j).val p+dot (u j).val q := by
    rw [←normalLinear_apply,map_add,map_smul,smul_eq_mul,normalLinear_apply,normalLinear_apply]
  refine ⟨e • p+q,?_,?_⟩
  · rw [row,support_add_body,support_scale_body _ _ he.le,hit,top]
  · intro j ne
    rw [row,support_add_body,support_scale_body _ _ he.le]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (miss j ne) he) (dot_normal_upper T qt _)

end AFEquality
