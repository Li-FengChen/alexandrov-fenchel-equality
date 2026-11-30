import AFEquality.SpatialEquality

open Set
open scoped BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

namespace FanBochnerFour

/-- The zero reference annihilates the mixed form on all virtual tests. -/
private theorem zero_reference (H : Fin 1 → Body 4)
    (rep : areaFamily (Fin.cons (pointBody 0) H)) (x y : supportDifferences 4) :
    areaFamily.form (Fin.cons (pointBody 0) H) rep x y = 0 := by
  have kill (X Y : Body 4) : mixedQ (Fin.cons (pointBody 0) H) X Y = 0 := by
    rw [mixedQ_swap_first_reference H X Y, mixedQ_point]
  obtain ⟨X,Y,rfl⟩ := write_diff x
  obtain ⟨U,V,rfl⟩ := write_diff y
  simp only [map_sub,LinearMap.sub_apply,areaFamily.form_body_body,kill,sub_self]

private theorem origin_on_fan {d : ℕ} (u : Fin d → Dir 4) (k : Fin d → ℝ)
    (V : HalfspaceVertexData u k) : bodyOnFan u V.vertex k (pointBody 0) := by
  refine ⟨fun _ => 0,fun _ => 0,?_,?_,?_⟩
  · apply SetLike.coe_injective
    change ({0} : Set (Point 4)) = convexHull ℝ (range (fun _ : Fin (V.last+1) => (0 : Point 4)))
    rw [range_const,convexHull_singleton]
  · simp [dot]
  · simp [dot]

def ambientArea (R : Body 4) (H : Fin 1 → Body 4) : areaFamily (Fin.cons R H) := by
  have eq : Fin.cons R H=![R,H 0] := by funext i; fin_cases i <;> rfl
  rw [eq]
  exact fun X => ⟨_,actualMixedArea4_represents ..⟩

def face (u : Dir 4) (X : Body 4) : Body 3 :=
  chartBody (euclideanFacetFrame u).projection (exposedFaceBody u X)

def axisMass (u : Dir 4) (R : Body 4) (H : Fin 1 → Body 4) : ℝ :=
  mixedQ (fun j => face u (H j)) (face u R) (face u R)

/-- A positive axis in an actual three-dimensional facet controls every
virtual test in that facet. -/
private theorem local_square (G : Fin 1 → Body 3) (T : Body 3) (x : supportDifferences 3)
    (pos : 0 < mixedQ G T T) :
    let Q := areaFamily.form G (spatial_area_unconditional G)
    Q x x * mixedQ G T T ≤ (Q (ofBody T) x)^2 := by
  intro Q
  let b := ofBody T
  have axis : Q b b=mixedQ G T T := areaFamily.form_body_body ..
  have sym := areaFamily.form_sym G (spatial_area_unconditional G) b x
  change Q b x=Q x b at sym
  let a := Q x b / mixedQ G T T
  have ha : a * mixedQ G T T = Q x b := div_mul_cancel₀ _ pos.ne'
  have ortho : Q (x-a • b) b=0 := by simp [smul_eq_mul,axis,ha]
  have bound := areaFamily.primitive_of_AF G (spatial_area_unconditional G)
    (SpatialCubic.spatial_ordinary_AF G) T pos (x-a • b) ortho
  change Q (x-a • b) (x-a • b) ≤ 0 at bound
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    axis,sym,ha] at bound
  change _ ≤ (Q b x)^2
  rw [sym,←ha] at *
  nlinarith only [mul_le_mul_of_nonneg_right bound pos.le]

theorem nested_faces {d : ℕ} {u : Fin d → Dir 4} {k : Fin d → ℝ}
    (V : HalfspaceVertexData u k) {A B : Body 4}
    (gA : bodyOnFan u V.vertex k A) (gB : bodyOnFan u V.vertex k B)
    (order : ∀ j, supportFn B (u j) ≤ supportFn A (u j)) (i : Fin d)
    (eq : supportFn B (u i) = supportFn A (u i)) :
    (face (u i) B : Set (Point 3)) ⊆ face (u i) A := by
  have global (w) : supportFn B w ≤ supportFn A w := by
    obtain ⟨v,c,hc⟩ := facet_cover_of_descriptions u V.vertex k V.description V.bases V.rays w
    rw [support_in_cone V gB hc,support_in_cone V gA hc]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (order j) (hc.1 j))
  have same : bodyHull B A = A := by
    apply body_support_injective
    apply Subtype.ext; funext w
    exact (support_hull_body B A w).trans (max_eq_right (global w))
  have sub : (B : Set (Point 4)) ⊆ A := by
    intro x hx
    rw [←same]
    exact subset_closure (subset_convexHull ℝ _ (Or.inl hx : x ∈ (B : Set (Point 4)) ∪ A))
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨mem,tight⟩ := (mem_exposedFaceBody ..).mp hy
  exact ⟨y,(mem_exposedFaceBody ..).mpr ⟨sub mem,tight.trans eq⟩,rfl⟩

/-- Actual four-dimensional mixed volumes on a common simple fan. The row
functionals and the squared-row bound follow from three-dimensional AF and
the Euclidean facet formula. No four-dimensional inequality is assumed. -/
theorem fan_square {d : ℕ} (u : Fin d → Dir 4) (k : Fin d → ℝ) (V : HalfspaceVertexData u k)
    (R : Body 4) (H : Fin 1 → Body 4)
    (gR : bodyOnFan u V.vertex k R) (gH : ∀ j, bodyOnFan u V.vertex k (H j))
    (hr : ∀ i, 0 < supportFn R (u i)) (ha : ∀ i, 0 < axisMass (u i) R H) :
    let r := fun i => supportFn R (u i)
    let w := fun i => axisMass (u i) R H / (4*r i)
    ∃ (E : (Fin d → ℝ) →ₗ[ℝ] supportDifferences 4)
      (L : Fin d → (Fin d → ℝ) →ₗ[ℝ] ℝ),
      (∀ X, bodyOnFan u V.vertex k X → E (fun i => supportFn X (u i))=ofBody X) ∧
      (∀ X, bodyOnFan u V.vertex k X → ∀ i, L i (fun j => supportFn X (u j)) =
        mixedQ (fun j => face (u i) (H j)) (face (u i) R) (face (u i) X) / 4) ∧
      (∀ i, L i r=w i*r i) ∧
      (∀ i x, (∀ j, 0 ≤ x j) → x i=0 → 0 ≤ L i x) ∧
      (∀ x y, areaFamily.form _ (ambientArea R H) (E x) (E y)=∑ i, x i*L i y) ∧
      (∀ x, areaFamily.form _ (ambientArea R H) (E x) (E x) ≤ ∑ i, (L i x)^2/w i) := by
  intro r w
  let P (i : Fin d) := (euclideanFacetFrame (u i)).projection
  let G (i : Fin d) (j : Fin 1) := face (u i) (H j)
  let Q (i) := areaFamily.form (G i) (spatial_area_unconditional _)
  let b (i) := ofBody (face (u i) R)
  let z : Body 4 := pointBody 0
  obtain ⟨E,ray,realize,span⟩ := fan_body_generators u V.vertex k V.feasible V.onFacet V.bases V.rays
    (facet_cover_of_descriptions u V.vertex k V.description V.bases V.rays)
  let F (i) := (faceRestriction (u i) (P i)).comp E
  let L (i) : (Fin d → ℝ) →ₗ[ℝ] ℝ := (4:ℝ)⁻¹ • ((Q i (b i)).comp (F i))
  have value (i x) : L i x=Q i (b i) (F i x)/4 := by simp [L,div_eq_inv_mul]
  have axis (i) : Q i (b i) (b i)=axisMass (u i) R H := areaFamily.form_body_body ..
  have atR (i) : F i r=b i := by
    change faceRestriction _ _ (E (fun i => supportFn R (u i)))=_
    rw [realize _ gR,faceRestriction_body]; rfl
  obtain ⟨row,diag⟩ := virtual_formulas_from_polytope_formula R z H u P E ray
    (ambientArea R H) (ambientArea z H) (fun i => spatial_area_unconditional (G i))
    (bodyOnFan u V.vertex k) gR (origin_on_fan u k V) span
    (fun X Y Z _ gy gz => fan_face_sum_of_polytopes polytopeFaceSum_four_unconditional
      u k V H gH X Y Z gy gz)
  refine ⟨E,L,realize,?_,?_,?_,?_,?_⟩
  · intro X good i
    have loc : F i (fun j => supportFn X (u j))=ofBody (face (u i) X) := by
      change faceRestriction _ _ (E _)=_
      rw [realize _ good,faceRestriction_body]; rfl
    rw [value,loc]; exact congrArg (fun t : ℝ => t/4) (areaFamily.form_body_body ..)
  · intro i
    rw [value,atR,axis]
    have ne : r i ≠ 0 := (hr i).ne'
    dsimp only [w]; field_simp [ne]; ring
  · intro i x nonneg zi
    obtain ⟨a,c,hx,⟨A,gA,ea⟩,⟨B,gB,eb⟩⟩ := span x
    have heights (t X) (e : E t=ofBody X) (j) : supportFn X (u j)=t j :=
      (congrArg (fun f : supportDifferences 4 => f.val (u j)) e).symm.trans (ray _ _)
    have hxj (j) : x j=a j-c j := congrFun hx j
    have order (j) : supportFn B (u j) ≤ supportFn A (u j) := by
      rw [heights _ _ eb,heights _ _ ea]; linarith only [hxj j,nonneg j]
    have sub := nested_faces V gA gB order i
      (by rw [heights _ _ eb,heights _ _ ea]; linarith only [hxj i,zi])
    have loc (t X) (e : E t=ofBody X) : F i t=ofBody (face (u i) X) := by
      change faceRestriction _ _ (E t)=_; rw [e,faceRestriction_body]; rfl
    have mono := areaFamily.body_mono (G i) (spatial_area_unconditional _) (face (u i) R) sub
    rw [value,hx,map_sub,map_sub,loc _ _ ea,loc _ _ eb]
    apply div_nonneg _ (by norm_num)
    change 0 ≤ areaFamily.form _ _ (ofBody (face (u i) R)) (ofBody (face (u i) A)) -
      areaFamily.form _ _ (ofBody (face (u i) R)) (ofBody (face (u i) B))
    rw [areaFamily.form_body_body,areaFamily.form_body_body,
      mixedQ_comm (G i) (face (u i) R) (face (u i) A),
      mixedQ_comm (G i) (face (u i) R) (face (u i) B)]
    exact sub_nonneg.mpr mono
  · intro x y
    simpa only [value, Nat.cast_one,show (1+3:ℝ)=4 by norm_num] using row x y
  · intro x
    have zero : facetPullback (Fin.cons z H) (ambientArea z H) E x x=0 :=
      zero_reference H _ _ _
    have origin (i) : supportFn z (u i)=0 := by simp [z,point_support,dot]
    have eq := diag x
    simp only [zero,sub_zero,origin,Nat.cast_one,show (1+3:ℝ)=4 by norm_num] at eq
    change facetPullback (Fin.cons R H) _ E x x ≤ _
    rw [eq]
    apply Finset.sum_le_sum
    intro i _
    have bound := local_square (G i) (face (u i) R) (F i x) (ha i)
    change Q i (F i x) (F i x)*axisMass (u i) R H ≤ (Q i (b i) (F i x))^2 at bound
    have term := mul_le_mul_of_nonneg_left ((le_div_iff₀ (ha i)).mpr bound) (hr i).le
    rw [value]
    change r i*(Q i (F i x) (F i x)/4) ≤ (Q i (b i) (F i x)/4)^2 / (axisMass (u i) R H/(4*r i))
    calc
      _ ≤ r i * ((Q i (b i) (F i x))^2 / axisMass (u i) R H) / 4 := by
        rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right term (by norm_num)
      _ = _ := by field_simp [(ha i).ne',(hr i).ne']; ring

end FanBochnerFour
end AFEquality
