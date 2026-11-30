import AFEquality.PositiveMixedVolumes

open Set
open scoped BigOperators
noncomputable section
namespace AFEquality.InductiveAF
open supportDifferences

/-- Inputs to one inductive step. Both measures are for actual convex
bodies, and the scalar inequality refers only to the lower dimension. -/
structure Step (m : ℕ) : Prop where
  ambient : ∀ G : Fin (m+1) → Body (m+3), areaFamily G
  facet : ∀ G : Fin m → Body (m+2), areaFamily G
  facetAF : ∀ G : Fin m → Body (m+2), OrdinaryAF G

variable {m : ℕ}

abbrev dimFactor (m : ℕ) : ℝ := (m:ℝ)+3

theorem dimFactor_pos (m : ℕ) : 0 < dimFactor m := by unfold dimFactor; positivity

def face {n : ℕ} (u : Dir (n+1)) (X : Body (n+1)) : Body n :=
  chartBody (euclideanFacetFrame u).projection (exposedFaceBody u X)

/-- The zero reference annihilates the mixed form on all virtual tests. -/
private theorem zero_reference (H : Fin m → Body (m+3))
    (rep : areaFamily (Fin.cons (pointBody 0) H)) (x y : supportDifferences (m+3)) :
    areaFamily.form (Fin.cons (pointBody 0) H) rep x y = 0 := by
  have kill (X Y : Body (m+3)) : mixedQ (Fin.cons (pointBody 0) H) X Y = 0 := by
    rw [mixedQ_swap_first_reference H X Y, mixedQ_point]
  obtain ⟨X,Y,rfl⟩ := write_diff x
  obtain ⟨U,V,rfl⟩ := write_diff y
  simp only [map_sub,LinearMap.sub_apply,areaFamily.form_body_body,kill,sub_self]

private theorem origin_on_fan {d : ℕ} (u : Fin d → Dir (m+3)) (k : Fin d → ℝ)
    (V : HalfspaceVertexData u k) : bodyOnFan u V.vertex k (pointBody 0) := by
  refine ⟨fun _ => 0,fun _ => 0,?_,?_,?_⟩
  · apply SetLike.coe_injective
    change ({0} : Set (Point (m+3))) = convexHull ℝ (range (fun _ : Fin (V.last+1) => (0 : Point (m+3))))
    rw [range_const,convexHull_singleton]
  · simp [dot]
  · simp [dot]

def axisMass (u : Dir (m+3)) (R : Body (m+3)) (H : Fin m → Body (m+3)) : ℝ :=
  mixedQ (fun j => face u (H j)) (face u R) (face u R)

/-- A positive axis in an actual lower-dimensional facet controls every
virtual test in that facet. -/
private theorem local_square (step : Step m) (G : Fin m → Body (m+2)) (T : Body (m+2)) (x : supportDifferences (m+2))
    (pos : 0 < mixedQ G T T) :
    let Q := areaFamily.form G (step.facet G)
    Q x x * mixedQ G T T ≤ (Q (ofBody T) x)^2 := by
  intro Q
  let b := ofBody T
  have axis : Q b b=mixedQ G T T := areaFamily.form_body_body ..
  have sym := areaFamily.form_sym G (step.facet G) b x
  change Q b x=Q x b at sym
  let a := Q x b / mixedQ G T T
  have ha : a * mixedQ G T T = Q x b := div_mul_cancel₀ _ pos.ne'
  have ortho : Q (x-a • b) b=0 := by simp [smul_eq_mul,axis,ha]
  have bound := areaFamily.primitive_of_AF G (step.facet G)
    (step.facetAF G) T pos (x-a • b) ortho
  change Q (x-a • b) (x-a • b) ≤ 0 at bound
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    axis,sym,ha] at bound
  change _ ≤ (Q b x)^2
  rw [sym,←ha] at *
  nlinarith only [mul_le_mul_of_nonneg_right bound pos.le]

theorem nested_faces {d : ℕ} {u : Fin d → Dir (m+3)} {k : Fin d → ℝ}
    (V : HalfspaceVertexData u k) {A B : Body (m+3)}
    (gA : bodyOnFan u V.vertex k A) (gB : bodyOnFan u V.vertex k B)
    (order : ∀ j, supportFn B (u j) ≤ supportFn A (u j)) (i : Fin d)
    (eq : supportFn B (u i) = supportFn A (u i)) :
    (face (u i) B : Set (Point (m+2))) ⊆ face (u i) A := by
  have global (w) : supportFn B w ≤ supportFn A w := by
    obtain ⟨v,c,hc⟩ := facet_cover_of_descriptions u V.vertex k V.description V.bases V.rays w
    rw [support_in_cone V gB hc,support_in_cone V gA hc]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (order j) (hc.1 j))
  have same : bodyHull B A = A := by
    apply body_support_injective
    apply Subtype.ext; funext w
    exact (support_hull_body B A w).trans (max_eq_right (global w))
  have sub : (B : Set (Point (m+3))) ⊆ A := by
    intro x hx
    rw [←same]
    exact subset_closure (subset_convexHull ℝ _ (Or.inl hx : x ∈ (B : Set (Point (m+3))) ∪ A))
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨mem,tight⟩ := (mem_exposedFaceBody ..).mp hy
  exact ⟨y,(mem_exposedFaceBody ..).mpr ⟨sub mem,tight.trans eq⟩,rfl⟩

/-- Actual mixed volumes on a common simple fan. The row
functionals and the squared-row bound follow from lower-dimensional AF and
the Euclidean facet formula. No ambient AF inequality is assumed. -/
theorem fan_square (step : Step m) {d : ℕ} (u : Fin d → Dir (m+3)) (k : Fin d → ℝ) (V : HalfspaceVertexData u k)
    (R : Body (m+3)) (H : Fin m → Body (m+3))
    (gR : bodyOnFan u V.vertex k R) (gH : ∀ j, bodyOnFan u V.vertex k (H j))
    (hr : ∀ i, 0 < supportFn R (u i)) (ha : ∀ i, 0 < axisMass (u i) R H) :
    let r := fun i => supportFn R (u i)
    let w := fun i => axisMass (u i) R H / (dimFactor m*r i)
    ∃ (E : (Fin d → ℝ) →ₗ[ℝ] supportDifferences (m+3))
      (L : Fin d → (Fin d → ℝ) →ₗ[ℝ] ℝ),
      (∀ X, bodyOnFan u V.vertex k X → E (fun i => supportFn X (u i))=ofBody X) ∧
      (∀ X, bodyOnFan u V.vertex k X → ∀ i, L i (fun j => supportFn X (u j)) =
        mixedQ (fun j => face (u i) (H j)) (face (u i) R) (face (u i) X) / dimFactor m) ∧
      (∀ i, L i r=w i*r i) ∧
      (∀ i x, (∀ j, 0 ≤ x j) → x i=0 → 0 ≤ L i x) ∧
      (∀ x y, areaFamily.form _ (step.ambient (Fin.cons R H)) (E x) (E y)=∑ i, x i*L i y) ∧
      (∀ x, areaFamily.form _ (step.ambient (Fin.cons R H)) (E x) (E x) ≤ ∑ i, (L i x)^2/w i) := by
  intro r w
  let P (i : Fin d) := (euclideanFacetFrame (u i)).projection
  let G (i : Fin d) (j : Fin m) := face (u i) (H j)
  let Q (i) := areaFamily.form (G i) (step.facet _)
  let b (i) := ofBody (face (u i) R)
  let z : Body (m+3) := pointBody 0
  obtain ⟨E,ray,realize,span⟩ := fan_body_generators u V.vertex k V.feasible V.onFacet V.bases V.rays
    (facet_cover_of_descriptions u V.vertex k V.description V.bases V.rays)
  let F (i) := (faceRestriction (u i) (P i)).comp E
  let L (i) : (Fin d → ℝ) →ₗ[ℝ] ℝ := (dimFactor m)⁻¹ • ((Q i (b i)).comp (F i))
  have value (i x) : L i x=Q i (b i) (F i x)/dimFactor m := by simp [L,div_eq_inv_mul]
  have axis (i) : Q i (b i) (b i)=axisMass (u i) R H := areaFamily.form_body_body ..
  have atR (i) : F i r=b i := by
    change faceRestriction _ _ (E (fun i => supportFn R (u i)))=_
    rw [realize _ gR,faceRestriction_body]; rfl
  obtain ⟨row,diag⟩ := virtual_formulas_from_polytope_formula R z H u P E ray
    (step.ambient (Fin.cons R H)) (step.ambient (Fin.cons z H)) (fun i => step.facet (G i))
    (bodyOnFan u V.vertex k) gR (origin_on_fan u k V) span
    (fun X Y Z _ gy gz => fan_face_sum_of_polytopes (polytopeFaceSum_of_ambient_area step.ambient)
      u k V H gH X Y Z gy gz)
  refine ⟨E,L,realize,?_,?_,?_,?_,?_⟩
  · intro X good i
    have loc : F i (fun j => supportFn X (u j))=ofBody (face (u i) X) := by
      change faceRestriction _ _ (E _)=_
      rw [realize _ good,faceRestriction_body]; rfl
    rw [value,loc]; exact congrArg (fun t : ℝ => t/dimFactor m) (areaFamily.form_body_body ..)
  · intro i
    rw [value,atR,axis]
    have ne : r i ≠ 0 := (hr i).ne'
    dsimp only [w]; field_simp [ne,(dimFactor_pos m).ne']; ring
  · intro i x nonneg zi
    obtain ⟨a,c,hx,⟨A,gA,ea⟩,⟨B,gB,eb⟩⟩ := span x
    have heights (t X) (e : E t=ofBody X) (j) : supportFn X (u j)=t j :=
      (congrArg (fun f : supportDifferences (m+3) => f.val (u j)) e).symm.trans (ray _ _)
    have hxj (j) : x j=a j-c j := congrFun hx j
    have order (j) : supportFn B (u j) ≤ supportFn A (u j) := by
      rw [heights _ _ eb,heights _ _ ea]; linarith only [hxj j,nonneg j]
    have sub := nested_faces V gA gB order i
      (by rw [heights _ _ eb,heights _ _ ea]; linarith only [hxj i,zi])
    have loc (t X) (e : E t=ofBody X) : F i t=ofBody (face (u i) X) := by
      change faceRestriction _ _ (E t)=_; rw [e,faceRestriction_body]; rfl
    have mono := areaFamily.body_mono (G i) (step.facet _) (face (u i) R) sub
    rw [value,hx,map_sub,map_sub,loc _ _ ea,loc _ _ eb]
    apply div_nonneg _ (dimFactor_pos m).le
    change 0 ≤ areaFamily.form _ _ (ofBody (face (u i) R)) (ofBody (face (u i) A)) -
      areaFamily.form _ _ (ofBody (face (u i) R)) (ofBody (face (u i) B))
    rw [areaFamily.form_body_body,areaFamily.form_body_body,
      mixedQ_comm (G i) (face (u i) R) (face (u i) A),
      mixedQ_comm (G i) (face (u i) R) (face (u i) B)]
    exact sub_nonneg.mpr mono
  · intro x y
    simpa only [value] using row x y
  · intro x
    have zero : facetPullback (Fin.cons z H) (step.ambient (Fin.cons z H)) E x x=0 :=
      zero_reference H _ _ _
    have origin (i) : supportFn z (u i)=0 := by simp [z,point_support,dot]
    have eq := diag x
    simp only [zero,sub_zero,origin] at eq
    change facetPullback (Fin.cons R H) _ E x x ≤ _
    rw [eq]
    apply Finset.sum_le_sum
    intro i _
    have bound := local_square step (G i) (face (u i) R) (F i x) (ha i)
    change Q i (F i x) (F i x)*axisMass (u i) R H ≤ (Q i (b i) (F i x))^2 at bound
    have term := mul_le_mul_of_nonneg_left ((le_div_iff₀ (ha i)).mpr bound) (hr i).le
    rw [value]
    change r i*(Q i (F i x) (F i x)/dimFactor m) ≤ (Q i (b i) (F i x)/dimFactor m)^2 / (axisMass (u i) R H/(dimFactor m*r i))
    calc
      _ ≤ r i * ((Q i (b i) (F i x))^2 / axisMass (u i) R H) / dimFactor m := by
        rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right term (dimFactor_pos m).le
      _ = _ := by field_simp [(ha i).ne',(hr i).ne',(dimFactor_pos m).ne']; ring


open private AFEquality.FanBochnerFour.eigen_upper from AFEquality.FacetEigenvalues in
/-- Every positive generalized eigenvalue on an actual regular fan equals one.
This conclusion alone places no bound on the multiplicity of one. -/
theorem fan_modes (step : Step m) {d : ℕ} (u : Fin d → Dir (m+3)) (k : Fin d → ℝ) (V : HalfspaceVertexData u k)
    (R : Body (m+3)) (H : Fin m → Body (m+3))
    (gR : bodyOnFan u V.vertex k R) (gH : ∀ j, bodyOnFan u V.vertex k (H j))
    (hr : ∀ i, 0 < supportFn R (u i)) (ha : ∀ i, 0 < axisMass (u i) R H) :
    let r := fun i => supportFn R (u i)
    let w := fun i => axisMass (u i) R H / (dimFactor m*r i)
    ∃ (E : (Fin d → ℝ) →ₗ[ℝ] supportDifferences (m+3))
      (L : Fin d → (Fin d → ℝ) →ₗ[ℝ] ℝ),
      (∀ X, bodyOnFan u V.vertex k X → E (fun i => supportFn X (u i))=supportDifferences.ofBody X) ∧
      (∀ X, bodyOnFan u V.vertex k X → ∀ i, L i (fun j => supportFn X (u j)) =
        mixedQ (fun j => face (u i) (H j)) (face (u i) R) (face (u i) X) / dimFactor m) ∧
      (∀ i, L i r=w i*r i) ∧
      (∀ i x, (∀ j, 0 ≤ x j) → x i=0 → 0 ≤ L i x) ∧
      (∀ x y, areaFamily.form _ (step.ambient (Fin.cons R H)) (E x) (E y)=∑ i, x i*L i y) ∧
      (∀ t (x : Fin d → ℝ), x≠0 → (∀ i, L i x=t*w i*x i) → t≤0 ∨ t=1) := by
  intro r w
  obtain ⟨E,L,realize,bodyrow,fix,positive,row,square⟩ := fan_square step u k V R H gR gH hr ha
  refine ⟨E,L,realize,bodyrow,fix,positive,row,?_⟩
  intro t x nz eig
  have hw (i) : 0 < w i := div_pos (ha i) (mul_pos (dimFactor_pos m) (hr i))
  have upper := AFEquality.FanBochnerFour.eigen_upper r w L hr hw fix positive t x nz eig
  by_cases pt : 0 < t
  · right
    apply upper.antisymm
    let massValue := ∑ i, w i*(x i)^2
    have mass : 0 < massValue := by
      obtain ⟨j,hj⟩ : ∃ j, x j≠0 := by
        by_contra! none; exact nz (funext none)
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
        ⟨j,Finset.mem_univ _,mul_pos (hw j) (sq_pos_of_ne_zero hj)⟩
    have eq₁ : (∑ i, x i*L i x)=t*massValue := by
      dsimp [massValue]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [eig]; ring)
    have eq₂ : (∑ i, (L i x)^2/w i)=t^2*massValue := by
      dsimp [massValue]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [eig]; field_simp [(hw i).ne']; ring)
    have bound := square x
    rw [row,eq₁,eq₂] at bound
    have step : t ≤ t^2 := le_of_mul_le_mul_right bound mass
    by_contra! h
    nlinarith only [step,mul_pos pt (sub_pos.mpr h)]
  · left; exact le_of_not_gt pt


/-- A certificate using only facet mixed volumes for two facets
incident to a common vertex. Its two height arrays differ by one at j. -/
def edgeIncrease {d : ℕ} (u : Fin d → Dir (m+3)) (k : Fin d → ℝ) (V : HalfspaceVertexData u k)
    (R : Body (m+3)) (H : Fin m → Body (m+3)) (i j : Fin d) : Prop :=
  ∃ A B : Body (m+3), bodyOnFan u V.vertex k A ∧ bodyOnFan u V.vertex k B ∧
    (fun l => supportFn A (u l)-supportFn B (u l))=Pi.single j (1:ℝ) ∧
    mixedQ (fun t => face (u i) (H t)) (face (u i) R) (face (u i) B) <
      mixedQ (fun t => face (u i) (H t)) (face (u i) R) (face (u i) A)

open private AFEquality.FanBochnerFour.determinant from AFEquality.FanNumericalFour in
/-- Numerical AF on a given common simple fan, under an
explicit strict-increase test on incident lower-dimensional facets. -/
theorem ordinary_on_fan (step : Step m) {d : ℕ} (u : Fin d → Dir (m+3)) (k : Fin d → ℝ)
    (V : HalfspaceVertexData u k) (R : Body (m+3)) (H : Fin m → Body (m+3))
    (gR : bodyOnFan u V.vertex k R) (gH : ∀ j, bodyOnFan u V.vertex k (H j))
    (hr : ∀ i, 0 < supportFn R (u i)) (ha : ∀ i, 0 < axisMass (u i) R H)
    (strict : ∀ v i j, i ≠ j → dot (u i).val (V.vertex v)=k i →
      dot (u j).val (V.vertex v)=k j → edgeIncrease u k V R H i j)
    (X Y : Body (m+3)) (gX : bodyOnFan u V.vertex k X) (gY : bodyOnFan u V.vertex k Y) :
    mixedQ (Fin.cons R H) X X*mixedQ (Fin.cons R H) Y Y ≤ (mixedQ (Fin.cons R H) X Y)^2 := by
  let h (T : Body (m+3)) (i) := supportFn T (u i)
  let r := h R
  let w (i) := axisMass (u i) R H / (dimFactor m*r i)
  have hw (i) : 0 < w i := div_pos (ha i) (mul_pos (dimFactor_pos m) (hr i))
  obtain ⟨E,L,realize,atBody,fix,positive,row,modes⟩ := fan_modes step u k V R H gR gH hr ha
  let q := facetPullback (Fin.cons R H) (step.ambient (Fin.cons R H)) E
  have sym (a b) : q a b=q b a := areaFamily.form_sym _ _ _ _
  have jump (v i j) (ne : i≠j) (hi : dot (u i).val (V.vertex v)=k i)
      (hj : dot (u j).val (V.vertex v)=k j) : 0 < L i (Pi.single j 1) := by
    obtain ⟨A,B,gA,gB,changeHeight,increase⟩ := strict v i j ne hi hj
    change h A-h B=Pi.single j (1:ℝ) at changeHeight
    rw [←changeHeight,map_sub]
    change 0 < L i (fun l => supportFn A (u l))-L i (fun l => supportFn B (u l))
    rw [atBody _ gA,atBody _ gB]
    exact sub_pos.mpr (div_lt_div_of_pos_right increase (dimFactor_pos m))
  have pr (z) (hz : q z r=0) : q z z≤0 := by
    change areaFamily.form _ (step.ambient (Fin.cons R H)) (E z) (E z)≤0
    rw [row]
    apply FanBochnerFour.row_primitive r w L hw
    · intro a b; exact (row a b).symm.trans ((sym a b).trans (row b a))
    · intro t a ne eq pt
      rcases modes t a ne eq with neg|one
      · exact ((not_le_of_gt pt) neg).elim
      · subst t
        exact fan_fixed_space (show 1 < m+3 by omega) u k V r w L hr fix positive jump a (by simpa using eq)
    · change areaFamily.form _ (step.ambient (Fin.cons R H)) (E z) (E r)=0 at hz
      rw [row] at hz
      calc
        _ = ∑ i, z i*L i r := Finset.sum_congr rfl (fun i _ => by rw [fix]; change _=z i*(w i*r i); ring)
        _ = 0 := hz
  have eval (T U : Body (m+3)) (gt : bodyOnFan u V.vertex k T) (gu : bodyOnFan u V.vertex k U) :
      q (h T) (h U)=mixedQ (Fin.cons R H) T U := by
    change areaFamily.form _ (step.ambient (Fin.cons R H)) (E (fun i => supportFn T (u i))) (E (fun i => supportFn U (u i)))=_
    rw [realize _ gt,realize _ gu,areaFamily.form_body_body]
  have nn : 0 ≤ q (h X) (h X) := (eval X X gX gX).symm ▸ areaFamily.nonneg_body _ (step.ambient (Fin.cons R H)) X X
  simpa only [eval X X gX gX,eval Y Y gY gY,eval X Y gX gY] using AFEquality.FanBochnerFour.determinant q sym r pr (h X) (h Y) nn


end AFEquality.InductiveAF
