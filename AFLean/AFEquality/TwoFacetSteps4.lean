import AFEquality.IntrinsicGeometry
import AFEquality.SimplexMoment
import AFEquality.FixedAxisLimit4

open MeasureTheory Filter Set
open scoped Topology BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

abbrev ordinaryAF4 (C D : Body 4) :=
  ∀ X Y, mixedQ (m := 2) ![C,D] X X * mixedQ ![C,D] Y Y ≤ (mixedQ ![C,D] X Y)^2

abbrev pairForm4 (C D : Body 4) := areaFamily.form (m := 2) ![C,D] (pairArea4 C D)
abbrev pairMoment4 (C D : Body 4) := areaFamily.moment (m := 2) ![C,D] (pairArea4 C D)
def facetEnergy4 (C D T : Body 4) (z : supportDifferences 4) : ℝ :=
  Real.sqrt (mixedQ (m := 2) ![C,D] T T * energySq (pairForm4 C D) (ofBody T) z)
def facetError4 (C D T : Body 4) (z : supportDifferences 4) (v : Point 4) : ℝ :=
  pairMoment4 C D T (absVal (z-ofBody (pointBody v)))

private theorem swap_refs (C D X Y : Body 4) :
    mixedQ (m := 2) ![C,D] X Y = mixedQ (m := 2) ![D,C] X Y :=
  (mixedQ_swap_pairs4 ..).trans ((mixedQ_comm _ C D).trans (mixedQ_swap_pairs4 ..))

private theorem swap_moment (C D Z : Body 4) (z : supportDifferences 4) :
    pairMoment4 C D Z z = pairMoment4 D C Z z := by
  obtain ⟨X,Y,rfl⟩ := write_diff z
  simp only [map_sub,areaFamily.moment_body,swap_refs C D]

private theorem swap_form (C D : Body 4) (x y : supportDifferences 4) :
    pairForm4 C D x y = pairForm4 D C x y := by
  obtain ⟨X,Y,rfl⟩ := write_diff y
  simp only [map_sub,areaFamily.form_body_right,swap_moment C D]

/-- Inputs to one four-dimensional facet calculation. The only numerical identity
supplied is the ordinary mixed face formula on genuine test bodies. -/
structure FaceGeometry4 {ι : Type*} [Fintype ι] (R H T : Body 4) (u : ι → Dir 4)
    (good : Body 4 → Prop) where
  chart : ι → Point 4 →L[ℝ] Point 3
  reference : good R
  target : good T
  origin : (0 : Point 4) ∈ T
  nested : (T : Set (Point 4)) ⊆ R
  positive : ∀ i, 0 < supportFn R (u i)
  facetInterior : ∀ i, (interior (chartBody (chart i) (exposedFaceBody (u i) R) : Set (Point 3))).Nonempty
  localArea : ∀ i, areaFamily (m := 1) (fun j => chartBody (chart i) (exposedFaceBody (u i) (![H] j)))
  localAF : ∀ i, let refs := fun j : Fin 1 => chartBody (chart i) (exposedFaceBody (u i) (![H] j))
                 ∀ X Y, mixedQ refs X X * mixedQ refs Y Y ≤ (mixedQ refs X Y)^2
  face : ∀ (X Y Z : Body 4), good Y → good Z → mixedQ (m := 2) ![Z,H] X Y =
    ∑ i, supportFn X (u i) * (mixedQ (m := 1) (fun j =>
      chartBody (chart i) (exposedFaceBody (u i) (![H] j)))
      (chartBody (chart i) (exposedFaceBody (u i) Y))
      (chartBody (chart i) (exposedFaceBody (u i) Z))/4)

structure FacetInputs4 {ι : Type*} [Fintype ι] (R H T : Body 4) (u : ι → Dir 4)
    (E : (ι → ℝ) →ₗ[ℝ] supportDifferences 4) where
  good : Body 4 → Prop
  geometry : FaceGeometry4 R H T u good
  ray : ∀ a i, (E a).val (u i) = a i
  realize : ∀ X, good X → E (fun i => supportFn X (u i)) = ofBody X
  span : ∀ x, ∃ a b, x=a-b ∧ (∃ A, good A ∧ E a=ofBody A) ∧ (∃ G, good G ∧ E b=ofBody G)

theorem FacetInputs4.step {ι : Type*} [Fintype ι] {R H T : Body 4} {u : ι → Dir 4}
    {E : (ι → ℝ) →ₗ[ℝ] supportDifferences 4} (s : FacetInputs4 R H T u E)
    (aq : ordinaryAF4 R H) (ap : ordinaryAF4 T H)
    (pos : 0 < mixedQ (m := 2) ![T,H] T T) (x : ι → ℝ) :
    ∃ y : ι → ℝ, facetEnergy4 T H T (E y) ≤ 9*facetEnergy4 R H T (E x) ∧
      ∀ v, facetError4 R H T (E x) v ≤
       8*(mixedQ (m := 2) ![R,H] T T/mixedQ ![T,H] T T)*facetEnergy4 R H T (E x) +
       2*(mixedQ (m := 2) ![R,H] T T/mixedQ ![T,H] T T)*facetError4 T H T (E y) v := by
  have inc (A D : Body 4) : mixedQ (m := 2) ![A,D] T T ≤ mixedQ ![A,D] R R := by
    apply (mixedQ_first_mono4 A D T s.geometry.nested).trans
    rw [mixedQ_comm _ R T]
    exact mixedQ_first_mono4 A D R s.geometry.nested
  have pr := pos.trans_le (inc T H)
  have qr := pr.trans_le (mixedQ_references_mono4 R R s.geometry.nested (Subset.rfl : (H : Set (Point 4)) ⊆ H))
  obtain ⟨y,_,go,back⟩ := polytope_forward_reverse (m := 1) R T ![H] u s.geometry.chart s.good
    s.geometry.reference s.geometry.target E s.ray s.realize s.span s.geometry.origin s.geometry.nested s.geometry.positive s.geometry.facetInterior
    (pairArea4 R H) (pairArea4 T H) s.geometry.localArea qr pr pos aq ap s.geometry.localAF
    (fun X Y Z hY hZ => by
      have e : ((1:ℕ):ℝ)+3=4 := by norm_num
      simpa only [e] using s.geometry.face X Y Z hY hZ) x
  have joint := intrinsic_geometric_step (m := 1) R T ![H] (pairArea4 R H) (pairArea4 T H)
    s.geometry.nested aq ap pos (E x) (E y) go back
  refine ⟨y,?_⟩
  simpa only [areaFamily.form_body_body,facetEnergy4,facetError4] using joint

/-- Both replacements, with the swap in the middle, terminate at the same
translation supplied by the simplex measure. The factor uses actual masses. -/
theorem two_facet_steps4 {ι : Type*} [Fintype ι] (C D T : Body 4)
    (u : ι → Dir 4) (E : (ι → ℝ) →ₗ[ℝ] supportDifferences 4)
    (s : FacetInputs4 C D T u E) (s' : FacetInputs4 D T T u E)
    (af : ∀ A G : Body 4, ordinaryAF4 A G)
    (pos : 0 < mixedQ (m := 2) ![T,T] T T)
    (normals : Fin 4 → Dir 4) (w : Dir 4) (b : Basis (Fin 4) ℝ (Point 4))
    (hb : ∀ i, b i = (normals i).val)
    (supp : ∀ x ∈ measureSupport (actualMixedArea4 T T T), x=w ∨ ∃ i, x=normals i)
    (x : ι → ℝ) :
    ∃ v, facetError4 C D T (E x) v ≤
      476*(mixedQ (m := 2) ![C,D] T T/mixedQ ![T,T] T T)*facetEnergy4 C D T (E x) := by
  let b₀ := mixedQ (m := 2) ![C,D] T T
  let b₁ := mixedQ (m := 2) ![T,D] T T
  let b₂ := mixedQ (m := 2) ![T,T] T T
  have mono : b₂ ≤ b₁ := mixedQ_references_mono4 T T Subset.rfl s'.geometry.nested
  have p₁ : 0 < b₁ := pos.trans_le mono
  have p₀ : 0 < b₀ := p₁.trans_le (mixedQ_references_mono4 T T s.geometry.nested Subset.rfl)
  obtain ⟨y,g₀,k₀⟩ := s.step (af C D) (af T D) p₁ x
  obtain ⟨z,g₁,k₁⟩ := s'.step (af D T) (af T T) pos y
  have same : (pairArea4 T T T).choose = actualMixedArea4 T T T :=
    (existsUnique_mixedArea4 T T T).unique (pairArea4 T T T).choose_spec (actualMixedArea4_represents ..)
  obtain ⟨v,last⟩ := simplex_terminal_energy (m := 2) ![T,T] (pairArea4 T T) T normals w b hb
    (same.symm ▸ supp) (af T T) pos (E z)
  have en (A G : Body 4) (j) : facetEnergy4 A G T (E j) = facetEnergy4 G A T (E j) := by
    simp only [facetEnergy4,energySq,swap_form A G,swap_refs A G]
  have er (A G : Body 4) (j) : facetError4 A G T (E j) v = facetError4 G A T (E j) v :=
    swap_moment .. 
  have tail : facetError4 T T T (E z) v ≤ facetEnergy4 T T T (E z) := by
    simpa only [facetError4,facetEnergy4,areaFamily.form_body_body] using last
  have l₀ := k₀ v
  have l₁ := k₁ v
  rw [er D T,en D T,swap_refs D T] at l₁
  rw [en D T] at g₁
  change facetError4 C D T (E x) v ≤ 8*(b₀/b₁)*facetEnergy4 C D T (E x) +
    2*(b₀/b₁)*facetError4 T D T (E y) v at l₀
  change facetError4 T D T (E y) v ≤ 8*(b₁/b₂)*facetEnergy4 T D T (E y) +
    2*(b₁/b₂)*facetError4 T T T (E z) v at l₁
  have h₁ : facetError4 T D T (E y) v ≤ 26*(b₁/b₂)*facetEnergy4 T D T (E y) := by
    linarith only [l₁,mul_le_mul_of_nonneg_left (tail.trans g₁) (by positivity : 0 ≤ 2*(b₁/b₂))]
  have rat : b₀/b₁ ≤ b₀/b₂ := div_le_div_of_nonneg_left p₀.le pos mono
  have cancel : b₀/b₁*(b₁/b₂) = b₀/b₂ := by field_simp [p₁.ne']
  refine ⟨v,?_⟩
  change _ ≤ 476*(b₀/b₂)*facetEnergy4 C D T (E x)
  have term := mul_le_mul_of_nonneg_right rat (Real.sqrt_nonneg _ :
    0 ≤ facetEnergy4 C D T (E x))
  have mid := (mul_le_mul_of_nonneg_left g₀ (by positivity : 0 ≤ 26*(b₁/b₂)))
  have all' := mul_le_mul_of_nonneg_left (h₁.trans mid) (by positivity : 0 ≤ 2*(b₀/b₁))
  change b₀/b₁*facetEnergy4 C D T (E x) ≤ b₀/b₂*facetEnergy4 C D T (E x) at term
  calc
    _ ≤ _ := l₀.trans (add_le_add_left all' _)
    _ = 8*(b₀/b₁*facetEnergy4 C D T (E x)) +
        468*((b₀/b₁)*(b₁/b₂))*facetEnergy4 C D T (E x) := by ring
    _ ≤ _ := by rw [cancel]; linarith only [term]

end AFEquality
