import AFEquality.VirtualMoment

open Set
open scoped BigOperators Pointwise
noncomputable section
namespace AFEquality
open supportDifferences

private def dotMap {n : ℕ} (v : Point n) : Point n →ₗ[ℝ] ℝ :=
  ∑ i : Fin n, v i • LinearMap.proj i

private theorem dotMap_apply {n : ℕ} (v x : Point n) : dotMap v x = dot v x := by
  simp [dotMap,dot,LinearMap.sum_apply,smul_eq_mul]

private theorem flipDot {n : ℕ} (x y : Point n) : dot x y = dot y x := by
  simp [dot,mul_comm]

theorem body_support_injective {n : ℕ} :
    Function.Injective (ofBody (n := n)) := by
  intro X Y same
  have inc (U V : Body n) (e : ofBody U = ofBody V) : (U : Set (Point n)) ⊆ V := by
    intro x hx
    by_contra bad
    obtain ⟨l,b,sep,lt⟩ := geometric_hahn_banach_closed_point V.convex V.isCompact.isClosed bad
    let d : Point n := fun i => l (Pi.single i 1)
    have val (z : Point n) : dot z d = l z := by
      have eq : ∑ j : Fin n, z j • (Pi.single j 1 : Point n) = z := by
        ext j; simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
      conv_rhs => rw [←eq]
      simp [d,dot,map_sum,map_smul,smul_eq_mul]
    have pos : 0 < dot d d := by
      by_contra! nonpos
      have zero : d=0 := by
        funext i
        have hi : d i * d i ≤ dot d d := Finset.single_le_sum
          (fun j _ => mul_self_nonneg (d j)) (Finset.mem_univ i)
        change d i = 0
        nlinarith only [hi,nonpos,sq_nonneg (d i)]
      have l0 (z) : l z = 0 := by rw [←val,zero]; simp [dot]
      obtain ⟨y,hy⟩ := V.nonempty
      simpa only [l0,lt_self_iff_false] using (sep y hy).trans lt
    let s := (Real.sqrt (dot d d))⁻¹
    have ps : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr pos)
    have unit : dot (s • d) (s • d)=1 := by
      have scale (z t : Point n) : dot (s • z) t = s * dot z t := by
        rw [flipDot,←dotMap_apply,map_smul,smul_eq_mul,dotMap_apply,flipDot]
      rw [scale,flipDot,scale]
      dsimp [s]; field_simp [(Real.sqrt_pos.mpr pos).ne']
    let u : Dir n := ⟨s • d,unit⟩
    have normal (z : Point n) : dot u.val z = s*l z := by
      change dot (s • d) z = _
      rw [flipDot,←dotMap_apply,map_smul,smul_eq_mul,dotMap_apply,val]
    have e' : supportFn U u = supportFn V u := congrArg (fun f : supportDifferences n => f.val u) e
    have hx' := point_le_support U x hx u
    rw [flipDot,normal,e'] at hx'
    have bound : supportFn V u ≤ s*b := by
      apply csSup_le (V.nonempty.image _)
      rintro _ ⟨y,hy,rfl⟩
      change dot u.val y ≤ s*b
      rw [normal]; exact mul_le_mul_of_nonneg_left (sep y hy).le ps.le
    exact (not_le_of_gt lt) ((mul_le_mul_left ps).mp (hx'.trans bound))
  exact ConvexBody.ext ((inc _ _ same).antisymm (inc _ _ same.symm))

/-- The actual exposed face, in the ambient coordinates. -/
def exposedFaceBody {n : ℕ} (u : Dir n) (X : Body n) : Body n where
  carrier := (X : Set (Point n)) ∩ {x | dotMap u.val x = supportFn X u}
  convex' := X.convex.inter (convex_hyperplane (dotMap u.val).isLinear _)
  isCompact' := X.isCompact.inter_right (isClosed_eq ((dotMap u.val).continuous_of_finiteDimensional) continuous_const)
  nonempty' := by
    obtain ⟨x,hx,mx⟩ := X.isCompact.exists_isMaxOn X.nonempty (dot_continuous u.val).continuousOn
    refine ⟨x,hx,?_⟩
    change dotMap u.val x = supportFn X u
    rw [dotMap_apply]; apply le_antisymm
    · rw [flipDot]; exact point_le_support _ _ hx _
    · exact csSup_le (X.nonempty.image _) (fun _ ⟨y,hy,e⟩ => e ▸ mx hy)

theorem mem_exposedFaceBody {n : ℕ} (u : Dir n) (X : Body n) (x : Point n) :
    x ∈ exposedFaceBody u X ↔ x ∈ X ∧ dot u.val x = supportFn X u := by
  change (x ∈ X ∧ dotMap u.val x=supportFn X u) ↔ _
  rw [dotMap_apply]

theorem face_add {n : ℕ} (u : Dir n) (X Y : Body n) :
    exposedFaceBody u (X+Y) = exposedFaceBody u X + exposedFaceBody u Y := by
  ext z
  constructor
  · rintro ⟨⟨x,hx,y,hy,rfl⟩,eq⟩
    change dotMap u.val (x+y) = supportFn (X+Y) u at eq
    rw [map_add,support_add_body] at eq
    have bx : dotMap u.val x ≤ supportFn X u := by rw [dotMap_apply,flipDot]; exact point_le_support _ _ hx _
    have by' : dotMap u.val y ≤ supportFn Y u := by rw [dotMap_apply,flipDot]; exact point_le_support _ _ hy _
    exact ⟨x,⟨hx,by change dotMap u.val x = _; linarith⟩,
      y,⟨hy,by change dotMap u.val y = _; linarith⟩,rfl⟩
  · rintro ⟨x,⟨hx,ex⟩,y,⟨hy,ey⟩,rfl⟩
    refine ⟨⟨x,hx,y,hy,rfl⟩,?_⟩
    change dotMap u.val (x+y) = supportFn (X+Y) u
    rw [map_add,show dotMap u.val x = supportFn X u from ex,
      show dotMap u.val y = supportFn Y u from ey,support_add_body]

theorem face_scale {n : ℕ} (u : Dir n) (X : Body n) {a : ℝ} (ha : 0 < a) :
    exposedFaceBody u (a • X) = a • exposedFaceBody u X := by
  ext z
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,eq⟩
    change dotMap u.val (a • x) = supportFn (a • X) u at eq
    rw [map_smul,smul_eq_mul,support_scale_body _ _ ha.le] at eq
    exact ⟨x,⟨hx,mul_left_cancel₀ ha.ne' eq⟩,rfl⟩
  · rintro ⟨x,⟨hx,eq⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    change dotMap u.val (a • x) = _
    rw [map_smul,smul_eq_mul,show dotMap u.val x = _ from eq,support_scale_body _ _ ha.le]

/-- A linear chart sends a face into coordinates in the target Euclidean space. -/
def chartBody {n k : ℕ} (P : Point n →L[ℝ] Point k) (X : Body n) : Body k where
  carrier := P '' (X : Set (Point n))
  convex' := X.convex.linear_image P.toLinearMap
  isCompact' := X.isCompact.image P.continuous
  nonempty' := X.nonempty.image P

theorem chart_add {n k : ℕ} (P : Point n →L[ℝ] Point k) (X Y : Body n) :
    chartBody P (X+Y) = chartBody P X + chartBody P Y := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,(P.map_add x y).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x+y,⟨x,hx,y,hy,rfl⟩,P.map_add x y⟩

theorem chart_scale {n k : ℕ} (P : Point n →L[ℝ] Point k) (X : Body n) (a : ℝ) :
    chartBody P (a • X) = a • chartBody P X := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(P.map_smul a x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨a • x,⟨x,hx,rfl⟩,P.map_smul a x⟩

/-- Taking the exposed face and projecting into any linear coordinates extends to
a genuine linear map on all virtual support functions. No fan or smoothness
hypothesis is required, and the result is independent of both representatives. -/
theorem virtual_face_map {n k : ℕ} (u : Dir n) (P : Point n →L[ℝ] Point k) :
    ∃ T : supportDifferences n →ₗ[ℝ] supportDifferences k,
      ∀ X, T (ofBody X) = ofBody (chartBody P (exposedFaceBody u X)) := by
  let A (X : Body n) := ofBody (chartBody P (exposedFaceBody u X))
  have add (X Y) : A (X+Y) = A X + A Y := by simp only [A,face_add,chart_add,ofBody_add]
  have scale (X) (a : ℝ) (ha : 0 < a) : A (a • X) = a • A X := by
    simp only [A,face_scale u X ha,chart_scale,ofBody_scale _ ha.le]
  choose X Y rep using (write_diff (n := n))
  let L (f : supportDifferences n) := A (X f) - A (Y f)
  have any (f) (U V : Body n) (eq : f = ofBody U-ofBody V) : L f = A U - A V := by
    have h : ofBody (X f) - ofBody (Y f) = ofBody U - ofBody V := (rep f).symm.trans eq
    have b : X f + V = U + Y f := body_support_injective (by rw [ofBody_add,ofBody_add]; exact sub_eq_sub_iff_add_eq_add.mp h)
    have he := congrArg A b
    rw [add,add] at he
    exact sub_eq_sub_iff_add_eq_add.mpr he
  have la (f g) : L (f+g) = L f+L g := by
    rw [any (f+g) (X f + X g) (Y f + Y g) (by rw [ofBody_add,ofBody_add]; nth_rw 1 [rep f,rep g]; abel)]
    dsimp only [L]; rw [add,add]; abel
  have lp (a : ℝ) (ha : 0 < a) (f) : L (a • f) = a • L f := by
    have reprScaled : a • f = ofBody (a • X f)-ofBody (a • Y f) := by
      simpa only [ofBody_scale _ ha.le,smul_sub] using congrArg (fun z : supportDifferences n => a • z) (rep f)
    rw [any _ _ _ reprScaled]
    simp only [scale _ _ ha,L,smul_sub]
  have l0 : L 0 = 0 := by have h := la 0 0; simpa using h
  have ln (f) : L (-f) = -L f := eq_neg_of_add_eq_zero_left (by rw [←la,neg_add_cancel,l0])
  let T : supportDifferences n →ₗ[ℝ] supportDifferences k :=
    { toFun := L
      map_add' := la
      map_smul' := by
        intro a f
        rcases lt_trichotomy 0 a with ha|ha|ha
        · exact lp a ha f
        · simp [←ha,l0]
        · have h := lp (-a) (neg_pos.mpr ha) f
          change L (a • f) = a • L f
          apply neg_injective
          calc
            -L (a • f) = L (-(a • f)) := (ln _).symm
            _ = L ((-a) • f) := congrArg L (_root_.neg_smul a f).symm
            _ = (-a) • L f := h
            _ = -(a • L f) := _root_.neg_smul a (L f) }
  refine ⟨T,?_⟩
  intro Z
  have h := any (ofBody Z) (Z+Z) Z (by rw [ofBody_add,add_sub_cancel_right])
  simpa only [add,add_sub_cancel_right] using h

/-- Coordinate map for one facet, characterized on all actual convex bodies. -/
def faceRestriction {n k : ℕ} (u : Dir n) (P : Point n →L[ℝ] Point k) :
    supportDifferences n →ₗ[ℝ] supportDifferences k := (virtual_face_map u P).choose

theorem faceRestriction_body {n k : ℕ} (u : Dir n) (P : Point n →L[ℝ] Point k) (X : Body n) :
    faceRestriction u P (ofBody X) = ofBody (chartBody P (exposedFaceBody u X)) :=
  (virtual_face_map u P).choose_spec X

theorem faceRestriction_unique {n k : ℕ} (u : Dir n) (P : Point n →L[ℝ] Point k)
    (T : supportDifferences n →ₗ[ℝ] supportDifferences k)
    (onBodies : ∀ X, T (ofBody X) = ofBody (chartBody P (exposedFaceBody u X))) :
    T = faceRestriction u P := by
  apply LinearMap.ext
  intro f
  obtain ⟨X,Y,rfl⟩ := write_diff f
  rw [map_sub,map_sub,onBodies,onBodies,faceRestriction_body,faceRestriction_body]

end AFEquality
