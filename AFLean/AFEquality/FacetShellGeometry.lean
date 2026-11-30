import AFEquality.FacetVolumeUpper

open MeasureTheory Set Filter
open scoped BigOperators Pointwise Topology
noncomputable section
namespace AFEquality

/-- Contract the face toward a point on it by replacing f with (1-e)f+ep. -/
def contractedFacet {n : ℕ} (F : Body n) (p : Point n) (e : ℝ) : Body n :=
  pointBody (e • p)+(1-e) • F

theorem mem_contractedFacet {n : ℕ} (F : Body n) (p x : Point n) (e : ℝ) :
    x ∈ contractedFacet F p e ↔ ∃ f ∈ F, e • p+(1-e) • f=x := by
  constructor
  · rintro ⟨a,ha,_,⟨f,hf,rfl⟩,eq⟩
    change a=e • p at ha; exact ⟨f,hf,ha ▸ eq⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,rfl,_,⟨f,hf,rfl⟩,rfl⟩

private theorem normal_bound {n : ℕ} (P : Body n) (u : Dir n) (x : Point n) (hx : x ∈ P) :
    dot u.val x≤supportFn P u :=
  (show dot u.val x=dot x u.val by simp only [dot,mul_comm]).trans_le (point_le_support P x hx u)

private theorem projected_row {n : ℕ} (u : Dir n) (x y : Point n) (a b : ℝ) :
    dot u.val (a • x+b • y)=a*dot u.val x+b*dot u.val y := by
  simp only [←normalLinear_apply,map_add,map_smul,smul_eq_mul]

/-- On a fixed contracted facet the radial expansion at the sharp speed
h_X(u_i)/h_P(u_i) stays in P+tX for all sufficiently small positive t.
The same time bound works for every point of that contracted facet. -/
theorem contracted_facet_motion {n d : ℕ} (P X : Body n) (u : Fin d → Dir n) (i : Fin d)
    (rows : (P : Set (Point n))=halfspaceRegion u (fun j => supportFn P (u j)))
    (hi : 0<supportFn P (u i)) (xz : (0 : Point n) ∈ X)
    (p : Point n) (hit : dot (u i).val p=supportFn P (u i))
    (strict : ∀ j, j≠i → dot (u j).val p<supportFn P (u j)) {e : ℝ}
    (ep : 0<e) (e1 : e≤1) :
    ∀ᶠ t : ℝ in 𝓝[≥] 0, ∀ y ∈ contractedFacet (exposedFaceBody (u i) P) p e,
      (1+t*(supportFn X (u i)/supportFn P (u i))) • y ∈ P+t • X := by
  obtain ⟨q,hq⟩ := (exposedFaceBody (u i) X).nonempty
  obtain ⟨qx,qhit⟩ := (mem_exposedFaceBody ..).mp hq
  let c := supportFn X (u i)/supportFn P (u i)
  have hx : 0≤supportFn X (u i) := by simpa only [dot,Pi.zero_apply,mul_zero,Finset.sum_const_zero] using normal_bound X (u i) 0 xz
  have hc : 0≤c := div_nonneg hx hi.le
  let U (j : Fin d) := e*dot (u j).val p+(1-e)*supportFn P (u j)
  have slack (j : Fin d) (ne : j≠i) : U j<supportFn P (u j) := by
    have := mul_lt_mul_of_pos_left (strict j ne) ep
    dsimp [U]; linarith only [this]
  have eventual (j : Fin d) : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), j≠i →
      (1+t*c)*U j-t*dot (u j).val q < supportFn P (u j) := by
    by_cases ne : j=i
    · exact Eventually.of_forall (fun _ h => (h ne).elim)
    have cont : Continuous (fun t : ℝ => (1+t*c)*U j-t*dot (u j).val q) := by fun_prop
    have ev := (isOpen_lt cont (continuous_const (y := supportFn P (u j)))).mem_nhds
      (x := (0:ℝ)) (by simpa using slack j ne)
    exact Filter.mem_of_superset ev (fun t ht _ => ht)
  have joint := (eventually_all.mpr eventual).filter_mono (nhdsWithin_le_nhds (s := Ici (0:ℝ)))
  filter_upwards [joint,self_mem_nhdsWithin] with t margin ht
  intro y hy
  obtain ⟨f,hf,rfl⟩ := (mem_contractedFacet _ _ _ _).mp hy
  obtain ⟨fp,ftop⟩ := (mem_exposedFaceBody ..).mp hf
  let y := e • p+(1-e) • f
  have row (j) : dot (u j).val y≤U j := by
    rw [show dot (u j).val y=_ from projected_row (u j) p f e (1-e)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (normal_bound P (u j) f fp) (sub_nonneg.mpr e1)) _
  have top : dot (u i).val y=supportFn P (u i) := by
    rw [show dot (u i).val y=_ from projected_row (u i) p f e (1-e),hit,ftop]; ring
  let z := (1+t*c) • y-t • q
  have coeff : 0≤1+t*c := by have : 0≤t := ht; positivity
  have val (j) : dot (u j).val z=(1+t*c)*dot (u j).val y-t*dot (u j).val q := by
    dsimp only [z]; simp only [←normalLinear_apply,map_sub,map_smul,smul_eq_mul]
  have zP : z ∈ P := by
    change z ∈ (P : Set (Point n))
    rw [rows]
    intro j
    rw [val]
    by_cases same : j=i
    · subst j; rw [top,qhit]
      have multi : c*supportFn P (u i)=supportFn X (u i) := div_mul_cancel₀ _ hi.ne'
      linarith only [congrArg (fun z : ℝ => t*z) multi]
    · exact ((sub_le_sub_right (mul_le_mul_of_nonneg_left (row j) coeff) _).trans (margin j same).le)
  exact ⟨z,zP,t • q,⟨q,qx,rfl⟩,show z+t • q=(1+t*c) • y from sub_add_cancel ..⟩

end AFEquality
