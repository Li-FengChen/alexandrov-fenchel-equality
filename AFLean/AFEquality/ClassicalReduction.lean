import AFEquality.PolytopeEquality

open MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

/-- The boundary measure of an actual convex polygon is supported at edge
normals. This input involves one polygon and no equality assertion. -/
def PolygonNormals (area : ∀ G : Fin 0 → Body 2, areaFamily G) : Prop :=
  ∀ (C : Fin 0 → Body 2) (T : Body 2), FiniteHull T → ∀ w ∈ measureSupport (area C T).choose,
    (interior (chartBody (euclideanFacetFrame w).projection (exposedFaceBody w T) : Set (Point 1))).Nonempty

private theorem one_facet_in_range {n d : ℕ} {u : Fin d → Dir (n+1)} {k : Fin d → ℝ}
    (V : HalfspaceVertexData u k) (T : Body (n+1)) (good : bodyOnFan u V.vertex k T)
    (w : Dir (n+1)) (full : (interior (chartBody (euclideanFacetFrame w).projection
      (exposedFaceBody w T) : Set (Point n))).Nonempty) : w ∈ range u := by
  obtain ⟨v,c,nc,sum,act⟩ := facet_cover_of_descriptions u V.vertex k V.description V.bases V.rays w
  have lin := support_in_cone V good (show facetCone u V.vertex k v w c from ⟨nc,sum,act⟩)
  have pair : (∑ i,c i*dot (u i).val w.val)=1 := by rw [←combineNormals,sum,w.property]
  have existsPos : ∃ i, 0 < c i*dot (u i).val w.val := by
    by_contra! no
    have le := Finset.sum_nonpos (s := Finset.univ) (fun i _ => no i)
    linarith only [pair,le]
  obtain ⟨i,hi⟩ := existsPos
  have pa := pos_of_mul_pos_right hi (nc i)
  exact ⟨i,full_facet_unique_normal _ w (u i) full (component_tight _ nc sum lin (pos_of_mul_pos_left hi pa.le))
    (by simpa only [dot,mul_comm] using pa)⟩

theorem planar_loritz_of_polygon_normals (C : Fin 0 → Body 2) (K L B : Body 2) (μ : Measure (Dir 2))
    (ball : isUnitBall B) (rep : representsArea C B μ)
    (area : ∀ G : Fin 0 → Body 2, areaFamily G) (af : OrdinaryAF C) (vol : PositiveDiagonal 0)
    (polygon : PolygonNormals area) (dom : ∀ Z, measureSupport (area C Z).choose ⊆ measureSupport (area C B).choose)
    (pos : 0 < mixedQ C K L) :
    mixedQ C K L^2=mixedQ C K K*mixedQ C L L ↔ ∃ (a : ℝ) (v : Point 2), 0 < a ∧ fits K L μ a v := by
  rw [representsArea_unique ball rep (area C B).choose_spec]
  constructor
  · intro eq
    obtain ⟨a,pa,rad⟩ := positive_equality_radical C (area C) af K L pos eq
    obtain ⟨k,V,origin,_,_⟩ := coordinate_simplex_in (n := 1) (U := univ) univ_mem
    let T := fanVertexHull V.vertex
    let u := simplexDirections 1
    have good : bodyOnFan u V.vertex k T := ⟨V.vertex,k,rfl,V.feasible,fun _ _ h => h⟩
    have finite : FiniteHull T := ⟨range V.vertex,finite_range _,rfl⟩
    have basis (i : Fin 2) : Pi.basisFun ℝ (Fin 2) i=(axisRay i).val := Pi.basisFun_apply _ _ i
    have supp (w) (hw : w ∈ measureSupport (area C T).choose) : w=minusDiagonal 1 ∨ ∃ j, w=axisRay j := by
      obtain ⟨i,rfl⟩ := one_facet_in_range V T good w (polygon C T finite w hw)
      exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j,rfl⟩) i
    have pT : 0 < mixedQ C T T := by
      have e : C=fun _ => T := by funext i; exact i.elim0
      rw [e]; exact vol T ⟨0,origin⟩
    let q := areaFamily.form C (area C)
    let f := ofBody K-a • ofBody L
    have rz (Z) : q f (ofBody Z)=0 := by
      simp only [q,f,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,areaFamily.form_body_body,rad Z,sub_self]
    have diag : q f f=0 := by
      change q f (ofBody K-a • ofBody L)=0
      simp only [map_sub,map_smul,rz,smul_zero,sub_zero]
    obtain ⟨v,bound⟩ := simplex_terminal_energy C (area C) T axisRay (minusDiagonal 1) (Pi.basisFun _ _)
      basis supp af pT f
    change areaFamily.moment C (area C) T (absVal (f-ofBody (pointBody v))) ≤
      Real.sqrt (q (ofBody T) (ofBody T)*energySq q (ofBody T) f) at bound
    simp only [energySq,rz,diag,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,sub_zero,Real.sqrt_zero] at bound
    have nonneg : 0 ≤ areaFamily.moment C (area C) T (absVal (f-ofBody (pointBody v))) :=
      div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (by norm_num)
    have all' := areaFamily.zero_at_all_axes C (area C) af T pT f diag v (le_antisymm bound nonneg) B
    change (∫ u, |supportFn K u-a*supportFn L u-supportFn (pointBody v) u| ∂(area C B).choose)/(2:ℝ)=0 at all'
    simp only [point_support,div_eq_zero_iff,OfNat.ofNat_ne_zero,or_false] at all'
    letI := (area C B).choose_spec.1
    exact ⟨a,v,pa,fit_of_zero_integral K L _ a v (sphere_integrable _ (residual_continuous K L a v).abs) all'⟩
  · rintro ⟨a,v,_,fit⟩
    exact equality_of_two_test_supports C (area C) K L a v
      (fun u hu => fit u (dom K hu)) (fun u hu => fit u (dom L hu))

/-- Classical convex-geometric input for the relative proof. None of the
fields assumes an equality classification, a common translation, approximation
data or a uniform spectral estimate. -/
structure ClassicalEuclideanInputs where
  area : ∀ m (C : Fin m → Body (m+2)), areaFamily C
  af : ∀ m (C : Fin m → Body (m+2)), OrdinaryAF C
  diagonal : ∀ m, PositiveDiagonal m
  facet : ∀ m, PolytopeFaceSum m
  polygon : PolygonNormals (area 0)
  domination : ∀ m (C : Fin m → Body (m+2)) (B : Body (m+2)), isUnitBall B →
    ∀ Z, measureSupport (area m C Z).choose ⊆ measureSupport (area m C B).choose

/-- All dimensions n≥2 in the exact project target, relative to the listed
textbook Euclidean inputs. -/
theorem paper_of_classical_inputs (cl : ClassicalEuclideanInputs) : PaperTheorem := by
  intro m
  cases m with
  | zero =>
    intro C B K L μ _ ball rep pos
    exact planar_loritz_of_polygon_normals C K L B μ ball rep (cl.area 0) (cl.af 0 C) (cl.diagonal 0)
      cl.polygon (cl.domination 0 C B ball) pos
  | succ k =>
    intro C B K L μ full ball rep pos
    exact loritz_of_classical_formulas C K L B μ ball rep full (cl.area _) (cl.af _) (cl.area _) (cl.af _)
      (cl.facet k) (cl.diagonal _) (cl.diagonal _) (cl.domination _ C B ball) pos

end AFEquality
