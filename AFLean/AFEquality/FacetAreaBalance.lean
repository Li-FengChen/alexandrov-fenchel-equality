import AFEquality.MixedDiagonalVolume

open MeasureTheory Set Filter
open scoped BigOperators Topology Pointwise NNReal
noncomputable section
namespace AFEquality

private theorem translated_mem {n : ℕ} (v : Point n) (W : Body n) (x : Point n) :
    x ∈ pointBody v+W ↔ x-v ∈ W := by
  constructor
  · rintro ⟨a,ha,b,hb,eq⟩
    change a=v at ha
    subst a; rw [←eq,add_sub_cancel_left]; exact hb
  · intro hx
    exact ⟨v,rfl,x-v,hx,by change v+(x-v)=x; rw [add_comm,sub_add_cancel]⟩

private theorem translated_facet_area {n : ℕ} (v : Point (n+1)) (W : Body (n+1))
    (u : Dir (n+1)) :
    realVolume (chartBody (euclideanFacetFrame u).projection (exposedFaceBody u (pointBody v+W))) =
      realVolume (chartBody (euclideanFacetFrame u).projection (exposedFaceBody u W)) := by
  let P := (euclideanFacetFrame u).projection
  have one : exposedFaceBody u (pointBody v)=pointBody v := by
    ext p
    change p ∈ exposedFaceBody u (pointBody v) ↔ p ∈ pointBody v
    rw [mem_exposedFaceBody]
    constructor
    · exact And.left
    · intro hp
      refine ⟨hp,?_⟩
      change p=v at hp; subst p; rw [point_support]; simp only [dot,mul_comm]
  have point : chartBody P (pointBody v)=pointBody (P v) := by
    ext p
    change p ∈ P '' {v} ↔ p ∈ {P v}
    rw [image_singleton]
  change realVolume (chartBody P _)=_
  rw [face_add,one,chart_add,point,translate_volume]

/-- First moment of the actual Euclidean facet areas, from translation
invariance of the pyramid sum. No mixed-area representation is used. -/
theorem polytope_facet_balance {n d : ℕ} (W : Body (n+1)) (u : Fin d → Dir (n+1))
    (rows : (W : Set (Point (n+1)))=halfspaceRegion u (fun i => supportFn W (u i)))
    (positive : ∀ i, 0 < supportFn W (u i))
    (witness : ∀ i, ∃ x : Point (n+1), dot (u i).val x=supportFn W (u i) ∧
      ∀ j, j≠i → dot (u j).val x<supportFn W (u j)) (v : Point (n+1)) :
    ∑ i,dot (u i).val v * realVolume (chartBody (euclideanFacetFrame (u i)).projection
          (exposedFaceBody (u i) W))=0 := by
  classical
  have atZero (i) : ∀ᶠ t : ℝ in 𝓝 0, 0 < t*dot (u i).val v+supportFn W (u i) := by
    apply (isOpen_lt continuous_const ((continuous_id.mul continuous_const).add continuous_const)).mem_nhds
    simpa using positive i
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < t*dot (u i).val v+supportFn W (u i) :=
    (eventually_all.mpr atZero).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,all,pt⟩ := (small.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)).exists
  let a := t • v
  let Y := pointBody a+W
  let H (i : Fin d) := supportFn W (u i)
  let g (i : Fin d) := dot (u i).val a
  have height (i) : supportFn Y (u i)=g i+H i := by
    rw [support_add_body,point_support]
    congr 1; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have gv (i) : g i=t*dot (u i).val v := by
    change dot (u i).val (t • v)=_
    rw [←normalLinear_apply,map_smul,normalLinear_apply,smul_eq_mul]
  have desc : (Y : Set (Point (n+1)))=halfspaceRegion u (fun i => supportFn Y (u i)) := by
    ext x
    change x ∈ pointBody a+W ↔ ∀ i, dot (u i).val x ≤ supportFn Y (u i)
    rw [translated_mem]
    change x-a ∈ (W : Set (Point (n+1))) ↔ _
    rw [rows]
    simp only [halfspaceRegion,mem_setOf_eq,←normalLinear_apply,map_sub,height]
    simp only [normalLinear_apply,g,H]
    constructor
    · intro r i; exact sub_le_iff_le_add'.mp (r i)
    · intro r i; exact sub_le_iff_le_add'.mpr (r i)
  have py (i) : 0 < supportFn Y (u i) := by rw [height,gv]; exact all i
  have unique (i) : ∃ x : Point (n+1), dot (u i).val x=supportFn Y (u i) ∧
      ∀ j, j≠i → dot (u j).val x<supportFn Y (u j) := by
    obtain ⟨x,hit,miss⟩ := witness i
    refine ⟨a+x,?_,?_⟩
    · rw [←normalLinear_apply,map_add,normalLinear_apply,normalLinear_apply,height,hit]
    · intro j ne
      rw [←normalLinear_apply,map_add,normalLinear_apply,normalLinear_apply,height]
      exact add_lt_add_left (miss j ne) _
  have old := polytope_pyramid_sum W u rows positive witness
  have new := polytope_pyramid_sum Y u desc py unique
  change ((n+1:ℕ):ℝ)*realVolume (pointBody a+W)=_ at new
  rw [translate_volume,old] at new
  simp_rw [height,gv,show Y=pointBody a+W from rfl,translated_facet_area,add_mul,mul_assoc] at new
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at new
  exact (mul_eq_zero.mp (add_right_cancel (new.symm.trans (zero_add _).symm))).resolve_left (ne_of_gt pt)


/-- Directly from translation invariance of Lebesgue volume in the
finite differences defining the mixed volume. -/
theorem mixedQ_translate_test {m : ℕ} (C : Fin m → Body (m+2))
    (v : Point (m+2)) (X Z : Body (m+2)) :
    mixedQ C (pointBody v+X) Z=mixedQ C X Z := by
  unfold mixedQ
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  rw [add_assoc (pointBody v) X Z,add_left_comm _ (pointBody v) (X+Z),
    add_left_comm _ (pointBody v) X,translate_volume,translate_volume]

/-- For repeated polytope references, the Euclidean facet measure gives
the mixed-volume formula on the entire family of translated nonnegative
dilates of the reference polytope, including all singleton tests. -/
theorem finite_hull_homothetic_facet_measure {m : ℕ} (W : Body (m+2)) (finite : FiniteHull W)
    (zero : (0 : Point (m+2)) ∈ interior (W : Set (Point (m+2)))) :
    ∃ (d : ℕ) (u : Fin d → Dir (m+2)) (w : Fin d → ℝ≥0),
      (W : Set (Point (m+2)))=halfspaceRegion u (fun i => supportFn W (u i)) ∧
      (∀ i, (w i:ℝ)=realVolume (chartBody (euclideanFacetFrame (u i)).projection
        (exposedFaceBody (u i) W))) ∧
      ∀ (v : Point (m+2)) (a : ℝ), 0≤a →
        (∫ z, supportFn (pointBody v+a • W) z ∂(∑ i, w i • Measure.dirac (u i)))=
        ((m+2:ℕ):ℝ)*mixedQ (m := m) (fun _ => W) (pointBody v+a • W) W := by
  classical
  obtain ⟨d,u,rows,pos,witness⟩ := irredundant_finite_hull W finite zero
  let w (i : Fin d) : ℝ≥0 := ⟨realVolume (chartBody (euclideanFacetFrame (u i)).projection
      (exposedFaceBody (u i) W)), ENNReal.toReal_nonneg⟩
  refine ⟨d,u,w,rows,fun _ => rfl,?_⟩
  intro v a ha
  have bal := polytope_facet_balance W u rows pos witness v
  have diag := polytope_pyramid_sum W u rows pos witness
  change (∑ i, dot (u i).val v*(w i:ℝ))=0 at bal
  change ((m+2:ℕ):ℝ)*realVolume W=∑ i, supportFn W (u i)*(w i:ℝ) at diag
  have int (i) : Integrable (supportFn (pointBody v+a • W)) (w i • Measure.dirac (u i)) :=
    sphere_integrable _ (supportFn_continuous _)
  rw [integral_finset_sum_measure (fun i _ => int i),mixedQ_translate_test,mixedQ_diagonal_dilation W ha]
  have atom (i) : (∫ z, supportFn (pointBody v+a • W) z ∂(w i • Measure.dirac (u i)))=
      dot (u i).val v*(w i:ℝ)+a*(supportFn W (u i)*(w i:ℝ)) := by
    change (∫ z, supportFn (pointBody v+a • W) z ∂((w i : ENNReal) • Measure.dirac (u i)))=_
    rw [integral_smul_measure,integral_dirac,support_add_body,point_support,support_scale_body W a ha]
    have flip : dot v (u i).val=dot (u i).val v := by simp only [dot,mul_comm]
    change (w i:ℝ)*(dot v (u i).val+a*supportFn W (u i))=_
    rw [flip]; ring
  simp_rw [atom]
  rw [Finset.sum_add_distrib,bal,zero_add,←Finset.mul_sum,←diag]
  ring

end AFEquality
