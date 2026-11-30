import AFEquality.FacetShellVolumes
import Mathlib.Analysis.Calculus.Deriv.Pow

open MeasureTheory Set Filter
open scoped BigOperators Pointwise Topology
noncomputable section
namespace AFEquality

private theorem squeeze_patches (n : ℕ) (f g : ℝ → ℝ) (H : ℝ)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 H)) (upper : f ≤ᶠ[𝓝[>] 0] g)
    (lower : ∀ e : ℝ, 0<e → e≤1 → ∀ᶠ t : ℝ in 𝓝[>] 0, (1-e)^n*g t≤f t) :
    Tendsto f (𝓝[>] 0) (𝓝 H) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have cont : Continuous (fun e : ℝ => (1-e)^n*H) := by fun_prop
    have near : ∀ᶠ e : ℝ in 𝓝 (0:ℝ), b<(1-e)^n*H :=
      (isOpen_lt continuous_const cont).mem_nhds (by simpa using hb)
    have eps : ∀ᶠ e : ℝ in 𝓝[>] 0, e<1 := (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    obtain ⟨e,eb,es,ep⟩ := ((near.filter_mono nhdsWithin_le_nhds).and (eps.and self_mem_nhdsWithin)).exists
    have l := (tendsto_const_nhds (x := (1-e)^n)).mul hg
    filter_upwards [(tendsto_order.mp l).1 b eb,lower e ep es.le] with t h ht using h.trans_le ht
  · intro b hb
    filter_upwards [(tendsto_order.mp hg).2 b hb,upper] with t h ht using ht.trans_lt h

/-- Right derivative of the volume of P+tX at t=0, for an arbitrary
compact convex test body containing zero. The fixed rows are the actual
irredundant facets of P; their weights are computed from Lebesgue volumes. -/
theorem polytope_first_variation_at_facets {n d : ℕ} (P X : Body (n+1)) (u : Fin d → Dir (n+1))
    (rows : (P : Set (Point (n+1)))=halfspaceRegion u (fun i => supportFn P (u i)))
    (pos : ∀ i,0<supportFn P (u i)) (xz : (0 : Point (n+1)) ∈ X)
    (witness : ∀ i, ∃ p : Point (n+1), dot (u i).val p=supportFn P (u i) ∧
      ∀ j,j≠i → dot (u j).val p<supportFn P (u j)) :
    Tendsto (fun t : ℝ => (realVolume (P+t • X)-realVolume P)/t) (𝓝[>] 0)
      (𝓝 (∑ i,supportFn X (u i)*realVolume (chartBody (euclideanFacetFrame (u i)).projection
        (exposedFaceBody (u i) P)))) := by
  classical
  choose p hit strict using witness
  let h (i : Fin d) := supportFn P (u i)
  let A (i : Fin d) := realVolume (chartBody (euclideanFacetFrame (u i)).projection (exposedFaceBody (u i) P))
  let w (i : Fin d) := h i/(n+1)*A i
  let c (i : Fin d) := supportFn X (u i)/h i
  let r (t : ℝ) (i : Fin d) := 1+t*c i
  let G (t : ℝ) := ∑ i, ((r t i)^(n+1)-1)*w i
  have hc (i) : 0≤c i := by
    have z := point_le_support X 0 xz (u i)
    exact div_nonneg (by simpa [dot] using z) (pos i).le
  have rge (t : ℝ) (ht : 0≤t) (i) : 1≤r t i := le_add_of_nonneg_right (mul_nonneg ht (hc i))
  have sumw : (∑ i,w i)=realVolume P := by
    have diag := polytope_pyramid_sum P u rows pos (fun i => ⟨_,hit i,strict i⟩)
    have npos : ((n:ℝ)+1)≠0 := by positivity
    apply (mul_left_cancel₀ npos)
    rw [Finset.mul_sum]
    rw [show (n:ℝ)+1=((n+1:ℕ):ℝ) by norm_cast,diag]
    apply Finset.sum_congr rfl
    intro i _; dsimp only [w,h,A]; field_simp
  have root (i) : HasDerivAt (fun t : ℝ => ((r t i)^(n+1)-1)*w i)
      (supportFn X (u i)*A i) 0 := by
    have lin := (hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hasDerivAt_id (0:ℝ)).mul_const (c i))
    have deriv := (((lin.pow (n+1)).sub_const (1:ℝ)).mul_const (w i))
    convert deriv using 1
    dsimp only [c,w,h, id_eq]
    simp only [Nat.cast_succ,zero_mul,add_zero,one_pow,mul_one,one_mul,zero_add]
    field_simp [(pos i).ne']
    ring
  have dg : HasDerivAt G (∑ i,supportFn X (u i)*A i) 0 :=
    HasDerivAt.sum (fun i _ => root i)
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    (dg.hasDerivWithinAt (s := Ioi (0:ℝ)))
  have gz : G 0=0 := by simp [G,r]
  have slope_eq : slope G 0=fun t => G t/t := funext fun t => by rw [slope_def_field,gz,sub_zero,sub_zero]
  rw [slope_eq] at lim
  apply squeeze_patches n _ (fun t => G t/t) _ lim
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0<t := ht
    apply div_le_div_of_nonneg_right _ ht.le
    have bounds (i) : supportFn (P+t • X) (u i)≤r t i*h i := by
      rw [support_add_body,support_scale_body X t ht.le]
      dsimp only [r,c,h]
      apply le_of_eq
      field_simp [(pos i).ne']
    have major := facet_volume_majorant P (P+t • X) u rows pos (r t) (fun i => zero_lt_one.trans_le (rge t ht.le i)) bounds
    have eq : G t=(∑ i, (r t i)^(n+1)*w i)-realVolume P := by
      dsimp only [G]; simp_rw [sub_mul,one_mul]; rw [Finset.sum_sub_distrib,sumw]
    rw [eq]
    apply sub_le_sub_right _ _
    simpa only [w,h,A,mul_assoc] using major
  · intro e ep e1
    have ev (i) := contracted_facet_motion P X u i rows (pos i) xz (p i) (hit i) (strict i) ep e1
    have joint := (eventually_all.mpr ev).filter_mono (nhdsWithin_mono (0:ℝ) Ioi_subset_Ici_self)
    filter_upwards [joint,self_mem_nhdsWithin] with t outer ht
    have ht : 0<t := ht
    have inY : (P : Set (Point (n+1))) ⊆ (P+t • X : Body (n+1)) := by
      intro z hz
      exact ⟨z,hz,t • (0 : Point (n+1)),⟨0,xz,rfl⟩,by change z+t • 0=z; simp⟩
    have origin : (0 : Point (n+1)) ∈ P := by
      change _ ∈ (P : Set (Point (n+1))); rw [rows]; intro j; simpa [dot] using (pos j).le
    have low := facet_shell_lower P (P+t • X) u pos p hit strict ep e1 (r t) (rge t ht.le) inY (inY origin) outer
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ ht.le
    simpa only [G,w,h,A,mul_assoc] using low

end AFEquality
