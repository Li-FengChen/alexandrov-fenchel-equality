import AFEquality.RidgeDirections

open Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace AFEquality.FanBochnerFour

/-- The mixed area of the two three-dimensional facets at the normal u. -/
def facetMeasure (u : Dir 4) (R : Body 4) (H : Fin 1 → Body 4) : Measure (Dir 3) :=
  (spatial_area_unconditional (fun t => face u (H t)) (face u R)).choose

theorem support_forces_increase {d : ℕ} {u : Fin d → Dir 4} {k : Fin d → ℝ}
    (V : HalfspaceVertexData u k) (v) (i j : Fin d) (ne : i≠j)
    (hi : dot (u i).val (V.vertex v)=k i) (hj : dot (u j).val (V.vertex v)=k j)
    (R : Body 4) (H : Fin 1 → Body 4)
    (z : Dir 3) (c : ℝ) (pos : 0<c) (eq : (euclideanFacetFrame (u i)).projection (u j).val=c • z.val)
    (mass : z ∈ measureSupport (facetMeasure (u i) R H)) : edgeIncrease u k V R H i j := by
  classical
  let h (T : Body 4) := fun l => supportFn T (u l)
  obtain ⟨E,ray,_,span⟩ := fan_body_generators u V.vertex k V.feasible V.onFacet V.bases V.rays
    (facet_cover_of_descriptions u V.vertex k V.description V.bases V.rays)
  obtain ⟨a,b,diff,⟨A,gA,ea⟩,⟨B,gB,eb⟩⟩ := span (Pi.single j (1:ℝ))
  have ht (s T) (es : E s=supportDifferences.ofBody T) : h T=s := by
    funext l
    exact (congrArg (fun f : supportDifferences 4 => f.val (u l)) es).symm.trans (ray _ _)
  have height : h A-h B=Pi.single j (1:ℝ) := by rw [ht _ _ ea,ht _ _ eb,diff]
  have delta (l) : supportFn A (u l)-supportFn B (u l)=(Pi.single j (1:ℝ) : Fin d → ℝ) l := congrFun height l
  have atI : supportFn A (u i)=supportFn B (u i) := sub_eq_zero.mp (by simpa [Pi.single_apply,ne,Ne.symm ne] using delta i)
  have atJ : supportFn A (u j)-supportFn B (u j)=1 := by simpa using delta j
  have nested := nested_faces V gA gB (fun l => sub_nonneg.mp (by
    rw [delta]; by_cases h' : l=j <;> simp [Pi.single_apply,h'])) i atI.symm
  let α := face (u i) A
  let β := face (u i) B
  let G (t : Fin 1) := face (u i) (H t)
  let T := face (u i) R
  let μ := facetMeasure (u i) R H
  let f := fun w => supportFn α w-supportFn β w
  have nonneg (w) : 0 ≤ f w := by
    apply sub_nonneg.mpr
    apply csSup_le (β.nonempty.image _)
    rintro _ ⟨x,hx,rfl⟩
    exact le_csSup (α.isCompact.bddAbove_image (dot_continuous w.val).continuousOn) ⟨x,nested hx,rfl⟩
  have gain : c*f z=1 := by
    have aeq := ridge_height V v i j hi hj z c pos eq A gA
    have beq := ridge_height V v i j hi hj z c pos eq B gB
    change c*(supportFn (face (u i) A) z-supportFn (face (u i) B) z)=1
    rw [mul_sub,aeq,beq,atI]; linarith only [atJ]
  have rep : representsArea G T μ := (spatial_area_unconditional G T).choose_spec
  letI : IsFiniteMeasure μ := rep.1
  have cont : Continuous f := (supportFn_continuous α).sub (supportFn_continuous β)
  have integral : 0 < ∫ w, f w ∂μ := by
    apply lt_of_le_of_ne (integral_nonneg nonneg)
    intro zero
    have absEq (w) : |f w|=f w := abs_of_nonneg (nonneg w)
    have kill := zeroOnSupport μ f cont (sphere_integrable μ cont.abs) (by simpa only [absEq] using zero.symm) z mass
    rw [kill,mul_zero] at gain
    exact zero_ne_one gain
  change 0 < ∫ w, supportFn α w-supportFn β w ∂μ at integral
  rw [integral_sub (sphere_integrable _ (supportFn_continuous _)) (sphere_integrable _ (supportFn_continuous _)),
    rep.2 α,rep.2 β] at integral
  refine ⟨A,B,gA,gB,height,?_⟩
  change mixedQ G T β < mixedQ G T α
  rw [mixedQ_comm G T β,mixedQ_comm G T α]
  norm_num at integral
  linarith only [integral]

/-- A sufficient geometric condition for numerical AF on a common fan. All
additional support tests are in dimension three and refer to genuine mixed
area measures of the exposed facets. -/
theorem ordinary_of_ridge_support {d : ℕ} (u : Fin d → Dir 4) (k : Fin d → ℝ)
    (V : HalfspaceVertexData u k) (R : Body 4) (H : Fin 1 → Body 4)
    (gR : bodyOnFan u V.vertex k R) (gH : ∀ j, bodyOnFan u V.vertex k (H j))
    (hr : ∀ i, 0 < supportFn R (u i)) (ha : ∀ i, 0 < axisMass (u i) R H)
    (ridge : ∀ v i j, i≠j → dot (u i).val (V.vertex v)=k i →
      dot (u j).val (V.vertex v)=k j → ∀ z : Dir 3, ∀ c : ℝ, 0<c →
      (euclideanFacetFrame (u i)).projection (u j).val=c • z.val →
      z ∈ measureSupport (facetMeasure (u i) R H))
    (X Y : Body 4) (gX : bodyOnFan u V.vertex k X) (gY : bodyOnFan u V.vertex k Y) :
    mixedQ (Fin.cons R H) X X*mixedQ (Fin.cons R H) Y Y ≤ (mixedQ (Fin.cons R H) X Y)^2 := by
  apply ordinary_on_fan u k V R H gR gH hr ha _ X Y gX gY
  intro v i j ne hi hj
  obtain ⟨z,c,pos,eq⟩ := incident_direction V v i j ne hi hj
  exact support_forces_increase V v i j ne hi hj R H z c pos eq (ridge v i j ne hi hj z c pos eq)

end AFEquality.FanBochnerFour
