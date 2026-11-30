import AFEquality.SpatialCubic

open Set MeasureTheory Filter
open scoped Topology Pointwise
noncomputable section
namespace AFEquality.SpatialCubic
open supportDifferences

private abbrev Vir := supportDifferences 3

private theorem positive_binary {a b c : ℝ} (ha : 0 ≤ a) (disc : b^2<a*c)
    (e g : ℝ) (ne : e ≠ 0 ∨ g ≠ 0) : 0<a*e^2+2*b*e*g+c*g^2 := by
  have pa : 0 < a := lt_of_le_of_ne ha (fun ea => by rw [←ea,zero_mul] at disc; linarith only [disc,sq_nonneg b])
  by_cases zero : g=0
  · rw [zero]; simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using mul_pos pa (sq_pos_of_ne_zero (ne.resolve_right (not_not.mpr zero)))
  have id : a*(a*e^2+2*b*e*g+c*g^2)=(a*e+b*g)^2+(a*c-b^2)*g^2 := by ring
  have pos : 0 < a*(a*e^2+2*b*e*g+c*g^2) := id ▸ add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (sub_pos.mpr disc) (sq_pos_of_ne_zero zero))
  exact pos_of_mul_pos_right pos pa.le

private theorem exists_orthogonal (a b : ℝ) : ∃ e g : ℝ, (e ≠ 0 ∨ g ≠ 0) ∧ e*a+g*b=0 := by
  by_cases za : a=0
  · exact ⟨1,0,Or.inl one_ne_zero,by simp [za]⟩
  · exact ⟨b,-a,Or.inr (neg_ne_zero.mpr za),by ring⟩

private theorem body_line (R X Y : Body 3) (ε e g t : ℝ) (p : 0 ≤ ε+t*e) (s : 0 ≤ ε+t*g) :
    ofBody (R+((ε+t*e) • X+(ε+t*g) • Y)) =
      ofBody R+ε • (ofBody X+ofBody Y)+t • (e • ofBody X+g • ofBody Y) := by
  rw [ofBody_add,ofBody_add,ofBody_scale X p,ofBody_scale Y s]
  simp only [add_smul,smul_add,smul_smul]
  abel

private theorem on_mixture (R X Y : Body 3) (ε : ℝ) (pos : 0 < ε) :
    let b := ofBody R+ε • (ofBody X+ofBody Y)
    trilinear b (ofBody X) (ofBody X)*trilinear b (ofBody Y) (ofBody Y) ≤
      (trilinear b (ofBody X) (ofBody Y))^2 := by
  intro b
  let x := ofBody X
  let y := ofBody Y
  let A := trilinear b x x
  let B := trilinear b x y
  let C := trilinear b y y
  have orig : b=ofBody (R+ε • (X+Y)) := by rw [ofBody_add,ofBody_scale _ pos.le,ofBody_add]
  have pa : 0 ≤ A := by
    change 0 ≤ trilinear b (ofBody X) (ofBody X)
    rw [orig,trilinear_body]
    exact areaFamily.nonneg_body _ (spatial_area_unconditional _) _ _
  by_contra! det
  change B^2<A*C at det
  obtain ⟨e,g,ne,orth⟩ := exists_orthogonal (trilinear b b x) (trilinear b b y)
  let f := e • x+g • y
  have first : trilinear b b f=0 := by simpa only [f,map_add,map_smul,smul_eq_mul] using orth
  have second : 0 < trilinear b f f := by
    have exp : trilinear b f f=A*e^2+2*B*e*g+C*g^2 := by
      simp only [f,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      rw [swap_right b y x]; dsimp only [A,B,C]; ring
    rw [exp]; exact positive_binary pa det e g ne
  let D := trilinear f f f
  let H := trilinear b f f
  have near (a c : ℝ) (ha : 0 < a) : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < a+t*c := by
    apply nhdsWithin_le_nhds
    apply (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))).mem_nhds
    change 0 < a+0*c
    simpa only [zero_mul,add_zero] using ha
  have near' (a c : ℝ) (ha : 0 < a) : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < a+(-t)*c := by
    simpa only [mul_neg,neg_mul] using near a (-c) ha
  have good := (near ε e pos).and ((near ε g pos).and ((near' ε e pos).and ((near' ε g pos).and
    ((near (3*H) D (by dsimp [H]; linarith only [second])).and
    ((near' (3*H) D (by dsimp [H]; linarith only [second])).and self_mem_nhdsWithin)))))
  obtain ⟨t,p1,p2,m1,m2,up,down,pt⟩ := good.exists
  change 0 < t at pt
  let P (s : ℝ) := R+((ε+s*e) • X+(ε+s*g) • Y)
  have right : ofBody (P t)=b+t • f := body_line R X Y ε e g t p1.le p2.le
  have left : ofBody (P (-t))=b+(-t) • f := body_line R X Y ε e g (-t) m1.le m2.le
  let Q := trilinear b b b
  have increase (s : ℝ) (nz : s ≠ 0) (h : 0 < 3*H+s*D) (eq : ofBody (P s)=b+s • f) :
      Q < realVolume (P s) := by
    rw [←diagonal,eq,diagonal_line,first]
    change Q < Q+3*s*0+3*s^2*H+s^3*D
    nlinarith only [mul_pos (sq_pos_of_ne_zero nz) h]
  have one := increase t pt.ne' up right
  have two := increase (-t) (neg_ne_zero.mpr pt.ne') down left
  have sum : ofBody (P t+P (-t))=b+b := by
    rw [ofBody_add,right,left]
    have cancel : (-t) • f= -(t • f) := neg_smul t f
    rw [cancel]; abel
  have twice : realVolume (P t+P (-t))=8*Q := by
    rw [←diagonal,sum]
    simp only [map_add,LinearMap.add_apply,Q]; ring
  have impossible := SpatialSlices.spatial_midpoint_volume (P t) (P (-t))
  rw [twice] at impossible
  linarith only [impossible,lt_min one two]

/-- Ordinary numerical AF in three dimensions, for arbitrary compact convex
sets. The repeated-argument polynomial is the actual Lebesgue volume. -/
theorem spatial_ordinary_AF (G : Fin 1 → Body 3) : OrdinaryAF G := by
  intro X Y
  let R := G 0
  let x := ofBody X
  let y := ofBody Y
  let r := ofBody R
  have rows : G=(fun _ => R) := by funext i; exact Subsingleton.elim i 0 ▸ rfl
  let F (k l : Vir) (t : ℝ) := trilinear r k l+t*(trilinear (x+y) k l)
  have fc (k l : Vir) : Continuous (F k l) := continuous_const.add (continuous_id.mul continuous_const)
  have bound (t : ℝ) (positive : 0 < t) : F x x t*F y y t ≤ (F x y t)^2 := by
    simpa only [F,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] using on_mixture R X Y t positive
  have eventuallyBound : ∀ᶠ t in 𝓝[>] (0:ℝ), F x x t*F y y t ≤ (F x y t)^2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact bound t ht
  have endpt : F x x 0*F y y 0 ≤ (F x y 0)^2 := le_of_tendsto_of_tendsto
    (((fc x x).mul (fc y y)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((fc x y).pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    eventuallyBound
  rw [rows]
  simpa only [F,r,x,y,zero_mul,add_zero,trilinear_body] using endpt

end AFEquality.SpatialCubic
