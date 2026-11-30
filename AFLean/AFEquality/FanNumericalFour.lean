import AFEquality.FanSignature

open scoped BigOperators
noncomputable section
namespace AFEquality.FanBochnerFour

/-- A certificate using only three-dimensional mixed volumes for two facets
incident to a common vertex. Its two height arrays differ by one at j. -/
def edgeIncrease {d : ℕ} (u : Fin d → Dir 4) (k : Fin d → ℝ) (V : HalfspaceVertexData u k)
    (R : Body 4) (H : Fin 1 → Body 4) (i j : Fin d) : Prop :=
  ∃ A B : Body 4, bodyOnFan u V.vertex k A ∧ bodyOnFan u V.vertex k B ∧
    (fun l => supportFn A (u l)-supportFn B (u l))=Pi.single j (1:ℝ) ∧
    mixedQ (fun t => face (u i) (H t)) (face (u i) R) (face (u i) B) <
      mixedQ (fun t => face (u i) (H t)) (face (u i) R) (face (u i) A)

private theorem determinant {S : Type*} [AddCommGroup S] [Module ℝ S]
    (q : Form S) (sym : ∀ x y, q x y=q y x) (r : S)
    (primitive : ∀ z, q z r=0 → q z z≤0)
    (x y : S) (nn : 0 ≤ q x x) : q x x*q y y ≤ (q x y)^2 := by
  rcases nn.eq_or_lt with zero|pos
  · rw [←zero,zero_mul]; exact sq_nonneg _
  have nonzero : q x r≠0 := fun h => (not_le_of_gt pos) (primitive x h)
  let t := q y r/q x r
  have mul : t*q x r=q y r := div_mul_cancel₀ _ nonzero
  have orth : q (y-t • x) r=0 := by simp [smul_eq_mul,mul]
  have bound := primitive _ orth
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sym y x] at bound
  nlinarith only [mul_le_mul_of_nonneg_left bound pos.le,sq_nonneg (q x y-t*q x x)]

/-- Four-dimensional numerical AF on a given common simple fan, under an
explicit strict-increase test on incident three-dimensional facets. -/
theorem ordinary_on_fan {d : ℕ} (u : Fin d → Dir 4) (k : Fin d → ℝ)
    (V : HalfspaceVertexData u k) (R : Body 4) (H : Fin 1 → Body 4)
    (gR : bodyOnFan u V.vertex k R) (gH : ∀ j, bodyOnFan u V.vertex k (H j))
    (hr : ∀ i, 0 < supportFn R (u i)) (ha : ∀ i, 0 < axisMass (u i) R H)
    (strict : ∀ v i j, i ≠ j → dot (u i).val (V.vertex v)=k i →
      dot (u j).val (V.vertex v)=k j → edgeIncrease u k V R H i j)
    (X Y : Body 4) (gX : bodyOnFan u V.vertex k X) (gY : bodyOnFan u V.vertex k Y) :
    mixedQ (Fin.cons R H) X X*mixedQ (Fin.cons R H) Y Y ≤ (mixedQ (Fin.cons R H) X Y)^2 := by
  let h (T : Body 4) (i) := supportFn T (u i)
  let r := h R
  let w (i) := axisMass (u i) R H / (4*r i)
  have hw (i) : 0 < w i := div_pos (ha i) (mul_pos (by norm_num) (hr i))
  obtain ⟨E,L,realize,atBody,fix,positive,row,modes⟩ := fan_modes u k V R H gR gH hr ha
  let q := facetPullback (Fin.cons R H) (ambientArea R H) E
  have sym (a b) : q a b=q b a := areaFamily.form_sym _ _ _ _
  have jump (v i j) (ne : i≠j) (hi : dot (u i).val (V.vertex v)=k i)
      (hj : dot (u j).val (V.vertex v)=k j) : 0 < L i (Pi.single j 1) := by
    obtain ⟨A,B,gA,gB,changeHeight,increase⟩ := strict v i j ne hi hj
    change h A-h B=Pi.single j (1:ℝ) at changeHeight
    rw [←changeHeight,map_sub]
    change 0 < L i (fun l => supportFn A (u l))-L i (fun l => supportFn B (u l))
    rw [atBody _ gA,atBody _ gB]
    exact sub_pos.mpr (div_lt_div_of_pos_right increase (by norm_num))
  have pr (z) (hz : q z r=0) : q z z≤0 := by
    change areaFamily.form _ (ambientArea R H) (E z) (E z)≤0
    rw [row]
    apply row_primitive r w L hw
    · intro a b; exact (row a b).symm.trans ((sym a b).trans (row b a))
    · intro t a ne eq pt
      rcases modes t a ne eq with neg|one
      · exact ((not_le_of_gt pt) neg).elim
      · subst t
        exact fan_fixed_space (by decide) u k V r w L hr fix positive jump a (by simpa using eq)
    · change areaFamily.form _ (ambientArea R H) (E z) (E r)=0 at hz
      rw [row] at hz
      calc
        _ = ∑ i, z i*L i r := Finset.sum_congr rfl (fun i _ => by rw [fix]; change _=z i*(w i*r i); ring)
        _ = 0 := hz
  have eval (T U : Body 4) (gt : bodyOnFan u V.vertex k T) (gu : bodyOnFan u V.vertex k U) :
      q (h T) (h U)=mixedQ (Fin.cons R H) T U := by
    change areaFamily.form _ (ambientArea R H) (E (fun i => supportFn T (u i))) (E (fun i => supportFn U (u i)))=_
    rw [realize _ gt,realize _ gu,areaFamily.form_body_body]
  have nn : 0 ≤ q (h X) (h X) := (eval X X gX gX).symm ▸ areaFamily.nonneg_body _ (ambientArea R H) X X
  simpa only [eval X X gX gX,eval Y Y gY gY,eval X Y gX gY] using determinant q sym r pr (h X) (h Y) nn

end AFEquality.FanBochnerFour
