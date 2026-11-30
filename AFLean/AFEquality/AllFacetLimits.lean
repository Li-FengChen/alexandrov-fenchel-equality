import AFEquality.AllFacetSteps
import AFEquality.SimplexSegmentBound

open Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

set_option maxHeartbeats 1500000 in
private theorem mixed_limit {m : ℕ} {C : Fin m → Body (m+2)} {K L : Body (m+2)}
    {Cj : ℕ → Fin m → Body (m+2)} {Kj Lj : ℕ → Body (m+2)}
    (hc : ∀ i, Tendsto (fun j => Cj j i) atTop (𝓝 (C i)))
    (hk : Tendsto Kj atTop (𝓝 K)) (hl : Tendsto Lj atTop (𝓝 L)) :
    Tendsto (fun j => mixedQ (Cj j) (Kj j) (Lj j)) atTop (𝓝 (mixedQ C K L)) := by
  let q : ((Fin m → Body (m+2)) × Body (m+2) × Body (m+2)) → ℝ := fun z => mixedQ z.1 z.2.1 z.2.2
  have cc : Continuous q := mixedQ_continuous (fun i => (continuous_apply i).comp continuous_fst)
    (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
  have seq : Tendsto Cj atTop (𝓝 C) := tendsto_pi_nhds.mpr hc
  change Tendsto (q ∘ fun j => (Cj j,Kj j,Lj j)) atTop (𝓝 (q (C,K,L)))
  exact (cc.tendsto (C,K,L)).comp (seq.prodMk_nhds (hk.prodMk_nhds hl))

private theorem signed_diag {m : ℕ} (C : Fin m → Body (m+2)) (rep : areaFamily C)
    (K L : Body (m+2)) (a : ℝ) :
    let f := ofBody K-a • ofBody L
    areaFamily.form C rep f f=mixedQ C K K-2*a*mixedQ C K L+a^2*mixedQ C L L := by
  dsimp only
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    areaFamily.form_body_body,mixedQ_comm C L K]
  ring

private theorem axis_energy_expand {m : ℕ} (C : Fin m → Body (m+2)) (rep : areaFamily C)
    (T K L : Body (m+2)) (a : ℝ) (pos : 0 < mixedQ C T T) :
    terminalEnergy C rep T (ofBody K-a • ofBody L) =
      Real.sqrt (2*(mixedQ C K T-a*mixedQ C L T)^2-
        mixedQ C T T*(mixedQ C K K-2*a*mixedQ C K L+a^2*mixedQ C L L)) := by
  unfold terminalEnergy energySq
  rw [signed_diag,areaFamily.form_body_body]
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,areaFamily.form_body_body]
  congr 1
  field_simp [pos.ne']

/-- Quantitative error vanishes for any sequence with a radical limit. No
rate, spectral gap, or boundedness of interpolation operators is an input. -/
theorem terminal_energy_radical_limit {m : ℕ} (C : Fin m → Body (m+2)) (K L T : Body (m+2)) (a : ℝ)
    (rad : ∀ Z, mixedQ C K Z=a*mixedQ C L Z)
    (Cj : ℕ → Fin m → Body (m+2)) (Kj Lj : ℕ → Body (m+2)) (rep : ∀ j, areaFamily (Cj j))
    (hc : ∀ i, Tendsto (fun j => Cj j i) atTop (𝓝 (C i)))
    (hk : Tendsto Kj atTop (𝓝 K)) (hl : Tendsto Lj atTop (𝓝 L))
    (pos : ∀ j, 0 < mixedQ (Cj j) T T) :
    Tendsto (fun j => terminalEnergy (Cj j) (rep j) T (ofBody (Kj j)-a • ofBody (Lj j))) atTop (𝓝 0) := by
  simp_rw [axis_energy_expand _ _ _ _ _ _ (pos _)]
  have kk := mixed_limit hc hk hk
  have kl := mixed_limit hc hk hl
  have ll := mixed_limit hc hl hl
  have kt := mixed_limit hc hk (tendsto_const_nhds (x := T))
  have lt := mixed_limit hc hl (tendsto_const_nhds (x := T))
  have tt := mixed_limit hc (tendsto_const_nhds (x := T)) (tendsto_const_nhds (x := T))
  have diag := (kk.sub ((tendsto_const_nhds (x := 2*a)).mul kl)).add ((tendsto_const_nhds (x := a^2)).mul ll)
  have mom := kt.sub ((tendsto_const_nhds (x := a)).mul lt)
  have h := ((tendsto_const_nhds (x := (2:ℝ))).mul (mom.pow 2)).sub (tt.mul diag)
  have dz : mixedQ C K K-2*a*mixedQ C K L+a^2*mixedQ C L L=0 := by
    rw [rad K,mixedQ_comm C L K,rad L]; ring
  have lim := (Real.continuous_sqrt.tendsto _).comp h
  simpa only [Function.comp_def,dz,rad T,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,Real.sqrt_zero] using lim

/-- With genuine common-fan geometry on each approximant and an ordinary
simplex face formula, proportionality of the limiting mixed area pairings
gives the SAME translation on the support for every test Z in every n≥3. -/
theorem all_dimensions_radical_of_fan_sequence {m : ℕ} (C : Fin (m+1) → Body (m+3))
    (K L B T : Body (m+3)) (ball : isUnitBall B) (a : ℝ) (rad : ∀ Z, mixedQ C K Z=a*mixedQ C L Z)
    (area : ∀ G : Fin (m+1) → Body (m+3), areaFamily G) (af : ∀ G : Fin (m+1) → Body (m+3), OrdinaryAF G)
    (areaL : ∀ G : Fin m → Body (m+2), areaFamily G) (afL : ∀ G : Fin m → Body (m+2), OrdinaryAF G)
    (axis : 0 < mixedQ (m := m+1) (fun _ => T) T T)
    (rays : Fin (m+3) → Dir (m+3)) (w : Dir (m+3)) (basis : Basis (Fin (m+3)) ℝ (Point (m+3)))
    (hb : ∀ i, basis i=(rays i).val)
    (supp : ∀ z ∈ measureSupport (area (fun _ => T) T).choose, z=w ∨ ∃ i, z=rays i)
    (weights : Fin (m+3) → ℝ) (extra : ℝ) (pw : ∀ i, 0 < weights i) (pe : 0 ≤ extra)
    (formula : ∀ X, ((m+3:ℕ):ℝ)*mixedQ (m := m+1) (fun _ => T) X T =
      (∑ i, weights i*supportFn X (rays i))+extra*supportFn X w)
    (Cj : ℕ → Fin (m+1) → Body (m+3)) (Kj Lj : ℕ → Body (m+3))
    (hc : ∀ i, Tendsto (fun j => Cj j i) atTop (𝓝 (C i)))
    (hk : Tendsto Kj atTop (𝓝 K)) (hl : Tendsto Lj atTop (𝓝 L)) (d : ℕ → ℕ)
    (u : ∀ j, Fin (d j) → Dir (m+3)) (E : ∀ j, (Fin (d j) → ℝ) →ₗ[ℝ] supportDifferences (m+3))
    (S : ∀ j, ReplacementChart (Cj j) T (u j) (E j)) (goodK : ∀ j, (S j).good (Kj j))
    (goodL : ∀ j, (S j).good (Lj j)) :
    ∃ v : Point (m+3), ∀ Z : Body (m+3), fits K L (area C Z).choose a v := by
  let t := mixedQ (m := m+1) (fun _ => T) T T
  have mono (j) : t ≤ mixedQ (Cj j) T T := referencewise_mono _ _ area (S j).inside T T
  have pos (j) := axis.trans_le (mono j)
  have qlim := mixed_limit hc (tendsto_const_nhds (x := T)) (tendsto_const_nhds (x := T))
  have limitPos := axis.trans_le (le_of_tendsto_of_tendsto' tendsto_const_nhds qlim mono)
  have diag : areaFamily.form C (area C) (ofBody K-a • ofBody L) (ofBody K-a • ofBody L)=0 := by
    rw [signed_diag,rad K,mixedQ_comm C L K,rad L]; ring
  let x (j) := (fun i => supportFn (Kj j) (u j i))-a • (fun i => supportFn (Lj j) (u j i))
  have real (j) : E j (x j)=ofBody (Kj j)-a • ofBody (Lj j) := by
    simp only [x,map_sub,map_smul,(S j).realize _ (goodK j),(S j).realize _ (goodL j)]
  choose v bound using fun j => all_references_facet_estimate (S j) area af areaL afL axis rays w basis hb supp (x j)
  have energy := terminal_energy_radical_limit C K L T a rad Cj Kj Lj (fun j => area (Cj j)) hc hk hl pos
  let M := (18:ℝ)^(m+1)+8*∑ k ∈ Finset.range (m+1), (18:ℝ)^k
  have up := ((tendsto_const_nhds (x := M)).mul (qlim.div_const t)).mul energy
  have small : Tendsto (fun j => terminalError (Cj j) (area (Cj j)) T (ofBody (Kj j)-a • ofBody (Lj j)) (v j)) atTop (𝓝 0) := by
    apply squeeze_zero _ _ (by simpa only [mul_zero] using up)
    · intro j
      change 0 ≤ (∫ u, |((ofBody (Kj j)-a • ofBody (Lj j))-ofBody (pointBody (v j))).val u| ∂(area (Cj j) T).choose)/_
      exact div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (by positivity)
    · intro j
      simpa only [real] using bound j
  exact fixed_simplex_all_supports C area B T K L ball rays w weights extra basis hb pw pe formula
    (af C) limitPos a diag Cj Kj Lj (fun j => (S j).inside) hc hk hl v small

/-- Turn positive AF equality into proportional mixed-volume rows in any
dimension. The scalar is uniquely normalized by the L diagonal. -/
theorem positive_equality_radical {m : ℕ} (C : Fin m → Body (m+2)) (rep : areaFamily C)
    (af : OrdinaryAF C) (K L : Body (m+2)) (pos : 0 < mixedQ C K L)
    (eq : mixedQ C K L^2=mixedQ C K K*mixedQ C L L) :
    ∃ a : ℝ, 0 < a ∧ ∀ Z, mixedQ C K Z=a*mixedQ C L Z := by
  have ll : 0 < mixedQ C L L := by
    rcases (areaFamily.nonneg_body C rep L L).eq_or_lt with hz|p
    · rw [←hz,mul_zero] at eq
      exact ((sq_pos_of_pos pos).ne' eq).elim
    · exact p
  let a := mixedQ C K L / mixedQ C L L
  obtain ⟨ha,hn,hd⟩ := normalizeEquality _ _ _ pos ll eq
  let Q := areaFamily.form C rep
  let f := ofBody K-a • ofBody L
  have norm : Q f (ofBody L)=0 := by
    simpa only [Q,f,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      areaFamily.form_body_body] using hn
  have axis : 0 < Q (ofBody L) (ofBody L) := by simpa only [Q,areaFamily.form_body_body] using ll
  refine ⟨a,ha,fun Z => ?_⟩
  have e := radical_of_normalized Q (areaFamily.form_sym C rep) (ofBody L) axis
    (areaFamily.primitive_of_AF C rep af L ll) f norm ((signed_diag C rep K L a).trans hd) (ofBody Z)
  apply sub_eq_zero.mp
  simpa only [Q,f,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,areaFamily.form_body_body] using e

/-- Agreement on the supports of two test measures suffices to recover
ordinary equality. For the formulation with B one may use inclusion of
these supports in the support of its representing measure. -/
theorem equality_of_two_test_supports {m : ℕ} (C : Fin m → Body (m+2)) (rep : areaFamily C)
    (K L : Body (m+2)) (a : ℝ) (v : Point (m+2))
    (k : fits K L (rep K).choose a v) (l : fits K L (rep L).choose a v) :
    mixedQ C K L^2=mixedQ C K K*mixedQ C L L := by
  have pair (Z) (fit : fits K L (rep Z).choose a v) : mixedQ C K Z=a*mixedQ C L Z :=
    pairFromFit fit ⟨(rep Z).choose,ae_on_support _,(rep Z).choose_spec⟩
  have e := pair K k
  rw [mixedQ_comm C L K] at e
  rw [e,pair L l]
  ring

end AFEquality
