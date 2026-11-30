import AFEquality.FitLimit4
import Mathlib.LinearAlgebra.Dual.Lemmas

open Set MeasureTheory Filter
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

/-- A signed relation on at most five observations. Its discrepancy is
normalized to one. Indices may be redundant without changing the criterion. -/
def fiveObstruction4 {X : Type} (n : X → Point 4) (f : X → ℝ) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ 5) (x : Fin k → X) (c : Fin k → ℝ),
    (∑ i, c i • n (x i))=0 ∧ (∑ i, c i*f (x i))=1

private theorem linear_coordinates4 (g : Point 4 →ₗ[ℝ] ℝ) (x : Point 4) :
    g x = dot (fun i => g (Pi.single i 1)) x := by
  classical
  have decomp : (∑ i : Fin 4, x i • (Pi.single i 1 : Point 4))=x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply, mul_ite]
  conv_lhs => rw [←decomp]
  simp only [map_sum,map_smul,smul_eq_mul,dot]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- Finite observation criterion, valid for arbitrary data and also averaged
normals. Neither positivity of coefficients nor full rank of the normals is assumed. -/
theorem no_fit_iff_five4 {X : Type} (n : X → Point 4) (f : X → ℝ) :
    (¬ ∃ v : Point 4, ∀ x, f x = dot v (n x)) ↔ fiveObstruction4 n f := by
  classical
  constructor
  · intro nofit
    let F := fun x => (n x,f x)
    let P := Submodule.span ℝ (range F)
    let e : Point 4 × ℝ := (0,1)
    have he : e ∈ P := by
      by_contra hn
      obtain ⟨g,ne,zero⟩ := P.exists_dual_map_eq_bot_of_nmem hn inferInstance
      let g₀ := g.comp (LinearMap.inl ℝ (Point 4) ℝ)
      let v : Point 4 := fun i => -(g₀ (Pi.single i 1))/g e
      apply nofit
      refine ⟨v,fun x => ?_⟩
      have z : g (F x) = 0 := by
        have h : g (F x) ∈ P.map g := ⟨F x,Submodule.subset_span (mem_range_self x),rfl⟩
        rwa [zero,Submodule.mem_bot] at h
      have decomp : F x = (n x,0) + f x • e := by ext <;> simp [F,e]
      rw [decomp,map_add,map_smul,smul_eq_mul] at z
      change g₀ (n x) + f x*g e = 0 at z
      have coords := linear_coordinates4 g₀ (n x)
      have ev : dot v (n x) = -(dot (fun i => g₀ (Pi.single i 1)) (n x))/g e := by
        simp only [dot,v,←Finset.sum_div,←Finset.sum_neg_distrib]
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [ev,eq_div_iff ne,←coords]
      linarith only [z]
    obtain ⟨ι,b,_,span,ind⟩ := exists_linearIndependent' ℝ F
    letI := ind.finite
    letI := Fintype.ofFinite ι
    let k := Fintype.card ι
    let q := (Fintype.equivFin ι).symm
    have size : k ≤ 5 := by simpa [k,Module.finrank_prod] using ind.fintype_card_le_finrank
    have mem : e ∈ Submodule.span ℝ (range (F ∘ b)) := span.symm ▸ he
    obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
    have reindex : (∑ i : Fin k, d (q i) • F (b (q i)))=e :=
      (q.sum_comp (fun i => d i • F (b i))).trans hd
    refine ⟨k,size,b ∘ q,d ∘ q,?_,?_⟩
    · simpa [F,e,Function.comp_def] using congrArg (LinearMap.fst ℝ (Point 4) ℝ) reindex
    · simpa [F,e,Function.comp_def] using congrArg (LinearMap.snd ℝ (Point 4) ℝ) reindex
  · rintro ⟨k,_,x,c,hn,hf⟩ ⟨v,hv⟩
    have s : dot v (∑ i, c i • n (x i))=∑ i, c i*dot v (n (x i)) := by
      simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hn] at s
    simp only [dot,Pi.zero_apply,mul_zero,Finset.sum_const_zero] at s
    simp_rw [hv] at hf
    unfold dot at hf
    linarith only [s,hf]

/-- Every failure of the Loritz support conclusion is witnessed by a single
relation on at most five actual support directions. -/
theorem support_no_fit_iff_five4 (C D K L : Body 4) (a : ℝ) :
    let μ := actualMixedArea4 C D standardBall4.val
    (¬ ∃ v, fits K L μ a v) ↔
      fiveObstruction4 (fun u : measureSupport μ => u.val.val)
        (fun u => supportFn K u.val-a*supportFn L u.val) := by
  dsimp only
  apply Iff.trans _ (no_fit_iff_five4 ..)
  apply not_congr
  apply exists_congr
  intro v
  constructor
  · intro h u
    exact sub_eq_zero.mp (h u.val u.property)
  · intro h u hu
    exact sub_eq_zero.mpr (h ⟨u,hu⟩)

end AFEquality
