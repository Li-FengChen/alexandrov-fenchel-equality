import AFEquality.FanRealization
import Mathlib.Topology.Baire.Lemmas

open Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace AFEquality

/-- For heights in a finite half-space description, retain all simultaneous
equalities that occur at a feasible point in a given compact window. -/
def activeWitness {n : ℕ} {ι : Type*} (u : ι → Point n) (K : Set (Point n))
    (s : Finset ι) (h : ι → ℝ) : Prop :=
  ∃ x ∈ K, (∀ i, dot (u i) x ≤ h i) ∧ ∀ i ∈ s, dot (u i) x = h i

theorem nearby_active_witness {n : ℕ} {ι : Type*} [Fintype ι] (u : ι → Point n)
    {K : Set (Point n)} (compact : IsCompact K) (h : ι → ℝ) :
    ∀ᶠ k in 𝓝 h, ∀ s : Finset ι, activeWitness u K s k → activeWitness u K s h := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  apply eventually_all.mpr
  intro s
  by_cases yes : activeWitness u K s h
  · exact Eventually.of_forall (fun _ _ => yes)
  have closed : IsClosed {k | activeWitness u K s k} := by
    let A := {p : (ι → ℝ) × K | (∀ i, dot (u i) p.2.val ≤ p.1 i) ∧
      ∀ i : s, dot (u i.val) p.2.val = p.1 i.val}
    have c : IsClosed A := by
      apply IsClosed.inter
      · change IsClosed {p : (ι → ℝ) × K | ∀ i : ι, dot (u i) p.2.val ≤ p.1 i}
        rw [Set.setOf_forall]
        exact isClosed_iInter (fun i => isClosed_le
          (show Continuous (fun p : (ι → ℝ) × K => dot (u i) p.2.val) from
            (dot_continuous _).comp (continuous_subtype_val.comp continuous_snd))
          ((continuous_apply i).comp continuous_fst))
      · change IsClosed {p : (ι → ℝ) × K | ∀ i : s, dot (u i.val) p.2.val = p.1 i.val}
        rw [Set.setOf_forall]
        exact isClosed_iInter (fun i => isClosed_eq
          (show Continuous (fun p : (ι → ℝ) × K => dot (u i.val) p.2.val) from
            (dot_continuous _).comp (continuous_subtype_val.comp continuous_snd))
          ((continuous_apply i.val).comp continuous_fst))
    have desc : Prod.fst '' A = {k | activeWitness u K s k} := by
      ext k
      constructor
      · rintro ⟨⟨_,x⟩,⟨le,eq⟩,rfl⟩
        exact ⟨x.val,x.property,le,fun i hi => eq ⟨i,hi⟩⟩
      · rintro ⟨x,hx,le,eq⟩
        exact ⟨⟨k,⟨x,hx⟩⟩,⟨le,fun i => eq i.val i.property⟩,rfl⟩
    exact desc ▸ isClosedMap_fst_of_compactSpace A c
  filter_upwards [closed.isOpen_compl.mem_nhds yes] with k hk ha
  exact (hk ha).elim

/-- Arbitrarily small changes of the heights simultaneously remove all
linearly dependent intersections and keep every feasible incidence on a
face of the old system. The old body can be nonsimple. -/
theorem generic_facet_perturbation {n : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Point n) {K : Set (Point n)} (compact : IsCompact K) (h : ι → ℝ)
    {U : Set (ι → ℝ)} (near : U ∈ 𝓝 h) :
    ∃ k ∈ U, (∀ s : Finset ι, activeWitness u K s k → activeWitness u K s h) ∧
      ∀ (x : Point n) (s : Finset ι), (∀ i ∈ s, dot (u i) x = k i) →
        LinearIndependent ℝ (fun i : s => u i.val) := by
  classical
  let Bad := {s : Finset ι // ¬LinearIndependent ℝ (fun i : s => u i.val)}
  have dep (s : Bad) := Fintype.not_linearIndependent_iff.mp s.property
  choose c zero j nonzero using dep
  let L (s : Bad) (k : ι → ℝ) := ∑ i : s.val, c s i * k i.val
  let A (s : Bad) := {k : ι → ℝ | L s k ≠ 0}
  have op (s : Bad) : IsOpen (A s) := isOpen_ne_fun
    (continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply i.val))) continuous_const
  have dense (s : Bad) : Dense (A s) := by
    apply Metric.dense_iff.mpr
    intro k r hr
    by_cases hk : L s k = 0
    · let d : ι → ℝ := Pi.single (j s).val (r/2)
      refine ⟨k+d,?_,?_⟩
      · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,Pi.norm_single,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      · have hd : (∑ i : s.val, c s i * d i.val) = c s (j s)*(r/2) := by
          rw [Finset.sum_eq_single (j s)]
          · simp [d]
          · intro i _ hn
            have ne : i.val ≠ (j s).val := fun h => hn (Subtype.ext h)
            simp [d,Pi.single_apply,ne]
          · simp
        change L s (k+d) ≠ 0
        have e : L s (k+d) = L s k + ∑ i : s.val, c s i * d i.val := by
          simp only [L,Pi.add_apply,mul_add,Finset.sum_add_distrib]
        rw [e,hk,zero_add,hd]
        exact mul_ne_zero (nonzero s) (half_pos hr).ne'
    · exact ⟨k,mem_ball_self hr,hk⟩
  have allDense : Dense (⋂ s : Bad, A s) := dense_iInter_of_isOpen op dense
  have wnd : (U ∩ {k | ∀ s : Finset ι, activeWitness u K s k → activeWitness u K s h}) ∈ 𝓝 h :=
    inter_mem near (nearby_active_witness u compact h)
  obtain ⟨k,ok,hk⟩ := allDense.inter_nhds_nonempty wnd
  refine ⟨k,hk.1,hk.2,?_⟩
  intro x s hit
  by_contra hn
  let b : Bad := ⟨s,hn⟩
  apply (mem_iInter.mp ok b : L b k ≠ 0)
  have coord (j : Fin n) := congrFun (zero b) j
  have ident : L b k = ∑ j : Fin n, (∑ i : b.val, c b i * u i.val j)*x j := by
    unfold L
    simp_rw [←hit _ (Subtype.property _),dot,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [ident]
  apply Finset.sum_eq_zero
  intro j _
  have z : (∑ i : b.val, c b i * u i.val j) = 0 := by
    simpa [Finset.sum_apply,smul_eq_mul] using coord j
  rw [z,zero_mul]

end AFEquality
