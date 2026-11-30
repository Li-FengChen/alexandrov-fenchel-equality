import AFEquality.FacetFrames
import AFEquality.IrredundantFacets

open Set Filter Metric
open scoped Topology BigOperators Pointwise
noncomputable section
namespace AFEquality

/-- One finite common simple fan for the tuple; the fixed terminal body
may have a strictly coarser fan. Every approximating body has genuine facets
in the Euclidean face charts, including the two test bodies. -/
structure TupleFan {n r : ℕ} (T : Body (n+1)) (A : Fin r → Body (n+1)) where
  count : ℕ
  u : Fin count → Dir (n+1)
  k : Fin count → ℝ
  V : HalfspaceVertexData u k
  terminal : bodyOnFan u V.vertex k T
  bodies : ∀ j, bodyOnFan u V.vertex k (A j)
  full : ∀ j i, (interior (chartBody (euclideanFacetFrame (u i)).projection
    (exposedFaceBody (u i) (A j)) : Set (Point n))).Nonempty

private theorem finite_sum_hull {r n : ℕ} (A : Fin r → Body n) (finite : ∀ j, FiniteHull (A j)) :
    FiniteHull (∑ i, A i) := by
  classical
  have aux (s : Finset (Fin r)) : FiniteHull (∑ i ∈ s,A i) := by
    induction s using Finset.induction_on with
    | empty => simpa using finiteHull_point (0 : Point n)
    | @insert i s hi ih => simpa [Finset.sum_insert hi] using (finite i).add ih
  exact aux _

/-- Thicken all the summands of a finite Minkowski sum on the same simple
fan. Each old summand stays inside the corresponding new one. -/
theorem thicken_finite_tuple {n r : ℕ} (T : Body (n+1)) (A : Fin r → Body (n+1))
    (ft : FiniteHull T) (zero : (0 : Point (n+1)) ∈ interior (T : Set (Point (n+1))))
    (finite : ∀ j, FiniteHull (A j)) :
    ∃ G : Body (n+1), (0 : Point (n+1)) ∈ G ∧ ∀ t : ℝ, 0 < t →
      Nonempty (TupleFan T (fun j => A j+t • G)) := by
  classical
  let S := ∑ i, A i
  obtain ⟨p,hp⟩ := S.nonempty
  let Q := pointBody (-p)
  let W := Q+S+T
  have oz : (0 : Point (n+1)) ∈ Q+S := ⟨-p,rfl,p,hp,neg_add_cancel p⟩
  have sub : (T : Set (Point (n+1))) ⊆ W := fun z hz => ⟨0,oz,z,hz,zero_add z⟩
  obtain ⟨d,u,desc,pos,facets⟩ := irredundant_finite_hull W (((finiteHull_point (-p)).add (finite_sum_hull A finite)).add ft)
    (interior_mono sub zero)
  obtain ⟨k,_,V,pk,strict,summands⟩ := common_fan_for_summands W u desc pos facets (U := univ) univ_mem
  let G := fanVertexHull V.vertex
  have g0 : (0 : Point (n+1)) ∈ G := by
    change (0 : Point (n+1)) ∈ (fanVertexHull V.vertex : Set _)
    rw [V.description]; intro i; simpa [dot] using (pk i).le
  refine ⟨G,g0,fun t pt => ?_⟩
  have gA (j) : bodyOnFan u V.vertex k (A j) := by
    let S' := ∑ i ∈ Finset.univ.erase j, A i
    have eq : A j+S'=S := Finset.add_sum_erase _ _ (Finset.mem_univ j)
    apply summands _ (Q+S'+T)
    dsimp only [W]
    rw [← eq]
    simp only [add_assoc,add_left_comm,add_comm]
  refine ⟨⟨d,u,k,V,summands T (Q+S) (add_comm ..),
    fun j => (thickened_reference_on_fan V (gA j) pt).1,fun j i => ?_⟩⟩
  let F := euclideanFacetFrame (u i)
  exact thickened_facet_interior V i F.projection F.lift F.rightInv F.tangent (strict i) (A j) pt

/-- All finite tuples in every dimension admit a simultaneous Hausdorff
approximation by simple-fan polytopes. Any tuple entry containing the fixed
finite core T keeps T at every index. The initial input bodies may be points. -/
theorem simultaneous_fan_sequence {n r : ℕ} (T : Body (n+1)) (A : Fin r → Body (n+1))
    (ft : FiniteHull T) (zero : (0 : Point (n+1)) ∈ interior (T : Set (Point (n+1)))) :
    ∃ Aj : ℕ → Fin r → Body (n+1), Tendsto Aj atTop (𝓝 A) ∧
      (∀ j, Nonempty (TupleFan T (Aj j))) ∧ ∀ j i, ((T : Set (Point (n+1))) ⊆ A i) → (T : Set (Point (n+1))) ⊆ Aj j i := by
  classical
  obtain ⟨S,fs,eq⟩ := ft
  have st : S ⊆ T := eq ▸ subset_convexHull ℝ S
  let e (j : ℕ) := (1:ℝ)/((j:ℝ)+1)
  have pe (j) : 0 < e j := by dsimp [e]; positivity
  have pick (j : ℕ) (i) : ∃ X : Body (n+1), FiniteHull X ∧ dist X (A i) ≤ e j ∧
      (((T : Set (Point (n+1))) ⊆ A i) → (T : Set (Point (n+1))) ⊆ X) := by
    by_cases h : (T : Set (Point (n+1))) ⊆ A i
    · obtain ⟨X,fin,core,_,close⟩ := finite_hull_net (A i) fs (st.trans h) (pe j)
      exact ⟨X,fin,close,fun _ => eq ▸ core⟩
    · obtain ⟨X,fin,_,_,close⟩ := finite_hull_net (A i) finite_empty (empty_subset _) (pe j)
      exact ⟨X,fin,close,fun bad => (h bad).elim⟩
  choose P fin near core using pick
  choose G origin good using fun j => thicken_finite_tuple T (P j) ⟨S,fs,eq⟩ zero (fin j)
  let Q (j : ℕ) (t : ℝ) (i : Fin r) := P j i+t • G j
  have pickT (j) : ∃ t : ℝ, 0 < t ∧ dist (Q j t) (P j) < e j := by
    have lim : Tendsto (Q j) (𝓝 0) (𝓝 (P j)) := tendsto_pi_nhds.mpr fun _ => thicken_limit _ _ (origin j)
    have close : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (Q j t) (P j) < e j :=
      (lim.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually (ball_mem_nhds _ (pe j))
    have pt : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
    exact (pt.and close).exists
  choose t pt close using pickT
  have e0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun j => Q j (t j),tendsto_iff_dist_tendsto_zero.mpr ?_,fun j => good j _ (pt j),?_⟩
  · have twice : Tendsto (fun j => e j+e j) atTop (𝓝 0) := by simpa only [add_zero] using e0.add e0
    apply squeeze_zero (fun _ => dist_nonneg) _ twice
    intro j
    exact (dist_triangle _ (P j) _).trans (add_le_add (close j).le ((dist_pi_le_iff (pe j).le).mpr (near j)))
  · intro j i h x hx
    exact ⟨x,core j i h hx,t j • (0 : Point (n+1)),Set.smul_mem_smul_set (origin j),by simp⟩

end AFEquality
