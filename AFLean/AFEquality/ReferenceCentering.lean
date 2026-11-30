import AFEquality.TupleRadical

open Set Filter
open scoped Topology BigOperators Pointwise
noncomputable section
namespace AFEquality

/-- Independent changes of origin in every reference slot. Direct
translation invariance of Lebesgue volume suffices for this identity. -/
theorem mixedQ_translate_tuple {m : ℕ} (C : Fin m → Body (m+2)) (p : Fin m → Point (m+2)) (X Y : Body (m+2)) :
    mixedQ (fun i => pointBody (p i)+C i) X Y=mixedQ C X Y := by
  classical
  have pt (v w : Point (m+2)) : pointBody v+pointBody w=pointBody (v+w) := by
    apply SetLike.coe_injective
    change ({v} : Set (Point (m+2)))+{w}={v+w}
    exact singleton_add_singleton
  have pts (s : Finset (Fin m)) : ∑ i ∈ s,pointBody (p i)=pointBody (∑ i ∈ s,p i) := by
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | @insert i s hi ih => simp only [Finset.sum_insert hi,ih,pt]
  unfold mixedQ
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  simp only [Finset.sum_add_distrib,pts,add_assoc,translate_volume]

/-- The chosen representing measure also survives re-centering, by
uniqueness on support functions. -/
theorem area_translate_tuple {m : ℕ} (C : Fin m → Body (m+2)) (p : Fin m → Point (m+2))
    (area : ∀ G : Fin m → Body (m+2), areaFamily G) (Z : Body (m+2)) :
    (area (fun i => pointBody (p i)+C i) Z).choose=(area C Z).choose := by
  apply representsArea_unique (euclideanBall_isUnit _) _ (area C Z).choose_spec
  obtain ⟨hf,h⟩ := (area (fun i => pointBody (p i)+C i) Z).choose_spec
  exact ⟨hf,fun X => (h X).trans (by rw [mixedQ_translate_tuple])⟩

private theorem translated_center {n : ℕ} (A : Body n) {p : Point n} (hp : p ∈ interior (A : Set (Point n))) :
    (pointBody (-p)+A : Set (Point n)) ∈ 𝓝 0 := by
  have hn : ∀ᶠ y : Point n in 𝓝 0, p+y ∈ (A : Set (Point n)) := by
    have lim : ContinuousAt (fun y : Point n => p+y) 0 := continuousAt_const.add continuousAt_id
    apply lim.tendsto.eventually
    simpa using mem_interior_iff_mem_nhds.mp hp
  filter_upwards [hn] with y hy
  exact ⟨-p,rfl,p+y,hy,neg_add_cancel_left p y⟩

/-- Reduction in every n≥3 on all full-dimensional reference tuples.
The remaining simplex input concerns only a single body in an arbitrary
neighborhood of the origin. No geometric condition couples the references. -/
theorem positive_equality_of_small_simplices {m : ℕ} (C : Fin (m+1) → Body (m+3))
    (K L B : Body (m+3)) (ball : isUnitBall B) (full : ∀ i, (interior (C i : Set (Point (m+3)))).Nonempty)
    (area : ∀ G : Fin (m+1) → Body (m+3), areaFamily G) (af : ∀ G : Fin (m+1) → Body (m+3), OrdinaryAF G)
    (areaL : ∀ G : Fin m → Body (m+2), areaFamily G) (afL : ∀ G : Fin m → Body (m+2), OrdinaryAF G)
    (face : FanFaceSum m)
    (small : ∀ U ∈ 𝓝 (0 : Point (m+3)), ∃ T : Body (m+3), (T : Set (Point (m+3))) ⊆ U ∧ Nonempty (SimplexAxis T area))
    (pos : 0 < mixedQ C K L) :
    mixedQ C K L^2=mixedQ C K K*mixedQ C L L ↔
    ∃ (a : ℝ) (v : Point (m+3)), 0 < a ∧ ∀ Z, fits K L (area C Z).choose a v := by
  constructor
  · intro eq
    obtain ⟨a,pa,rad⟩ := positive_equality_radical C (area C) (af C) K L pos eq
    choose p hp using full
    let D i := pointBody (-p i)+C i
    have mem (i) : (D i : Set (Point (m+3))) ∈ 𝓝 0 := translated_center (C i) (hp i)
    obtain ⟨T,sub,⟨s⟩⟩ := small (⋂ i, (D i : Set (Point (m+3)))) (Filter.iInter_mem.mpr mem)
    have inside (i) : (T : Set (Point (m+3))) ⊆ D i := sub.trans (iInter_subset _ i)
    have rd (Z) : mixedQ D K Z=a*mixedQ D L Z := by simpa only [D,mixedQ_translate_tuple] using rad Z
    obtain ⟨v,fit⟩ := radical_of_common_simplex D K L B T ball a rd area af areaL afL face s inside
    exact ⟨a,v,pa,fun Z => by simpa only [D,area_translate_tuple] using fit Z⟩
  · rintro ⟨a,v,_,fit⟩
    exact equality_of_two_test_supports C (area C) K L a v (fit K) (fit L)

end AFEquality
