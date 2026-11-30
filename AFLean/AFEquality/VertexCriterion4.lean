import AFEquality.FacetMeasure4
import AFEquality.FacetPerturbation

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AFEquality

/-- Build the entire finite input from vertices, incidence, normal cones and
the ordinary face formula. No interpolation operator is an input. -/
noncomputable def commonFacetData4_of_vertices {κ : Type*} [Fintype κ] [Nonempty κ]
    {d : ℕ} (u : Fin d → Dir 4) (p : κ → Point 4) (h : Fin d → ℝ)
    (feasible : ∀ v i, dot (u i).val (p v) ≤ h i)
    (onFacet : ∀ i, ∃ v, dot (u i).val (p v)=h i)
    (bases : ∀ v, Basis {i // dot (u i).val (p v)=h i} ℝ (Point 4))
    (basisRay : ∀ v i, bases v i=(u i.val).val)
    (cover : ∀ w, ∃ v c, facetCone u p h v w c)
    (P : BodyTuple4) (T : Body 4)
    (first : FaceGeometry4 P.1 P.2.1 T u (bodyOnFan u p h))
    (second : FaceGeometry4 P.2.1 T T u (bodyOnFan u p h))
    (K : bodyOnFan u p h P.2.2.1) (L : bodyOnFan u p h P.2.2.2) :
    CommonFacetData4 P T := by
  let ex := fan_body_generators u p h feasible onFacet bases basisRay cover
  let E := ex.choose
  obtain ⟨ray,realize,span⟩ := ex.choose_spec
  exact ⟨d,u,E,⟨_,first,ray,realize,span⟩,⟨_,second,ray,realize,span⟩,K,L⟩

/-- Independent translations of the two reference bodies preserve every mixed
test and its representing measure, including the ball-test support. -/
theorem mixedQ_translate_refs4 (C D X Y : Body 4) (v w : Point 4) :
    mixedQ (m := 2) ![pointBody v+C,pointBody w+D] X Y = mixedQ ![C,D] X Y := by
  have trans (A G Z W : Body 4) (p : Point 4) :
      mixedQ (m := 2) ![A,G] (pointBody p+W) Z = mixedQ ![A,G] W Z := by
    simpa using mixedQ_homothet4 A G Z W p (show (0:ℝ) ≤ 1 by norm_num)
  rw [mixedQ_swap_pairs4 X Y,trans,mixedQ_comm _ C,trans,mixedQ_comm _ D,←mixedQ_swap_pairs4 X Y C D]

theorem actual_area_translate_refs4 (C D Z : Body 4) (v w : Point 4) :
    actualMixedArea4 (pointBody v+C) (pointBody w+D) Z = actualMixedArea4 C D Z := by
  apply (existsUnique_mixedArea4 C D Z).unique _ (actualMixedArea4_represents ..)
  obtain ⟨finite,body⟩ := actualMixedArea4_represents (pointBody v+C) (pointBody w+D) Z
  exact ⟨finite,fun X => (body X).trans (by rw [mixedQ_translate_refs4])⟩

/-- Translate the references to a common interior origin before taking the
common-fan sequence. The statement on the original bodies is recovered. -/
theorem loritz4_of_recentered_fan {C D K L : Body 4} (v w : Point 4) (T : Body 4)
    (term : FacetTerminal4 T) (af : ∀ A G, ordinaryAF4 A G)
    (Pj : ℕ → BodyTuple4) (lim : Tendsto Pj atTop (𝓝 (pointBody v+C,pointBody w+D,K,L)))
    (s : ∀ j, CommonFacetData4 (Pj j) T)
    (hc : (interior (pointBody v+C : Set (Point 4))).Nonempty)
    (hd : (interior (pointBody w+D : Set (Point 4))).Nonempty)
    (pos : 0 < mixedQ (m := 2) ![C,D] K L) :
    mixedQ (m := 2) ![C,D] K L^2 = mixedQ ![C,D] K K*mixedQ ![C,D] L L ↔
    ∃ (a : ℝ) (z : Point 4), 0 < a ∧ fits K L (actualMixedArea4 C D standardBall4.val) a z := by
  have pos' : 0 < mixedQ (m := 2) ![pointBody v+C,pointBody w+D] K L := by
    rwa [mixedQ_translate_refs4]
  have result := loritz4_of_common_fan_data T term af lim s hc hd pos'
  simpa only [tupleRefs4,mixedQ_translate_refs4,actual_area_translate_refs4] using result

end AFEquality
