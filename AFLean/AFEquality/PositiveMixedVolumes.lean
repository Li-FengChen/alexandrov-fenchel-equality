import AFEquality.FourEqualityClosure

open Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

/-- The raw polarization of volume has a strictly positive tuple in each
dimension, without a mixed-area representation or an AF inequality. -/
theorem positive_mixed_seed (m : ℕ) :
    ∃ (C : Fin m → Body (m+2)) (K L : Body (m+2)), 0 < mixedQ C K L := by
  induction m with
  | zero =>
    obtain ⟨_,V,origin,_,_⟩ := coordinate_simplex_in (n := 1) (U := univ) Filter.univ_mem
    let T := fanVertexHull V.vertex
    refine ⟨Fin.elim0,T,T,?_⟩
    rw [PlanarSlices.planar_self]
    apply ENNReal.toReal_pos _ T.isCompact.measure_ne_top
    exact (lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨_,origin⟩) (measure_mono interior_subset)).ne'
  | succ m ih =>
    obtain ⟨C,K,L,positive⟩ := ih
    let u : Dir (m+3) := axisRay 0
    let F := euclideanFacetFrame u
    let lift (T : Body (m+2)) := chartBody F.lift T
    have back (T) : chartBody F.projection (lift T)=T := by
      ext y
      constructor
      · rintro ⟨_,⟨z,hz,rfl⟩,e⟩
        rw [F.rightInv] at e; exact e ▸ hz
      · intro hy; exact ⟨F.lift y,⟨_,hy,rfl⟩,F.rightInv y⟩
    have level (T) : ∃ b : ℝ, ∀ x ∈ lift T, dot u.val x=b := by
      refine ⟨0,?_⟩; rintro _ ⟨z,_,rfl⟩; exact F.tangent z
    have prism := mixed_normal_prism u (fun j => lift (C j)) (lift K) (lift L)
      (fun j => level _) (level _) (level _)
    change ((m+3:ℕ):ℝ)*mixedQ _ _ _ =
      mixedQ (fun i => chartBody F.projection (lift (C i))) (chartBody F.projection (lift K))
        (chartBody F.projection (lift L)) at prism
    simp only [back] at prism
    exact ⟨_,_,_,pos_of_mul_pos_right (prism.symm ▸ positive) (by positivity)⟩

open private areaFamily.inside_homothet from AFEquality.VirtualMoment in
private theorem positive_replace {m : ℕ} (C : Fin m → Body (m+2)) (rep : areaFamily C)
    (X Y T : Body (m+2)) (pos : 0 < mixedQ C X Y) (full : (interior (T : Set (Point (m+2)))).Nonempty) :
    0 < mixedQ C T Y := by
  obtain ⟨a,p,ha,inc⟩ := areaFamily.inside_homothet T X full
  have le := areaFamily.body_mono C rep Y inc
  have id : mixedQ C (pointBody p+a • T) Y=a*mixedQ C T Y := by
    rw [←areaFamily.form_body_body C rep,ofBody_add,ofBody_scale T ha.le,map_add,map_smul,
      LinearMap.add_apply,LinearMap.smul_apply,areaFamily.form_body_body,areaFamily.form_body_body,
      mixedQ_point,zero_add,smul_eq_mul]
  exact pos_of_mul_pos_right (pos.trans_le (le.trans_eq id)) ha.le

/-- In any dimension, positive area representation alone yields strict
positivity for a tuple consisting of full-dimensional bodies. -/
theorem positive_full_mixed {m : ℕ} (area : ∀ G : Fin m → Body (m+2), areaFamily G)
    (C : Fin m → Body (m+2)) (K L : Body (m+2))
    (hc : ∀ i, (interior (C i : Set (Point (m+2)))).Nonempty)
    (hk : (interior (K : Set (Point (m+2)))).Nonempty)
    (hl : (interior (L : Set (Point (m+2)))).Nonempty) : 0<mixedQ C K L := by
  classical
  obtain ⟨D,X,Y,pos⟩ := positive_mixed_seed m
  let G (s : Finset (Fin m)) (i) := if i ∈ s then C i else D i
  have go (s : Finset (Fin m)) : 0 < mixedQ (G s) X Y := by
    induction s using Finset.induction_on with
    | empty => simpa [G] using pos
    | @insert i s hi ih =>
      have upd : G (insert i s)=Function.update (G s) i (C i) := by
        funext j; by_cases e : j=i
        · subst j; simp [G]
        · simp [G,Function.update_of_ne e,e]
      rw [upd,mixedQ_swap_slot (Function.update (G s) i (C i)) i X Y,Function.update_idem,Function.update_self]
      rw [mixedQ_swap_slot (G s) i X Y] at ih
      exact positive_replace _ (area _) _ _ _ ih (hc i)
  have seed : 0 < mixedQ C X Y := by simpa [G] using go Finset.univ
  have left := positive_replace C (area C) X Y K seed hk
  rw [mixedQ_comm C K Y] at left
  rw [mixedQ_comm C K L]
  exact positive_replace C (area C) Y K L left hl

end AFEquality
