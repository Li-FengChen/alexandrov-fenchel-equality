import AFEquality.DiagonalPropagation

open MeasureTheory Set
open scoped BigOperators Pointwise
noncomputable section
namespace AFEquality

theorem planar_polarization (C : Fin 0 → Body 2) (K L : Body 2) :
    mixedQ C K L = (realVolume (K+L)-realVolume K-realVolume L)/2 := by
  have zero : realVolume (0 : Body 2)=0 := by
    change (volume ({0} : Set (Point 2))).toReal=0
    simp
  simp [mixedQ,zero,Finset.univ_eq_empty,Nat.factorial]

/-- Translate K and L inside their sum on opposite sides of a vertical
line. Their overlap has area zero, even if one of the sets is a segment. -/
theorem planar_mixed_nonnegative (C : Fin 0 → Body 2) (K L : Body 2) : 0 ≤ mixedQ C K L := by
  obtain ⟨p,hp,high⟩ := K.isCompact.exists_isMaxOn K.nonempty (continuous_apply (0 : Fin 2)).continuousOn
  obtain ⟨q,hq,low⟩ := L.isCompact.exists_isMinOn L.nonempty (continuous_apply (0 : Fin 2)).continuousOn
  let U := pointBody q + K
  let W := pointBody p + L
  have unionSub : (U : Set (Point 2)) ∪ W ⊆ K+L := by
    rintro _ (⟨a,ha,x,hx,rfl⟩ | ⟨b,hb,y,hy,rfl⟩)
    · obtain rfl : a=q := ha
      exact ⟨x,hx,_,hq,add_comm ..⟩
    · obtain rfl : b=p := hb
      exact ⟨_,hp,y,hy,rfl⟩
  have interSub : (U : Set (Point 2)) ∩ W ⊆
      (fun x : Point 2 => x 0) ⁻¹' {p 0+q 0} := by
    rintro z ⟨⟨a,ha,x,hx,ex⟩,⟨b,hb,y,hy,ey⟩⟩
    change a=q at ha
    change b=p at hb
    rw [ha] at ex
    rw [hb] at ey
    have a := congrFun ex 0
    have b := congrFun ey 0
    change z 0=p 0+q 0
    change q 0+x 0=z 0 at a
    change p 0+y 0=z 0 at b
    linarith only [a,b,show x 0 ≤ p 0 from high hx,show q 0 ≤ y 0 from low hy]
  have nullSet : volume ((U : Set (Point 2)) ∩ W)=0 :=
    measure_mono_null interSub (Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) 0 _)
  have add := measureReal_union_add_inter (μ := (volume : Measure (Point 2)))
    (s := (U : Set (Point 2))) W.isCompact.measurableSet U.isCompact.measure_ne_top W.isCompact.measure_ne_top
  have bound := measureReal_mono (μ := (volume : Measure (Point 2))) unionSub (K+L).isCompact.measure_ne_top
  have nullReal : volume.real ((U : Set (Point 2)) ∩ W)=0 := by simp [measureReal_def,nullSet]
  rw [nullReal,add_zero] at add
  change volume.real ((U : Set (Point 2)) ∪ W) = realVolume U + realVolume W at add
  rw [show realVolume U=realVolume K from translate_volume ..,
    show realVolume W=realVolume L from translate_volume ..] at add
  rw [add] at bound
  rw [planar_polarization]
  exact div_nonneg (by linarith only [show realVolume K+realVolume L ≤ realVolume (K+L) from bound]) (by norm_num)

end AFEquality
