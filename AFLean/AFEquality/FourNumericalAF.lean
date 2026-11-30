import AFEquality.RegularRidges

open Set Filter
open scoped Topology BigOperators Pointwise
noncomputable section
namespace AFEquality.FanBochnerFour

private theorem carrier_finite {d : ℕ} {u : Fin d → Dir 4} {k : Fin d → ℝ}
    (V : HalfspaceVertexData u k) {X : Body 4} (good : bodyOnFan u V.vertex k X) : FiniteHull X := by
  obtain ⟨p,_,rfl,_,_⟩ := good
  exact ⟨range p,finite_range _,rfl⟩

private theorem thick_ridge (u : Dir 4) (z : Dir 3) (X P : Body 4) {t : ℝ} (pt : 0<t)
    (full : (interior (ridgeFace u z P : Set (Point 2))).Nonempty) :
    (interior (ridgeFace u z (X+t • P) : Set (Point 2))).Nonempty := by
  have eq : ridgeFace u z (X+t • P)=ridgeFace u z X+t • ridgeFace u z P := by
    simp only [ridgeFace,face,face_add,face_scale _ _ pt,chart_add,chart_scale]
  rw [eq]
  let A := ridgeFace u z X
  let B := ridgeFace u z P
  obtain ⟨p,hp⟩ := A.nonempty
  obtain ⟨b,hb⟩ := full
  have inner : t • b ∈ interior (↑(t • B) : Set (Point 2)) := by
    change t • b ∈ interior (t • (B : Set (Point 2)))
    rw [interior_smul₀ pt.ne']; exact Set.smul_mem_smul_set hb
  let f (y : Point 2) := p+y
  have op : IsOpen (f '' interior (↑(t • B) : Set (Point 2))) :=
    (Homeomorph.addLeft p).isOpenMap _ isOpen_interior
  have sub : f '' interior (↑(t • B) : Set (Point 2)) ⊆ (A+t • B : Set (Point 2)) := by
    rintro _ ⟨y,hy,rfl⟩; exact ⟨p,hp,y,interior_subset hy,rfl⟩
  exact ⟨_,interior_maximal sub op ⟨_,inner,rfl⟩⟩

private theorem thick_AF {d : ℕ} (u : Fin d → Dir 4) (k : Fin d → ℝ)
    (V : HalfspaceVertexData u k) (pk : ∀ i, 0 < k i)
    (oneFace : ∀ i, ∃ p : Point 4, dot (u i).val p=k i ∧ ∀ l, l≠i → dot (u l).val p<k l)
    (R D X Y : Body 4) (center : (0 : Point 4) ∈ R)
    (gR : bodyOnFan u V.vertex k R) (gD : bodyOnFan u V.vertex k D)
    (gX : bodyOnFan u V.vertex k X) (gY : bodyOnFan u V.vertex k Y)
    (t : ℝ) (pt : 0<t) :
    let P := fanVertexHull V.vertex
    let G : Fin 2 → Body 4 := ![R+t • P,D+t • P]
    mixedQ G X X*mixedQ G Y Y ≤ (mixedQ G X Y)^2 := by
  intro P G
  let A := R+t • P
  let C := D+t • P
  let H : Fin 1 → Body 4 := fun _ => C
  have newFan (Z : Body 4) (gz : bodyOnFan u V.vertex k Z) : bodyOnFan u V.vertex k (Z+t • P) :=
    (thickened_reference_on_fan V gz pt).1
  have pf (l) (Z : Body 4) : (interior (face (u l) (Z+t • P) : Set (Point 3))).Nonempty := by
    let F := euclideanFacetFrame (u l)
    exact thickened_facet_interior V l F.projection F.lift F.rightInv F.tangent (oneFace l) Z pt
  have refs : G=Fin.cons A H := by funext i; fin_cases i <;> rfl
  rw [refs]
  apply ordinary_of_ridge_support u k V A H (newFan R gR) (fun _ => newFan D gD) _ _ _ X Y gX gY
  · intro i
    have nonneg : 0 ≤ supportFn R (u i) := by simpa [dot] using point_le_support R 0 center (u i)
    change 0 < supportFn (R+t • fanVertexHull V.vertex) (u i)
    rw [support_add_body,support_scale_body _ _ pt.le,reference_fan_heights]
    exact add_pos_of_nonneg_of_pos nonneg (mul_pos pt (pk i))
  · intro i; exact positive_facet_mass _ A H (pf i R) (pf i D)
  · intro v i j _ hi hj z c pos eq
    have base := model_ridge_interior V v i j hi hj z c pos eq
    exact support_of_positive_atom _ _ (positive_ridge_atom _ _ A H
      (carrier_finite V (newFan R gR)) (carrier_finite V (newFan D gD))
      (thick_ridge _ _ R P pt base) (thick_ridge _ _ D P pt base))

private theorem centered_finite_AF (R D X Y : Body 4) (fr : FiniteHull R) (fd : FiniteHull D)
    (fx : FiniteHull X) (fy : FiniteHull Y) (origin : (0 : Point 4) ∈ R) :
    mixedQ (m := 2) ![R,D] X X*mixedQ ![R,D] Y Y ≤ (mixedQ ![R,D] X Y)^2 := by
  classical
  obtain ⟨_,simplex,inside,_,_⟩ := coordinate_simplex_in (n := 3) (U := univ) univ_mem
  let T := fanVertexHull simplex.vertex
  let S := R+D+X+Y
  obtain ⟨p,hp⟩ := S.nonempty
  let Q := pointBody (-p)
  let W := Q+S+T
  have fs : FiniteHull S := ((fr.add fd).add fx).add fy
  have ft : FiniteHull T := ⟨range simplex.vertex,finite_range _,rfl⟩
  have fw : FiniteHull W := ((finiteHull_point (-p)).add fs).add ft
  have sub : (T : Set (Point 4)) ⊆ W := by
    have inSum : (0 : Point 4) ∈ Q+S := ⟨-p,rfl,p,hp,neg_add_cancel p⟩
    exact fun z hz => ⟨0,inSum,z,hz,zero_add z⟩
  obtain ⟨d,u,desc,positive,facets⟩ := irredundant_finite_hull W fw (interior_mono sub inside)
  obtain ⟨k,_,V,pk,oneFace,summand⟩ := common_fan_for_summands W u desc positive facets (U := univ) univ_mem
  let P := fanVertexHull V.vertex
  have p0 : (0 : Point 4) ∈ P := by
    change (0 : Point 4) ∈ (fanVertexHull V.vertex : Set (Point 4))
    rw [V.description]; intro i; simpa [dot] using (pk i).le
  have gR := summand R (D+X+Y+Q+T) (by simp only [W,S,add_assoc,add_comm,add_left_comm])
  have gD := summand D (R+X+Y+Q+T) (by simp only [W,S,add_assoc,add_comm,add_left_comm])
  have gX := summand X (R+D+Y+Q+T) (by simp only [W,S,add_assoc,add_comm,add_left_comm])
  have gY := summand Y (R+D+X+Q+T) (by simp only [W,S,add_assoc,add_comm,add_left_comm])
  let G (t : ℝ) : Fin 2 → Body 4 := ![R+t • P,D+t • P]
  have clim : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 (![R,D] : Fin 2 → Body 4)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact (thicken_limit R P p0).mono_left nhdsWithin_le_nhds
    · exact (thicken_limit D P p0).mono_left nhdsWithin_le_nhds
  have lim (K L : Body 4) : Tendsto (fun t => mixedQ (G t) K L) (𝓝[>] (0:ℝ)) (𝓝 (mixedQ (m := 2) ![R,D] K L)) := by
    let f (Z : Fin 2 → Body 4) := mixedQ Z K L
    have cont : Continuous f := mixedQ_continuous (fun i => continuous_apply i) continuous_const continuous_const
    exact (cont.tendsto _).comp clim
  apply le_of_tendsto_of_tendsto ((lim X X).mul (lim Y Y)) ((lim X Y).pow 2)
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
  exact thick_AF u k V pk oneFace R D X Y origin gR gD gX gY t ht

theorem finite_AF (G : Fin 2 → Body 4) (X Y : Body 4) (fg : ∀ i, FiniteHull (G i))
    (fx : FiniteHull X) (fy : FiniteHull Y) :
    mixedQ G X X*mixedQ G Y Y ≤ (mixedQ G X Y)^2 := by
  let R := G 0
  let D := G 1
  obtain ⟨p,hp⟩ := R.nonempty
  let R' := pointBody (-p)+R
  let D' := pointBody (0 : Point 4)+D
  have center : (0 : Point 4) ∈ R' := ⟨-p,rfl,p,hp,neg_add_cancel p⟩
  have h := centered_finite_AF R' D' X Y ((finiteHull_point (-p)).add (fg 0))
    ((finiteHull_point 0).add (fg 1)) fx fy center
  have rows : G=![R,D] := by funext i; fin_cases i <;> rfl
  rw [rows]
  simpa only [R',D',mixedQ_translate_refs4] using h

theorem four_ordinary_AF (G : Fin 2 → Body 4) : OrdinaryAF G :=
  ordinaryAF_of_finite_hulls finite_AF G

end AFEquality.FanBochnerFour
