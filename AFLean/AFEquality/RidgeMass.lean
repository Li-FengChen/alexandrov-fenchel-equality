import AFEquality.RidgeSupport

open Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace AFEquality
open supportDifferences

theorem FiniteHull.exposed {n : ℕ} {A : Body n} (finite : FiniteHull A) (u : Dir n) :
    FiniteHull (exposedFaceBody u A) := by
  let F := exposedFaceBody u A
  obtain ⟨S,fin,desc⟩ := finite
  have exposed : IsExposed ℝ (A : Set (Point n)) (F : Set (Point n)) := by
    intro _
    let f : Point n →L[ℝ] ℝ := (normalLinear u.val).toContinuousLinearMap
    refine ⟨f,?_⟩
    ext x
    change x ∈ exposedFaceBody u A ↔ x ∈ A ∧ ∀ y ∈ A, f y ≤ f x
    rw [mem_exposedFaceBody]
    have val (p) : f p=dot u.val p := normalLinear_apply ..
    obtain ⟨p,hp⟩ := F.nonempty
    have hp' := (mem_exposedFaceBody u A p).mp hp
    have upper (y) (hy : y ∈ A) : dot u.val y ≤ supportFn A u := by
      exact le_csSup (A.isCompact.bddAbove_image (dot_continuous u.val).continuousOn) ⟨y,hy,rfl⟩
    constructor
    · rintro ⟨hx,hit⟩; exact ⟨hx,fun y hy => by rw [val,val,hit]; exact upper y hy⟩
    · rintro ⟨hx,maximal⟩
      exact ⟨hx,(upper x hx).antisymm (hp'.2 ▸ (show dot u.val p ≤ dot u.val x from by simpa only [val] using maximal p hp'.1))⟩
  let T := (F : Set (Point n)).extremePoints ℝ
  have small : T ⊆ S := by
    apply Set.Subset.trans exposed.isExtreme.extremePoints_subset_extremePoints
    rw [desc]; exact extremePoints_convexHull_subset
  have ft := fin.subset small
  refine ⟨T,ft,?_⟩
  exact (closure_convexHull_extremePoints F.isCompact F.convex).symm.trans ft.isCompact_convexHull.isClosed.closure_eq

theorem FiniteHull.chart {n l : ℕ} {A : Body n} (finite : FiniteHull A) (P : Point n →L[ℝ] Point l) :
    FiniteHull (chartBody P A) := by
  obtain ⟨S,fin,desc⟩ := finite
  refine ⟨P '' S,fin.image _,?_⟩
  change P '' (A : Set (Point n))=_
  rw [desc]; exact P.toLinearMap.image_convexHull S

namespace FanBochnerFour

private theorem full_volume {n : ℕ} (A : Body n) (full : (interior (A : Set (Point n))).Nonempty) :
    0 < realVolume A := by
  apply ENNReal.toReal_pos _ A.isCompact.measure_ne_top
  exact (lt_of_lt_of_le (isOpen_interior.measure_pos volume full) (measure_mono interior_subset)).ne'

theorem positive_facet_mass (u : Dir 4) (R : Body 4) (H : Fin 1 → Body 4)
    (hR : (interior (face u R : Set (Point 3))).Nonempty)
    (hH : (interior (face u (H 0) : Set (Point 3))).Nonempty) : 0 < axisMass u R H := by
  let G := fun t => face u (H t)
  let T := face u (H 0)
  have rows : G=(fun _ : Fin 1 => T) := by funext i; exact Subsingleton.elim i 0 ▸ rfl
  have diag : mixedQ G T T=realVolume T := by
    rw [rows]
    exact (SpatialCubic.trilinear_body T T T).symm.trans (SpatialCubic.diagonal T)
  change 0 < mixedQ G (face u R) (face u R)
  apply lt_of_le_of_ne (areaFamily.nonneg_body G (spatial_area_unconditional G) ..)
  intro zero
  have kill := areaFamily.zero_of_full_axis G (spatial_area_unconditional G) (face u R) hR zero.symm (ofBody T) (ofBody T)
  rw [areaFamily.form_body_body,diag] at kill
  exact (full_volume _ hH).ne' kill

def ridgeFace (u : Dir 4) (z : Dir 3) (A : Body 4) : Body 2 :=
  chartBody (euclideanFacetFrame z).projection (exposedFaceBody z (face u A))

/-- Two genuine two-dimensional ridge faces give a strictly positive atom of
the mixed area measure of the corresponding three-dimensional facets. -/
theorem positive_ridge_atom (u : Dir 4) (z : Dir 3) (R : Body 4) (H : Fin 1 → Body 4)
    (fr : FiniteHull R) (fh : FiniteHull (H 0))
    (rfull : (interior (ridgeFace u z R : Set (Point 2))).Nonempty)
    (hfull : (interior (ridgeFace u z (H 0) : Set (Point 2))).Nonempty) :
    0 < (facetMeasure u R H).real {z} := by
  let B := face u R
  let C := face u (H 0)
  let refs := Fin.cons (α := fun _ : Fin 1 => Body 3) C (Fin.elim0 : Fin 0 → Body 3)
  have rows : (fun t => face u (H t))=refs := by
    funext i; fin_cases i; rfl
  have atom := polytope_mixed_face_atom spatial_area_unconditional (Fin.elim0 : Fin 0 → Body 3)
    B C (fun i => Fin.elim0 i) ((fr.exposed u).chart _) ((fh.exposed u).chart _) z
  let G := fun j : Fin 0 => chartBody (euclideanFacetFrame z).projection
    (exposedFaceBody z ((Fin.elim0 : Fin 0 → Body 3) j))
  let A₁ := ridgeFace u z R
  let A₂ := ridgeFace u z (H 0)
  change (spatial_area_unconditional refs B).choose.real {z}=mixedQ G A₁ A₂ at atom
  change 0 < (spatial_area_unconditional (fun t => face u (H t)) B).choose.real {z}
  rw [rows,atom]
  have af := PlanarSlices.ordinary_planar_AF G A₁ A₂
  rw [PlanarSlices.planar_self,PlanarSlices.planar_self] at af
  have pos := mul_pos (full_volume _ rfull) (full_volume _ hfull)
  apply lt_of_le_of_ne (planar_mixed_nonnegative G A₁ A₂)
  intro zero
  rw [←zero,zero_pow (by decide : 2≠0)] at af
  exact (not_le_of_gt pos) af

theorem support_of_positive_atom {n : ℕ} (μ : Measure (Dir n)) (z : Dir n)
    (pos : 0 < μ.real {z}) : z ∈ measureSupport μ := by
  intro U _ mem zero
  have killed := measure_mono_null (singleton_subset_iff.mpr mem) zero
  simp [Measure.real,killed] at pos

end FanBochnerFour
end AFEquality
