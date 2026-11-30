import AFEquality.SpatialAreaFromFour

open Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace AFEquality

private def level {n : ℕ} (w : Dir n) (K : Body n) := ∃ b : ℝ, ∀ x ∈ K, dot w.val x=b

private theorem level_add {n : ℕ} {w : Dir n} {K L : Body n}
    (k : level w K) (l : level w L) : level w (K+L) := by
  obtain ⟨a,ha⟩ := k
  obtain ⟨b,hb⟩ := l
  refine ⟨a+b,?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rw [←normalLinear_apply,map_add,normalLinear_apply,normalLinear_apply,ha x hx,hb y hy]

private theorem level_subsum {m n : ℕ} (w : Dir n) (H : Fin m → Body n)
    (levels : ∀ i, level w (H i)) (s : Finset (Fin m)) : level w (∑ i ∈ s,H i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun x hx => (show x=0 from hx) ▸ (by simp [dot])⟩
  | @insert i s fresh ih => rw [Finset.sum_insert fresh]; exact level_add (levels i) ih

theorem chart_subsum {m n k : ℕ} (P : Point n →L[ℝ] Point k) (H : Fin m → Body n)
    (s : Finset (Fin m)) : chartBody P (∑ i ∈ s, H i) = ∑ i ∈ s, chartBody P (H i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext x
    change (∃ y ∈ ({0}:Set (Point n)), P y=x) ↔ x ∈ ({0}:Set (Point k))
    simp [eq_comm]
  | @insert i s fresh ih => rw [Finset.sum_insert fresh,Finset.sum_insert fresh,chart_add,ih]

private theorem split_subsets {m : ℕ} (f : Finset (Fin (m+1)) → ℝ) :
    ∑ t ∈ Finset.univ.powerset, f t =
    ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
      (f (s.map (Fin.succEmb m)) + f (insert 0 (s.map (Fin.succEmb m)))) := by
  classical
  let e := Fin.succEmb m
  let V := (Finset.univ : Finset (Fin m))
  let U := V.map e
  have nz : (0 : Fin (m+1)) ∉ U := by simp [U,e]
  have u : Finset.univ=insert 0 U := by
    ext i
    refine Fin.cases (by simp) (fun j => ?_) i
    simp [U,e,V]
  have mapsets : U.powerset=V.powerset.map (Finset.mapEmbedding e).toEmbedding := by
    ext s
    simp only [Finset.mem_powerset,Finset.mem_map]
    change s ⊆ V.map e ↔ ∃ t ⊆ V, t.map e = s
    rw [Finset.subset_map_iff]
    constructor <;> rintro ⟨t,h,k⟩ <;> exact ⟨t,h,k.symm⟩
  rw [u,Finset.sum_powerset_insert nz,←Finset.sum_add_distrib,mapsets,Finset.sum_map]
  rfl

/-- Polarizing the Euclidean unit-prism identity lowers the ambient dimension
by one. The bodies may lie at distinct heights and may be lower dimensional. -/
theorem mixed_normal_prism {m : ℕ} (w : Dir (m+3)) (H : Fin m → Body (m+3)) (X Y : Body (m+3))
    (hH : ∀ i, ∃ b : ℝ, ∀ x ∈ H i, dot w.val x=b)
    (hX : ∃ b : ℝ, ∀ x ∈ X, dot w.val x=b) (hY : ∃ b : ℝ, ∀ x ∈ Y, dot w.val x=b) :
    ((m+3:ℕ):ℝ)*mixedQ (Fin.cons (normalSegment w.val) H) X Y =
    mixedQ (fun i => chartBody (euclideanFacetFrame w).projection (H i))
      (chartBody (euclideanFacetFrame w).projection X) (chartBody (euclideanFacetFrame w).projection Y) := by
  classical
  let I := normalSegment w.val
  let P := (euclideanFacetFrame w).projection
  let A := Fin.cons (α := fun _ : Fin (m+1) => Body (m+3)) I H
  let e := Fin.succEmb m
  let d {n : ℕ} (T K L : Body n) := realVolume (T+(K+L))-realVolume (T+K)-realVolume (T+L)+realVolume T
  have zero (T : Body (m+3)) (lt : level w T) : d T X Y=0 := by
    simp only [d,realVolume_zero_of_level (level_add lt (level_add hX hY)),
      realVolume_zero_of_level (level_add lt hX),realVolume_zero_of_level (level_add lt hY),
      realVolume_zero_of_level lt,sub_zero,add_zero]
  have prism (T : Body (m+3)) (lt : level w T) : realVolume (I+T)=realVolume (chartBody P T) := by
    obtain ⟨b,h⟩ := lt; exact normal_prism_volume w T b h
  have rise (T : Body (m+3)) (lt : level w T) :
      d (I+T) X Y=d (chartBody P T) (chartBody P X) (chartBody P Y) := by
    simp only [d,add_assoc,prism _ (level_add lt (level_add hX hY)),prism _ (level_add lt hX),
      prism _ (level_add lt hY),prism T lt,chart_add]
  let f (s : Finset (Fin (m+1))) := (-1:ℝ)^(m+1-s.card)*d (∑ j ∈ s,A j) X Y
  have term (s : Finset (Fin m)) :
      f (s.map e)+f (insert 0 (s.map e)) =
      (-1:ℝ)^(m-s.card)*d (∑ i ∈ s,chartBody P (H i)) (chartBody P X) (chartBody P Y) := by
    have nz : (0 : Fin (m+1)) ∉ s.map e := by simp [e]
    have eq : (∑ j ∈ s.map e,A j)=∑ j ∈ s,H j := by rw [Finset.sum_map]; rfl
    have lt := level_subsum w H hH s
    simp only [f,Finset.sum_insert nz,Finset.card_insert_of_not_mem nz,Finset.card_map,
      eq,show A 0=I from rfl,zero _ lt,mul_zero,zero_add,rise _ lt,chart_subsum,
      Nat.add_sub_add_right]
  have summ := (split_subsets f).trans (Finset.sum_congr rfl (fun s _ => term s))
  change ((m+3:ℕ):ℝ)*((∑ s ∈ Finset.univ.powerset, f s) / (m+3).factorial) =
    (∑ s ∈ Finset.univ.powerset, _)/ (m+2).factorial
  rw [summ,Nat.factorial_succ,Nat.cast_mul]
  field_simp
  dsimp only [d,P]
  ring

end AFEquality
