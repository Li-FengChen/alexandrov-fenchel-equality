import AFEquality.AreaExistence

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AFEquality

/-- Uniform support-function control in the coordinate sup norm used by Body. -/
theorem support_dist_bound {n : ℕ} (K L : Body n) (u : Dir n) :
    |supportFn K u - supportFn L u| ≤ (n:ℝ)*dist K L := by
  have bound (A B : Body n) : supportFn A u - supportFn B u ≤ (n:ℝ)*dist A B := by
    obtain ⟨x,hx,hm⟩ := A.isCompact.exists_isMaxOn A.nonempty (dot_continuous u.val).continuousOn
    obtain ⟨y,hy,hd⟩ := exists_close_point A B hx
    have hS : supportFn A u ≤ dot u.val x :=
      csSup_le (A.nonempty.image _) (fun _ ⟨z,hz,e⟩ => e ▸ hm hz)
    have hxy := (le_abs_self _).trans (dot_sub_bound x y u)
    have hswap : dot u.val x = dot x u.val := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hswap] at hS
    rw [dist_eq_norm] at hd
    calc
      _ ≤ dot x u.val - dot y u.val := sub_le_sub hS (point_le_support B y hy u)
      _ ≤ _ := hxy.trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
  exact abs_le.mpr ⟨by linarith only [show supportFn L u-supportFn K u ≤ n*dist K L by
                                         simpa only [dist_comm L K] using bound L K],bound K L⟩

/-- Construct the actual weak-and-uniform approximation data for support-function
differences. Only ordinary Hausdorff convergence of the bodies is requested. -/
def WeakData.of_hausdorff_bodies {m : ℕ} {B Z K L : Body (m+2)} (hB : isUnitBall B)
    {C : Fin m → Body (m+2)} {μ : Measure (Dir (m+2))} (hr : representsArea C Z μ)
    (Cj : ℕ → Fin m → Body (m+2)) (Zj Kj Lj : ℕ → Body (m+2))
    (μj : ℕ → Measure (Dir (m+2))) (rep : ∀ j, representsArea (Cj j) (Zj j) (μj j))
    (hC : ∀ i, Tendsto (fun j => Cj j i) atTop (𝓝 (C i)))
    (hZ : Tendsto Zj atTop (𝓝 Z)) (hK : Tendsto Kj atTop (𝓝 K))
    (hL : Tendsto Lj atTop (𝓝 L)) (a : ℝ) :
    WeakData μ (fun u => supportFn K u-a*supportFn L u) where
  ν := μj
  finite j := (rep j).1
  g j u := supportFn (Kj j) u-a*supportFn (Lj j) u
  continuous_g j := (supportFn_continuous _).sub (continuous_const.mul (supportFn_continuous _))
  δ j := ((m+2:ℕ):ℝ)*dist (Kj j) K + |a| *(((m+2:ℕ):ℝ)*dist (Lj j) L)
  nonneg j := by positivity
  tends := by
    have hk := hK.dist (tendsto_const_nhds (x := K))
    have hl := hL.dist (tendsto_const_nhds (x := L))
    simpa using ((tendsto_const_nhds (x := ((m+2:ℕ):ℝ))).mul hk).add
      ((tendsto_const_nhds (x := |a|)).mul ((tendsto_const_nhds (x := ((m+2:ℕ):ℝ))).mul hl))
  close j u := by
    rw [show supportFn (Kj j) u-a*supportFn (Lj j) u-(supportFn K u-a*supportFn L u) =
      (supportFn (Kj j) u-supportFn K u)-a*(supportFn (Lj j) u-supportFn L u) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (support_dist_bound _ _ _) (mul_le_mul_of_nonneg_left
      (support_dist_bound _ _ _) (abs_nonneg a))
  weak := mixedArea_weak_of_hausdorff hB hr Cj Zj μj rep hC hZ

end AFEquality
