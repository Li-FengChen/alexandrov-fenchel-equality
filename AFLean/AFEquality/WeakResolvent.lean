import AFEquality.UniformReference
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

noncomputable section
namespace AFEquality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {S : Type*} [AddCommGroup S] [Module ℝ S]


/-- Differential product-rule cancellation in the ground-state identity.
Here dr and ds are the gradients of the positive reference r and u/r. -/
theorem ground_state_integrand {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Form V) (sym : ∀ x y, P x y = P y x) (r s : ℝ) (dr ds : V) :
    P (r • ds + s • dr) (r • ds + s • dr) -
      P (s^2 • dr + (2*r*s) • ds) dr = r^2 * P ds ds := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [sym dr ds]
  ring

/-- Lax–Milgram on the form domain gives the smooth shifted resolvent once
weak solutions with smooth data are regular. The norm comparison is only
for the fixed tuple. It does not enter the replacement constants. -/
theorem smooth_shift_surjective (i : S →ₗ[ℝ] H) (A : S →ₗ[ℝ] S)
    (m b : H →L[ℝ] H →L[ℝ] ℝ) (grad : H → ℝ) (k : ℝ) (hk : 0 < k)
    (normBound : ∀ u, k * ‖u‖^2 ≤ m u u + grad u)
    (ground : ∀ u, b u u = m u u + grad u)
    (rep : ∀ x y : S, b (i x) (i y) = m (i ((2:ℝ) • x - A x)) (i y))
    (faithful : ∀ x y : S, (∀ z : S, m (i x) (i z) = m (i y) (i z)) → x = y)
    (regular : ∀ (f : S) (u : H), (∀ w : H, b u w = m (i f) w) → u ∈ Set.range i) :
    Function.Surjective (fun x : S => (2:ℝ) • x - A x) := by
  have coercive : IsCoercive b := by
    refine ⟨k,hk,fun u => ?_⟩
    rw [ground, mul_assoc, ← sq]
    exact normBound u
  intro f
  let T := coercive.continuousLinearEquivOfBilin
  let z := (InnerProductSpace.toDual ℝ H).symm (m (i f))
  let u := T.symm z
  have weak (w : H) : b u w = m (i f) w := by
    rw [← coercive.continuousLinearEquivOfBilin_apply]
    change inner (𝕜 := ℝ) (T (T.symm z)) w = _
    rw [T.apply_symm_apply]
    exact InnerProductSpace.toDual_symm_apply
  obtain ⟨x,hx⟩ := regular f u weak
  refine ⟨x,faithful _ _ (fun y => ?_)⟩
  rw [← rep,hx,weak]

end AFEquality
