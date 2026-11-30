import AFEquality.FacetIteration
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
noncomputable section
namespace AFEquality

/-- Consecutive mixed-volume ratios are A=b₁/b₀, B=b₂/b₁ and C=b₃/b₂.
x=b₁ d², E and F are old and new energies scaled by the square roots
of their T-diagonals. The forward bound loses no body-dependent factor. -/
theorem intrinsic_replacement_bounds (A B C E F x J K : ℝ)
    (hB : 1 ≤ B) (hAB : B ≤ A) (hC : 1 ≤ C)
    (hE : 0 ≤ E) (hK : 0 ≤ K) (hx : 0 ≤ x)
    (change : x ≤ (4*B/C-1)*E^2)
    (forward : F^2 ≤ ((4*A/B-1)*(1+4/C-2/B))*x/A)
    (reverse : J ≤ Real.sqrt (3*(2*B/C-1)*x) +
      Real.sqrt ((2*A*(2*A-B))*K^2 + (2*A-B)*x)) :
    F ≤ 9*E ∧ J ≤ 8*A*E + 2*A*K := by
  have pB : 0 < B := by linarith
  have pA : 0 < A := by linarith
  have pC : 0 < C := by linarith
  have bc : B / C ≤ B := (div_le_iff₀ pC).mpr (by nlinarith only [mul_nonneg pB.le (sub_nonneg.mpr hC)])
  have cd : 4 / C ≤ 4 := (div_le_iff₀ pC).mpr (by linarith only [hC])
  have bd : 1 ≤ A/B := (le_div_iff₀ pB).mpr (by simpa using hAB)
  have first : 0 ≤ 4*A/B-1 := by linarith only [show 4*A/B=4*(A/B) by ring,bd]
  have second : 1+4/C-2/B ≤ 5 := by linarith only [cd,div_nonneg (by norm_num : (0:ℝ) ≤ 2) pB.le]
  have prod : (4*A/B-1)*(1+4/C-2/B) ≤ (4*A/B)*5 :=
    (mul_le_mul_of_nonneg_left second first).trans (by linarith)
  have xB : x ≤ (4*B)*E^2 := change.trans (mul_le_mul_of_nonneg_right
    (by linarith only [bc,show 4*B/C=4*(B/C) by ring]) (sq_nonneg E))
  have xA : x ≤ (4*A)*E^2 := xB.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg E))
  have e80 : F^2 ≤ 80*E^2 := by
    apply forward.trans
    apply (div_le_iff₀ pA).mpr
    calc
      _ ≤ (4*A/B*5)*x := mul_le_mul_of_nonneg_right prod hx
      _ ≤ (4*A/B*5)*(4*B*E^2) := mul_le_mul_of_nonneg_left xB (by positivity)
      _ = _ := by field_simp; ring
  have old : 3*(2*B/C-1)*x ≤ (5*A*E)^2 := by
    calc
      _ ≤ (6*A)*x := mul_le_mul_of_nonneg_right
        (by linarith only [bc,hAB,show 2*B/C=2*(B/C) by ring]) hx
      _ ≤ (6*A)*(4*A*E^2) := mul_le_mul_of_nonneg_left xA (by positivity)
      _ ≤ _ := by nlinarith only [sq_nonneg (A*E)]
  have remain : (2*A-B)*x ≤ (3*A*E)^2 := by
    calc
      _ ≤ (2*A)*x := mul_le_mul_of_nonneg_right (by linarith only [pB]) hx
      _ ≤ (2*A)*(4*A*E^2) := mul_le_mul_of_nonneg_left xA (by positivity)
      _ ≤ _ := by nlinarith only [sq_nonneg (A*E)]
  have coeff : 2*A*(2*A-B)*K^2 ≤ (2*A*K)^2 := by
    nlinarith only [mul_nonneg (mul_nonneg pA.le pB.le) (sq_nonneg K)]
  have fresh : (2*A*(2*A-B))*K^2 + (2*A-B)*x ≤ (2*A*K+3*A*E)^2 := by
    nlinarith only [coeff,remain,mul_nonneg (mul_nonneg pA.le hK) (mul_nonneg pA.le hE)]
  have root (z t : ℝ) (p : 0 ≤ t) (b : z ≤ t^2) : Real.sqrt z ≤ t :=
    (Real.sqrt_le_sqrt b).trans_eq (Real.sqrt_sq p)
  constructor
  · apply le_of_not_gt; intro bad
    nlinarith only [e80,sq_nonneg E,mul_pos (sub_pos.mpr bad) (show 0 < F+9*E by linarith)]
  · have rr := reverse.trans (add_le_add (root _ _ (by positivity) old) (root _ _ (by positivity) fresh))
    linarith

/-- Normalize the actual one-step energy and absolute-moment formulas using the
four raw mixed volumes. No prescaling of Lebesgue volume is needed. -/
theorem four_mass_replacement (b₀ b₁ b₂ b₃ e d y J K : ℝ)
    (p₀ : 0 < b₀) (h₁ : b₀ ≤ b₁) (h₂ : b₁ ≤ b₂) (h₃ : b₂ ≤ b₃)
    (af : b₀*b₂ ≤ b₁^2) (he : 0 ≤ e) (hd : 0 ≤ d) (hy : 0 ≤ y) (hK : 0 ≤ K)
    (change : d ≤ (1+2*(2*b₂^2/b₁-b₃)/b₃)*e)
    (forward : y ≤ (1+2*(2*b₁^2/b₂-b₀)/b₀)*((1+2*(2*b₂^2/b₃-b₁)/b₂)*d))
    (rev : J ≤ Real.sqrt (3*d*(2*b₂^2/b₃-b₁)) +
      Real.sqrt ((2*K^2/b₀+d)*(2*b₁^2/b₀-b₂))) :
    Real.sqrt (b₀*y) ≤ 9*Real.sqrt (b₁*e) ∧
    J ≤ 8*(b₁/b₀)*Real.sqrt (b₁*e)+2*(b₁/b₀)*K := by
  have p₁ := p₀.trans_le h₁
  have p₂ := p₁.trans_le h₂
  have p₃ := p₂.trans_le h₃
  let A := b₁/b₀
  let B := b₂/b₁
  let C := b₃/b₂
  have ab : B ≤ A := by
    apply (div_le_div_iff₀ p₁ p₀).mpr; nlinarith only [af]
  apply intrinsic_replacement_bounds A B C _ _ (b₁*d) J K
    ((one_le_div p₁).mpr h₂) ab ((one_le_div p₂).mpr h₃) (Real.sqrt_nonneg _) hK (mul_nonneg p₁.le hd)
  · rw [Real.sq_sqrt (mul_nonneg p₁.le he)]
    apply (mul_le_mul_of_nonneg_left change p₁.le).trans_eq
    dsimp only [B,C]; field_simp [p₁.ne',p₂.ne',p₃.ne']; ring
  · rw [Real.sq_sqrt (mul_nonneg p₀.le hy)]
    apply (mul_le_mul_of_nonneg_left forward p₀.le).trans_eq
    dsimp only [A,B,C]; field_simp [p₀.ne',p₁.ne',p₂.ne',p₃.ne']; ring
  · apply rev.trans_eq
    congr 2 <;> dsimp only [A,B,C] <;> field_simp [p₀.ne',p₁.ne',p₂.ne',p₃.ne'] <;> ring

/-- Weight all errors at stage i by the *terminal* mass divided by mass i.
Consecutive mass ratios then cancel, returning one translation through all
steps. No upper radius or bound on the number of facets is needed here. -/
theorem telescoping_facet_fit {X V : Type*} (m : ℕ) (b : ℕ → ℝ)
    (E : ℕ → X → ℝ) (J : ℕ → X → V → ℝ)
    (positive : ∀ i, 0 < b i) (nested : ∀ i < m, b (i+1) ≤ b i)
    (energyPos : ∀ i x, 0 ≤ E i x)
    (step : ∀ i < m, ∀ f, ∃ g, E (i+1) g ≤ 9*E i f ∧
      ∀ v, J i f v ≤ 8*(b i/b (i+1))*E i f + 2*(b i/b (i+1))*J (i+1) g v)
    (last : ∀ f, ∃ v, J m f v ≤ E m f) (f : X) :
    ∃ v, J 0 f v ≤ ((18:ℝ)^m+8*∑ k ∈ Finset.range m,(18:ℝ)^k)*(b 0/b m)*E 0 f := by
  let j (i : ℕ) (x : X) (v : V) := b m / b i * J i x v
  have mono : ∀ i ≤ m, b m ≤ b i := by
    intro i hi
    exact Nat.decreasingInduction (motive := fun k _ => b m ≤ b k)
      (fun k hk prev => prev.trans (nested k hk)) le_rfl hi
  have rev (i : ℕ) (hi : i < m) (x : X) : ∃ g, E (i+1) g ≤ 9*E i x ∧
      ∀ v, j i x v ≤ 8*E i x+2*j (i+1) g v := by
    obtain ⟨g,go,back⟩ := step i hi x
    refine ⟨g,go,?_⟩
    intro v
    have bnd := mul_le_mul_of_nonneg_left (back v) (div_nonneg (positive m).le (positive i).le)
    have frac : b m/b (i+1) ≤ 1 := (div_le_one (positive _)).mpr (mono _ (Nat.succ_le_of_lt hi))
    calc
      j i x v ≤ _ := bnd
      _ = 8*(b m/b (i+1))*E i x + 2*j (i+1) g v := by
        dsimp only [j]; field_simp [(positive i).ne',(positive (i+1)).ne']; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right frac (energyPos i x)]
  have term (x : X) : ∃ v, j m x v ≤ E m x := by
    obtain ⟨v,h⟩ := last x
    exact ⟨v,by simpa [j,(positive m).ne'] using h⟩
  obtain ⟨v,fit⟩ := facet_iteration_common_translation m E j 9 8 2 (by norm_num) (by norm_num)
    (by norm_num) rev term f
  refine ⟨v,?_⟩
  have s := mul_le_mul_of_nonneg_left fit (div_nonneg (positive 0).le (positive m).le)
  change (b 0/b m)*(b m/b 0*J 0 f v) ≤ _ at s
  norm_num at s
  have cancel : (b 0/b m)*(b m/b 0*J 0 f v)=J 0 f v := by
    field_simp [(positive 0).ne',(positive m).ne']; ring
  rw [cancel] at s
  exact s.trans_eq (by ring)

end AFEquality
