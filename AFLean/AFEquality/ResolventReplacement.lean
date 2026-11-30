import AFEquality.ResolventStep

noncomputable section
namespace AFEquality
variable {S V : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup V] [Module ℝ V]

/-- In a single smooth reference replacement, solve on the smooth subspace S
and take absolute values in the larger form domain V. The same g serves every
translation l. Pairing, the absolute-value identities and the pointwise
Bochner inequality are geometric inputs. The four decomposition estimates
and the output constants are consequences. -/
theorem resolventReplacement (i : S →ₗ[ℝ] V) (q q' : Form V) (m : Form S)
    (A : S →ₗ[ℝ] S) (absolute : V → V) (R f : S) (B U : V) (C : ℝ) (hC : 1 ≤ C)
    (sym : ∀ x y, q x y = q y x) (sym' : ∀ x y, q' x y = q' y x)
    (msym : ∀ x y, m x y = m y x) (nn : ∀ x, 0 ≤ m x x)
    (pair : ∀ x y, q (i x) (i y) = m x (A y)) (top : A R = R)
    (solve : Function.Surjective (fun x : S => (2:ℝ) • x - A x))
    (hR : 1 ≤ q (i R) (i R)) (hR' : 1 ≤ q' (i R) (i R))
    (hB' : 1 ≤ q' B B) (hU' : 1 ≤ q' U U)
    (pr : ∀ x, q x (i R) = 0 → q x x ≤ 0)
    (pr' : ∀ x, q' x (i R) = 0 → q' x x ≤ 0)
    (pb' : ∀ x, q' x B = 0 → q' x x ≤ 0)
    (testB : energySq q (i R) B ≤ C^2) (testR : energySq q' B (i R) ≤ C^2)
    (axis : 1+2*energySq q' (i R) U/q' U U ≤ C^2)
    (bochner : ∀ g, q (i g) (i g)-q' (i g) (i g) ≤ m (A g) (A g))
    (swap : ∀ x, q' x (i R) = q x B)
    (absDiag : ∀ x, q (absolute x) (absolute x) = q x x)
    (absPair : ∀ e, (q (absolute (i e)) (i R))^2 ≤ m e e*q (i R) (i R))
    (L : Set V) (zeroFit : 0 ∈ L)
    (absFit : ∀ g l, l ∈ L → q' (absolute (i g-l)) (absolute (i g-l)) = q' (i g) (i g))
    (positive : ∀ x, 0 ≤ q' (absolute x) B)
    (triangle : ∀ x y, q (absolute (x+y)) B ≤ q (absolute x) B + q (absolute y) B) :
    let d := Real.sqrt (energySq q (i R) (i f))
    ∃ g : S, Real.sqrt (energySq q' U (i g)) ≤ (2*C*(C+1))*d ∧
      ∀ l ∈ L, q (absolute (i f-l)) B ≤ 4*C*(q' (absolute (i g-l)) B+d) := by
  let d := Real.sqrt (energySq q (i R) (i f))
  have rp : 0 < q (i R) (i R) := lt_of_lt_of_le zero_lt_one hR
  have ds : d^2 = energySq q (i R) (i f) := Real.sq_sqrt (energySq_nonneg q sym _ _ rp pr)
  obtain ⟨g,og,ag,gg,em,eq⟩ := resolvent_decomposition (q.compl₁₂ i i) m A R f
    (fun x y => sym (i x) (i y)) msym nn pair top rp (fun x => pr (i x)) solve
  let e := f-g
  change q (i g) (i R) = 0 at og
  change m (A g) (A g) ≤ energySq q (i R) (i f) at ag
  change -energySq q (i R) (i f) ≤ q (i g) (i g) at gg
  change m e e ≤ energySq q (i R) (i f) at em
  change |q (i e) (i e)| ≤ energySq q (i R) (i f) at eq
  have step (p : V) (j mass : ℝ) (hj : 0 ≤ j) (hp : q' p p = q' (i g) (i g))
      (hb : q' p B = j) (tri : mass ≤ q (absolute (i e)) B + q' p (i R)) :=
    oneReplacement q q' sym sym' (i R) B U (i g) p (absolute (i e)) C d mass j hC
      (Real.sqrt_nonneg _) hj hR hR' hB' hU' pr pr' pb' testB testR axis og (ds.symm ▸ gg)
      ((bochner g).trans (ag.trans_eq ds.symm)) (swap _) hp hb
      (by rw [absDiag,ds]; exact (abs_le.mp eq).1)
      ((absPair e).trans (mul_le_mul_of_nonneg_right (em.trans_eq ds.symm) rp.le)) tri
  have forward := (step (absolute (i g-0)) _ _ (positive _) (absFit g 0 zeroFit) rfl le_rfl).1
  refine ⟨g,forward,?_⟩
  intro l hl
  let p := absolute (i g-l)
  have tri : q (absolute (i f-l)) B ≤ q (absolute (i e)) B + q' p (i R) := by
    rw [swap,show i f-l = i e+(i g-l) by simp [e]]
    exact triangle _ _
  exact (step p _ _ (positive _) (absFit g l hl) rfl tri).2.1

end AFEquality
