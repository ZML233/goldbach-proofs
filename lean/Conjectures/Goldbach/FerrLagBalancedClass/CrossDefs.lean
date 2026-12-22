import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ContractEdge

/- Adapted from Goldbach Proofs, RedTeamBLinnikFiveShortFirstMoment.ContractDefs and ContractMeans
   (Apache 2.0). The endpoint densities and the three interior laws
   may differ, so their means must be kept separate. -/
noncomputable section
open Classical Finset Five.Contract
open scoped BigOperators
namespace LagBalanced.Cross

variable {X ι A B J : Type} [AddCommGroup X] [Fintype ι]
  [Fintype A] [Fintype B]
def twoRight (W : X → ℝ) (u w : ι → X) (t : X) := 𝔼 b, 𝔼 c, W (t - u b - w c)
def wgt (Z W : X → ℝ) (v u w : ι → X) (n : X) (GA : Tri A → Prop) (GB : Tri B → Prop)
    (t : X) (a b c : ι) (s : Tri A) (r : Tri B) : ℝ :=
  let x := t - v a
  let y := n - t - u b - w c
  if ok Z GB x r ∧ ok W GA y s then
    Z x * W y / Real.sqrt (d2 Z v t * twoRight W u w (n-t))
  else 0
def parts (z y₁ y₂ : ι → A → B → J → ℝ) (a b c : ι) (s : Tri A) (r : Tri B) (j : J) :=
  z a s.1 r.1 j * y₁ b s.2.1 r.2.1 j * y₂ c s.2.2 r.2.2 j
variable {Z W : X → ℝ} {v u w : ι → X} {n : X} {GA : Tri A → Prop} {GB : Tri B → Prop}
omit [Fintype A] [Fintype B] in
theorem wgt_nonneg (hZ : ∀ x, 0 ≤ Z x) (hW : ∀ x, 0 ≤ W x) (t : X) (a b c : ι) (s : Tri A) (r : Tri B) :
    0 ≤ wgt Z W v u w n GA GB t a b c s r
  := by
  unfold wgt
  dsimp only
  split
  · exact div_nonneg (mul_nonneg (hZ _) (hW _)) (Real.sqrt_nonneg _)
  · exact le_rfl

omit [Fintype A] [Fintype B] in
theorem wgt_ok {t : X} {a b c : ι} {s : Tri A} {r : Tri B}
    (hw : wgt Z W v u w n GA GB t a b c s r ≠ 0) :
    ok Z GB (t - v a) r ∧ ok W GA (n - t - u b - w c) s
  := by
  by_contra h
  exact hw (ite_eq_right h)

section
variable [Fintype X]

theorem shift_pair (f : X → ℝ) (u w : ι → X) (p q : ι → ℝ) (n : X) :
    (𝔼 t, 𝔼 b, 𝔼 c, f (n-t-u b-w c) * (p b * q c)) =
      (𝔼 x, f x) * ((𝔼 a, p a) * (𝔼 a, q a)) := by
  rw [expect_comm]
  conv_lhs =>
    enter [2, b]
    rw [expect_comm]
  simp_rw [← expect_mul, mean_reflect, ← mul_expect, ← expect_mul]

variable [Nonempty ι]

theorem twoRight_mean (Z : X → ℝ) (u w : ι → X) (n : X) :
    (𝔼 t, twoRight Z u w (n-t)) = 𝔼 x, Z x := by
  simpa only [twoRight, mul_one, Fintype.expect_one] using shift_pair Z u w (fun _ => 1) (fun _ => 1) n

end
end LagBalanced.Cross
