import Conjectures.Goldbach.FerrLagBalancedClass.CrossDefs

/- Adapted from Goldbach Proofs, RedTeamBLinnikFiveShortFirstMoment.ContractBase
   (Apache 2.0). The endpoint densities and the three interior laws
   may differ, so their means must be kept separate. -/
noncomputable section
open Classical Finset Five.Contract
open scoped BigOperators
namespace LagBalanced.Cross

variable {A B : Type} [Fintype A] [Fintype B]

private theorem weighted_root {u f : A → ℝ}
    (hu : ∀ a, 0 ≤ u a) (hf : ∀ a, 0 ≤ f a) :
    (𝔼 a, u a * Real.sqrt (f a)) ≤
      Real.sqrt ((𝔼 a, u a) * (𝔼 a, u a * f a)) := by
  refine Eq.trans_le ?_ (avg_root hu (fun a => mul_nonneg (hu a) (hf a)))
  apply expect_congr rfl
  intro a _
  rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (hu a)]

private theorem split_root {u f : A → ℝ} {v g : B → ℝ}
    (hu : ∀ a, 0 ≤ u a) (hf : ∀ a, 0 ≤ f a)
    (hv : ∀ b, 0 ≤ v b) (hg : ∀ b, 0 ≤ g b) :
    (𝔼 a, 𝔼 b, u a * v b / Real.sqrt ((𝔼 i, u i) * (𝔼 i, v i)) *
      Real.sqrt (f a * g b)) ≤
      Real.sqrt ((𝔼 a, u a * f a) * (𝔼 b, v b * g b)) := by
  have hu' : 0 ≤ 𝔼 a, u a := expect_nonneg fun _ _ => hu _
  have hv' : 0 ≤ 𝔼 b, v b := expect_nonneg fun _ _ => hv _
  have hf' : 0 ≤ 𝔼 a, u a * f a :=
    expect_nonneg fun _ _ => mul_nonneg (hu _) (hf _)
  calc
    _ = ((𝔼 a, u a * Real.sqrt (f a)) * (𝔼 b, v b * Real.sqrt (g b))) /
        Real.sqrt ((𝔼 i, u i) * (𝔼 i, v i)) := by
      rw [Fintype.expect_mul_expect (fun a => u a * Real.sqrt (f a)) (fun b => v b * Real.sqrt (g b))]
      simp_rw [expect_div]
      apply expect_congr rfl
      intro a _
      apply expect_congr rfl
      intro b _
      rw [Real.sqrt_mul (hf a)]
      ring
    _ ≤ (Real.sqrt ((𝔼 a, u a) * (𝔼 a, u a * f a)) *
          Real.sqrt ((𝔼 b, v b) * (𝔼 b, v b * g b))) /
        Real.sqrt ((𝔼 i, u i) * (𝔼 i, v i)) := by
      exact div_le_div_of_nonneg_right (mul_le_mul (weighted_root hu hf)
        (weighted_root hv hg) (expect_nonneg fun _ _ =>
          mul_nonneg (hv _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [← Real.sqrt_mul (mul_nonneg hu' hf'), mul_mul_mul_comm,
        Real.sqrt_mul (mul_nonneg hu' hv')]
      by_cases h : Real.sqrt ((𝔼 a, u a) * (𝔼 b, v b)) = 0
      · rw [h, zero_mul, zero_div]
        exact Real.sqrt_nonneg _
      · rw [mul_div_cancel_left₀ _ h]

variable {X ι : Type} [AddCommGroup X] [Fintype ι]
  {Z W f g : X → ℝ} {h l m : ι → ℝ}

private theorem base_step (hZ : ∀ x, 0 ≤ Z x) (hW : ∀ x, 0 ≤ W x) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) (hh : ∀ a, 0 ≤ h a)
    (hl : ∀ a, 0 ≤ l a) (hm : ∀ a, 0 ≤ m a) (v u w : ι → X) (n t : X) :
    (𝔼 a, 𝔼 b, 𝔼 c, Z (t-v a) * W (n-t-u b-w c) /
        Real.sqrt (d2 Z v t * twoRight W u w (n-t)) *
        Real.sqrt ((f (t-v a) * h a) * (g (n-t-u b-w c) * (l b * m c)))) ≤
      Real.sqrt ((𝔼 a, (Z (t-v a) * f (t-v a)) * h a) *
        (𝔼 b, 𝔼 c, (W (n-t-u b-w c) * g (n-t-u b-w c)) * (l b * m c))) := by
  have hb := split_root (fun a => hZ (t-v a)) (fun a => mul_nonneg (hf (t-v a)) (hh a))
    (fun p : ι × ι => hW (n-t-u p.1-w p.2))
    (fun p : ι × ι => mul_nonneg (hg (n-t-u p.1-w p.2)) (mul_nonneg (hl p.1) (hm p.2)))
  simpa only [d2, twoRight, prod_mean, mul_assoc] using hb

variable [Fintype X]

theorem cross_base (hZ : ∀ x, 0 ≤ Z x) (hW : ∀ x, 0 ≤ W x) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) (hh : ∀ a, 0 ≤ h a)
    (hl : ∀ a, 0 ≤ l a) (hm : ∀ a, 0 ≤ m a) (v u w : ι → X) (n : X) :
    (𝔼 t, 𝔼 a, 𝔼 b, 𝔼 c, Z (t-v a) * W (n-t-u b-w c) /
        Real.sqrt (d2 Z v t * twoRight W u w (n-t)) *
        Real.sqrt ((f (t-v a) * h a) * (g (n-t-u b-w c) * (l b * m c)))) ≤
      Real.sqrt (𝔼 a, h a) * Real.sqrt (𝔼 a, l a) * Real.sqrt (𝔼 a, m a) *
        Real.sqrt (𝔼 x, Z x * f x) * Real.sqrt (𝔼 x, W x * g x) := by
  refine (expect_le_expect fun t _ => base_step hZ hW hf hg hh hl hm v u w n t).trans ?_
  have h₁ (t : X) : 0 ≤ 𝔼 a, (Z (t-v a) * f (t-v a)) * h a :=
    expect_nonneg fun _ _ => mul_nonneg (mul_nonneg (hZ _) (hf _)) (hh _)
  have h₂ (t : X) : 0 ≤ 𝔼 b, 𝔼 c, (W (n-t-u b-w c) * g (n-t-u b-w c)) * (l b * m c) :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (hW _) (hg _)) (mul_nonneg (hl _) (hm _))
  refine (avg_root h₁ h₂).trans ?_
  rw [left_shift (fun x => Z x * f x), shift_pair (fun x => W x * g x)]
  have hu : 0 ≤ 𝔼 x, Z x * f x := expect_nonneg fun _ _ => mul_nonneg (hZ _) (hf _)
  have hv : 0 ≤ 𝔼 x, W x * g x := expect_nonneg fun _ _ => mul_nonneg (hW _) (hg _)
  have ha : 0 ≤ 𝔼 a, h a := expect_nonneg fun _ _ => hh _
  have hb : 0 ≤ 𝔼 a, l a := expect_nonneg fun _ _ => hl _
  rw [Real.sqrt_mul (mul_nonneg hu ha), Real.sqrt_mul hu, Real.sqrt_mul hv, Real.sqrt_mul hb]
  exact le_of_eq (by ring)

end LagBalanced.Cross
