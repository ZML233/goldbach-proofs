import Conjectures.Goldbach.FerrLagBalancedClass.CrossError
import Conjectures.Goldbach.FerrLagBalancedClass.CrossMass

/- Adapted from Goldbach Proofs, RedTeamBLinnikFiveShortFirstMoment.ContractEdge
   (Apache 2.0). The endpoint densities and the three interior laws
   may differ, so their means must be kept separate. -/
noncomputable section
open Classical Finset Five.Contract
open scoped BigOperators
namespace LagBalanced.Cross

variable {X ι A B J : Type} [AddCommGroup X] [Fintype X] [Fintype ι] [Nonempty ι]
  [Fintype A] [Fintype B]
  {Z W : X → ℝ} {GA : Tri A → Prop} {GB : Tri B → Prop}

theorem cross_edge (n : X) (v u w : ι → X) (hZ : ∀ x, 0 ≤ Z x) (hW : ∀ x, 0 ≤ W x) (hm : (𝔼 x, Z x) = 1) (hm' : (𝔼 x, W x) = 1)
    (S : Finset J) (z y₁ y₂ : ι → A → B → J → ℝ)
    {g : X → Tri B → J → ℝ} {g' : X → Tri A → J → ℝ}
    (hscore : (∑ j ∈ S, mid z j * mid y₁ j * mid y₂ j * side Z GB g j * side W GA g' j) ≤ 0.944)
    (hhel : 0.9497 ≤ 𝔼 t, Real.sqrt (d2 Z v t * twoRight W u w (n-t)))
    (hA : 0.99999 ≤ prob GA) (hB : 0.99999 ≤ prob GB) :
    ∃ t a b c s r, ok Z GB (t - v a) r ∧ ok W GA (n - t - u b - w c) s ∧
      (∑ j ∈ S, g (t - v a) r j * g' (n - t - u b - w c) s j * parts z y₁ y₂ a b c s r j) ≤ 0.996
    := by
  have hmass := cross_mass hZ hW hm hm' hhel hA hB
  have herr := (weighted_sum n v u w hZ hW S z y₁ y₂ g g').trans hscore
  by_contra hn
  have hle : (𝔼 t, 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 s, 𝔼 r, wgt Z W v u w n GA GB t a b c s r) * 0.996 ≤
      0.944 := by
    refine le_trans ?_ herr
    simp only [expect_mul]
    refine expect_le_expect fun t _ => expect_le_expect fun a _ => expect_le_expect fun b _ =>
      expect_le_expect fun c _ => expect_le_expect fun s _ => expect_le_expect fun r _ => ?_
    by_cases hw : wgt Z W v u w n GA GB t a b c s r = 0
    · rw [hw, zero_mul, zero_mul]
    obtain ⟨hr, hs⟩ := wgt_ok hw
    exact mul_le_mul_of_nonneg_left
      (le_of_not_ge fun h => hn ⟨t, a, b, c, s, r, hr, hs, h⟩)
      (wgt_nonneg hZ hW t a b c s r)
  linarith only [hmass, hle]

end LagBalanced.Cross
