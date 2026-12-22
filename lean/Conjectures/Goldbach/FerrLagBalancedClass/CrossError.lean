import Conjectures.Goldbach.FerrLagBalancedClass.CrossAux
import Conjectures.Goldbach.FerrLagBalancedClass.CrossBase
import Conjectures.Goldbach.FerrLagBalancedClass.ParityEnergy

/- Adapted from Goldbach Proofs, RedTeamBLinnikFiveShortFirstMoment.ContractError
   (Apache 2.0). The endpoint densities and the three interior laws
   may differ, so their means must be kept separate. -/
noncomputable section
open Classical Finset Five.Contract
open scoped BigOperators
namespace LagBalanced.Cross

variable {X ι A B J : Type} [Fintype X] [Fintype B]
  {Z : X → ℝ} {GB : Tri B → Prop}

def cell (Z : X → ℝ) (GB : Tri B → Prop)
    (g : X → Tri B → J → ℝ) (j : J) : ℝ :=
  𝔼 x, Z x * row Z GB g j x

theorem cell_nonneg (hZ : ∀ x, 0 ≤ Z x) (GB : Tri B → Prop)
    (g : X → Tri B → J → ℝ) (j : J) : 0 ≤ cell Z GB g j :=
  expect_nonneg fun _ _ => mul_nonneg (hZ _) (row_nonneg ..)

private theorem cell_sum [Nonempty B] (hZ : ∀ x, 0 ≤ Z x) (hm : (𝔼 x, Z x) = 1)
    {S : Finset J} {g : X → Tri B → J → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ x r, ok Z GB x r → (∑ j ∈ S, g x r j ^ 2) ≤ C) :
    (∑ j ∈ S, cell Z GB g j) ≤ C := by
  unfold cell row
  rw [← expect_sum_comm]
  calc
    _ ≤ 𝔼 x, Z x * C := by
      apply expect_le_expect
      intro x _
      rw [← mul_sum, ← expect_sum_comm]
      apply mul_le_mul_of_nonneg_left _ (hZ _)
      apply expect_le univ_nonempty
      intro r _
      by_cases h : ok Z GB x r
      · simpa only [clip, ite_eq_left h] using hg x r h
      · simpa [clip, h]
    _ = C := by rw [← expect_mul, hm, one_mul]


def side (Z : X → ℝ) (GB : Tri B → Prop)
    (g : X → Tri B → J → ℝ) (j : J) : ℝ := Real.sqrt (cell Z GB g j)

def mid (z : ι → A → B → J → ℝ) [Fintype A] [Fintype ι] (j : J) :=
  Real.sqrt (level z j)

theorem side_bound [Nonempty B] (hZ : ∀ x, 0 ≤ Z x) (hm : (𝔼 x, Z x) = 1)
    {S : Finset J} {g : X → Tri B → J → ℝ} {u v : J → ℝ}
    (hg : Energy Z GB S (fun j => (u j^2 + v j^2)/2) g) :
    small S u v (side Z GB g) := by
  have he (j : J) : side Z GB g j ^ 2 = cell Z GB g j :=
    Real.sq_sqrt (cell_nonneg hZ GB g j)
  unfold small
  simp_rw [he]
  exact ⟨cell_sum hZ hm (by norm_num) (fun x r h => (hg x r h).1),
    cell_sum hZ hm (by norm_num) (fun x r h => (hg x r h).2)⟩

variable [Fintype ι] [Fintype A]

theorem mid_sq (z : ι → A → B → J → ℝ) (j : J) :
    mid z j ^ 2 = level z j := by
  exact Real.sq_sqrt (expect_nonneg fun a _ => col_nonneg z j a)

theorem mid_bound [Nonempty ι] [Nonempty A] [Nonempty B]
    (S : Finset J) (z : ι → A → B → J → ℝ)
    (hz : ∀ a s r j, j ∈ S → z a s r j ≤ 1) (hz0 : ∀ a s r j, j ∈ S → 0 ≤ z a s r j) :
    ∀ j ∈ S, 0 ≤ mid z j ∧ mid z j ≤ 1 := by
  intro j hj
  refine ⟨Real.sqrt_nonneg _,le_of_sq_le_sq ?_ (by norm_num)⟩
  rw [mid_sq,one_pow]
  exact expect_le univ_nonempty fun a _ => expect_le univ_nonempty fun s _ =>
    expect_le univ_nonempty fun r _ => by
      simpa only [one_pow] using pow_le_pow_left₀ (hz0 a s r j hj) (hz a s r j hj) 2

variable [AddCommGroup X] {GA : Tri A → Prop} {W : X → ℝ}

private theorem frequency (n : X) (v u w : ι → X) (hZ : ∀ x, 0 ≤ Z x) (hW : ∀ x, 0 ≤ W x)
    (z y₁ y₂ : ι → A → B → J → ℝ) (g : X → Tri B → J → ℝ)
    (g' : X → Tri A → J → ℝ) (j : J) :
    (𝔼 t, 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 s, 𝔼 r, wgt Z W v u w n GA GB t a b c s r *
      (g (t - v a) r j * g' (n - t - u b - w c) s j * parts z y₁ y₂ a b c s r j)) ≤
      mid z j * mid y₁ j * mid y₂ j * side Z GB g j * side W GA g' j := by
  refine le_trans ?_ (cross_base hZ hW (row_nonneg Z GB g j) (row_nonneg W GA g' j)
    (col_nonneg z j) (col_nonneg y₁ j) (col_nonneg y₂ j) v u w n)
  exact expect_le_expect fun t _ => expect_le_expect fun a _ =>
    expect_le_expect fun b _ => expect_le_expect fun c _ =>
      aux_cross v u w n hZ hW GA GB z y₁ y₂ g g' j t a b c

theorem weighted_sum (n : X) (v u w : ι → X) (hZ : ∀ x, 0 ≤ Z x) (hW : ∀ x, 0 ≤ W x)
    (S : Finset J) (z y₁ y₂ : ι → A → B → J → ℝ) (g : X → Tri B → J → ℝ)
    (g' : X → Tri A → J → ℝ) :
    (𝔼 t, 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 s, 𝔼 r, wgt Z W v u w n GA GB t a b c s r *
      ∑ j ∈ S, g (t - v a) r j * g' (n - t - u b - w c) s j * parts z y₁ y₂ a b c s r j) ≤
      ∑ j ∈ S, mid z j * mid y₁ j * mid y₂ j * side Z GB g j * side W GA g' j := by
  simp_rw [mul_sum, expect_sum_comm]
  exact sum_le_sum fun j _ => frequency n v u w hZ hW z y₁ y₂ g g' j

end LagBalanced.Cross
