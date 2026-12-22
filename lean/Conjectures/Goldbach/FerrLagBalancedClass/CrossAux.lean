import Conjectures.Goldbach.FerrLagBalancedClass.CrossDefs

/- Adapted from Goldbach Proofs, RedTeamBLinnikFiveShortFirstMoment.ContractAux
   (Apache 2.0). The endpoint densities and the three interior laws
   may differ, so their means must be kept separate. -/
noncomputable section
open Classical Finset Five.Contract
open scoped BigOperators
namespace LagBalanced.Cross

variable {A B X ι J : Type} [Fintype A] [Fintype B]

private theorem pair_cs (f g : A → B → ℝ) :
    (𝔼 s, 𝔼 r, f s r * g s r) ≤
      Real.sqrt ((𝔼 s, 𝔼 r, f s r ^ 2) * (𝔼 s, 𝔼 r, g s r ^ 2)) := by
  apply Real.le_sqrt_of_sq_le
  simpa only [prod_mean] using
    expect_mul_sq_le_sq_mul_sq univ (fun p : A × B => f p.1 p.2)
      (fun p : A × B => g p.1 p.2)

theorem parts_sq (z y₁ y₂ : ι → A → B → J → ℝ) (j : J) (a b c : ι) :
    (𝔼 s, 𝔼 r, parts z y₁ y₂ a b c s r j ^ 2) =
      col z j a * col y₁ j b * col y₂ j c := by
  simp_rw [parts, mul_pow]
  calc
    _ = 𝔼 s : Tri A, (𝔼 r, z a s.1 r j ^ 2) *
        (𝔼 r, y₁ b s.2.1 r j ^ 2) * (𝔼 r, y₂ c s.2.2 r j ^ 2) := by
      apply expect_congr rfl
      intro s _
      exact tri_product (fun r => z a s.1 r j ^ 2) (fun r => y₁ b s.2.1 r j ^ 2)
        (fun r => y₂ c s.2.2 r j ^ 2)
    _ = _ := tri_product (fun s => 𝔼 r, z a s r j ^ 2) (fun s => 𝔼 r, y₁ b s r j ^ 2)
      (fun s => 𝔼 r, y₂ c s r j ^ 2)

variable {Z W : X → ℝ}

private theorem pair_sq (x y : X) (GA : Tri A → Prop) (GB : Tri B → Prop)
    (z y₁ y₂ : ι → A → B → J → ℝ) (g : X → Tri B → J → ℝ)
    (g' : X → Tri A → J → ℝ) (j : J) (a b c : ι) :
    (𝔼 s, 𝔼 r, clip Z GB g x r j * clip W GA g' y s j * parts z y₁ y₂ a b c s r j) ≤
      Real.sqrt ((row Z GB g j x * col z j a) *
        (row W GA g' j y * (col y₁ j b * col y₂ j c))) := by
  have h := pair_cs (fun s r => clip Z GB g x r j * clip W GA g' y s j)
    (fun s r => parts z y₁ y₂ a b c s r j)
  rw [parts_sq] at h
  simp_rw [mul_pow, ← expect_mul, ← mul_expect] at h
  refine h.trans_eq ?_
  congr 1
  unfold row
  ring

variable [AddCommGroup X] [Fintype ι]

theorem aux_cross (v u w : ι → X) (n : X) (hZ : ∀ x, 0 ≤ Z x) (hW : ∀ x, 0 ≤ W x)
    (GA : Tri A → Prop) (GB : Tri B → Prop)
    (z y₁ y₂ : ι → A → B → J → ℝ) (g : X → Tri B → J → ℝ)
    (g' : X → Tri A → J → ℝ) (j : J) (t : X) (a b c : ι) :
    let x := t - v a
    let y := n - t - u b - w c
    (𝔼 s, 𝔼 r, wgt Z W v u w n GA GB t a b c s r *
      (g x r j * g' y s j * parts z y₁ y₂ a b c s r j)) ≤
      Z x * W y / Real.sqrt (d2 Z v t * twoRight W u w (n-t)) *
        Real.sqrt ((row Z GB g j x * col z j a) *
          (row W GA g' j y * (col y₁ j b * col y₂ j c))) := by
  intro x y
  have h := mul_le_mul_of_nonneg_left (pair_sq (Z := Z) (W := W) x y GA GB z y₁ y₂ g g' j a b c)
    (div_nonneg (mul_nonneg (hZ x) (hW y)) (Real.sqrt_nonneg (d2 Z v t * twoRight W u w (n-t))))
  simp_rw [mul_expect] at h
  refine Eq.trans_le ?_ h
  apply expect_congr rfl
  intro s _
  apply expect_congr rfl
  intro r _
  by_cases hx : ok Z GB x r <;> by_cases hy : ok W GA y s <;>
    simp [wgt, clip, x, y] at hx hy ⊢ <;> simp [hx, hy]

end LagBalanced.Cross
