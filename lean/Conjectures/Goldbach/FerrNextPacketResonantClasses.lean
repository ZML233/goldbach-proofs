import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.FerrNextPacketResonantClasses : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    ∀ (b : DirichletCharacter ℂ N → ℕ → ℂ),
    let C := fun (η : DirichletCharacter ℂ N) (j k : ℕ) => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (b χ j) * b (χ*η) k
    ∀ (η : DirichletCharacter ℂ N) (S : Finset ℕ) (γ : ℕ → ℝ) (a : ℕ → ℂ),
    let D := fun j k => star (a j) * a k * C η j k
    let E := fun (j k : ℕ) (t : ℝ) => Complex.exp ((((γ k - γ j) * t : ℝ) : ℂ) * Complex.I)
    η = 1 →
    (∑ j ∈ S, ∑ k ∈ S, if γ j = γ k then D j k else 0) =
    ∑ χ : DirichletCharacter ℂ N, χ (-1) * ∑ y ∈ S.image γ,
      let w := ∑ j ∈ S.filter (fun j => γ j = y), a j * b χ j
      star w * w) := by
  classical
  intro N _ _ _ b C η S γ a D E hη
  let F (y : ℝ) := S.filter fun j => γ j = y
  have group : (∑ j ∈ S, ∑ k ∈ S, if γ j = γ k then D j k else 0) =
      ∑ y ∈ S.image γ, ∑ j ∈ F y, ∑ k ∈ F y, D j k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := γ) (t := S.image γ)
      (fun j hj => Finset.mem_image_of_mem γ hj)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j hj => ?_
    have hy := (Finset.mem_filter.mp hj).2
    simp only [F, Finset.sum_filter, hy, eq_comm (a := y)]
  rw [group]
  simp only [star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := S.image γ)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [D, C, hη, mul_one, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := S.filter (fun j => γ j = y))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := S.filter (fun j => γ j = y))]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun χ _ => ?_
  rw [star_mul]
  ring

