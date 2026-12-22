import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- A perturbation estimate for an arbitrary spectrum. Author 郎海成. -/
noncomputable section
namespace OddBand168
open Finset
open scoped Classical
variable {N : ℕ} [NeZero N]
def O (N : ℕ) [NeZero N] := (univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)

theorem band (A Z : DirichletCharacter ℂ N → ℂ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ χ ∈ O N, ‖A χ - Z χ‖ ≤ b)
    (η : DirichletCharacter ℂ N) (he : η (-1) = 1) :
    ‖(∑ χ ∈ O N, star (A χ) * A (χ * η)) - ∑ χ ∈ O N, star (Z χ) * Z (χ * η)‖ ≤
      2 * b * (∑ χ ∈ O N, ‖Z χ‖) + ((O N).card : ℝ) * b^2 := by
  have ho (χ : DirichletCharacter ℂ N) : χ * η ∈ O N ↔ χ ∈ O N := by
    simp [O, MulChar.mul_apply, he]
  have perm : (∑ χ ∈ O N, ‖Z (χ * η)‖) = ∑ χ ∈ O N, ‖Z χ‖ := by
    apply sum_bij' (fun χ _ => χ * η) (fun χ _ => χ * η⁻¹)
    · exact fun χ hχ => (ho χ).mpr hχ
    · intro χ hχ
      apply (ho _).mp
      simpa only [inv_mul_cancel_right] using hχ
    · exact fun χ _ => mul_inv_cancel_right χ η
    · exact fun χ _ => inv_mul_cancel_right χ η
    · exact fun _ _ => rfl
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ χ ∈ O N, (b * (‖Z (χ * η)‖ + b) + ‖Z χ‖ * b) := by
      refine sum_le_sum fun χ hχ => ?_
      have hp := h (χ * η) ((ho χ).mpr hχ)
      have hv : ‖A (χ * η)‖ ≤ ‖Z (χ * η)‖ + b := by
        linarith [norm_sub_norm_le (A (χ * η)) (Z (χ * η))]
      rw [show star (A χ) * A (χ * η) - star (Z χ) * Z (χ * η) =
          star (A χ - Z χ) * A (χ * η) + star (Z χ) * (A (χ * η) - Z (χ * η)) by
            rw [star_sub]; ring]
      apply (norm_add_le _ _).trans
      simp only [norm_mul,norm_star]
      exact add_le_add (mul_le_mul (h χ hχ) hv (norm_nonneg _) hb) (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, perm, sum_const, nsmul_eq_mul, ← sum_mul]
      ring
end OddBand168
end

theorem Conjectures.Goldbach.LiurmtOddTwistModelBand : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let L := fun a : (ZMod N)ˣ => ArithmeticFunction.vonMangoldt (a : ZMod N).val
    let d := (N.totient : ℂ)
    let A := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (L a : ℂ) * χ (a : ZMod N)
    let C := fun η : DirichletCharacter ℂ N => ∑ χ ∈ O, star (A χ) * A (χ * η)
    let D := fun η : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (L a : ℂ)^2 * η (a : ZMod N)
    ∀ (Z : DirichletCharacter ℂ N → ℂ) (b : ℝ), 0 ≤ b →
    (∀ χ ∈ O, ‖A χ - Z χ‖ ≤ b) →
    let K := fun η : DirichletCharacter ℂ N => ∑ χ ∈ O, star (Z χ) * Z (χ * η)
    let T := 2 * b * (∑ χ ∈ O, ‖Z χ‖) + (O.card : ℝ) * b^2
    ∀ η : DirichletCharacter ℂ N, η (-1) = 1 →
    ‖C η - K η‖ ≤ T) := by
  classical
  intro N inst hN he O L d A C D Z b hb h K T η hη
  exact OddBand168.band A Z b hb h η hη
