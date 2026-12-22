import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Ring

open Finset

theorem Conjectures.Goldbach.FerrUnitShiftConvolutionProjector : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      let f := fun a : (ZMod N)ˣ => if Nat.Prime (a : ZMod N).val then (1 : ℂ) else 0
      let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, f a * χ (a : ZMod N)
      let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
      ∀ ξ : DirichletCharacter ℂ N, (∑ η : DirichletCharacter ℂ N, T η * T (η⁻¹ * ξ)) = (N.totient : ℂ)^2 * T ξ) := by
  classical
  intro N _ _ _ f F T ξ
  have invEval (g : (ZMod N)ˣ → ℂ) (a : (ZMod N)ˣ) :
      (∑ χ : DirichletCharacter ℂ N, χ⁻¹ (a : ZMod N) *
        (∑ b : (ZMod N)ˣ, g b * χ (b : ZMod N))) = (N.totient : ℂ) * g a := by
    have hinv : Ring.inverse (a : ZMod N) = (a : ZMod N)⁻¹ :=
      (Ring.inverse_unit a).trans (ZMod.inv_coe_unit a).symm
    simp only [mul_sum, MulChar.inv_apply, hinv]
    rw [sum_comm]
    have ho (b : (ZMod N)ˣ) :
        (∑ χ : DirichletCharacter ℂ N, χ (a : ZMod N)⁻¹ * (g b * χ (b : ZMod N))) =
        g b * (if (a : ZMod N) = (b : ZMod N) then (N.totient : ℂ) else 0) := by
      rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit, mul_sum]
      exact sum_congr rfl (fun χ _ => mul_left_comm _ _ _)
    simp_rw [ho]
    rw [sum_eq_single a]
    · simp [mul_comm]
    · intro b _ hba
      simp [show (a : ZMod N) ≠ (b : ZMod N) from fun h => hba (Units.ext h.symm)]
    · simp
  have rev (a : (ZMod N)ˣ) :
      (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * χ (a : ZMod N)) =
      (N.totient : ℂ) * f (-a) := by
    have h := invEval f (-a)
    change (∑ χ : DirichletCharacter ℂ N, χ⁻¹ ((-a : (ZMod N)ˣ) : ZMod N) * F χ) = _ at h
    have hs : star (f (-a)) = f (-a) := by simp [f]
    apply_fun star at h
    simp only [star_sum,star_mul,← MulChar.star_apply',star_star,hs,star_natCast] at h
    rw [mul_comm (N.totient : ℂ), ← h]
    apply sum_congr rfl
    intro χ _
    rw [Units.val_neg, ← neg_one_mul (a : ZMod N), map_mul]
    ring
  let g (a : (ZMod N)ˣ) := (N.totient : ℂ) * f (-a) * f a
  have ht (η : DirichletCharacter ℂ N) : T η = ∑ a : (ZMod N)ˣ, g a * η (a : ZMod N) := by
    change (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) *
      (∑ a : (ZMod N)ˣ, f a * (χ*η) (a : ZMod N))) = _
    simp only [mul_sum,MulChar.mul_apply]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    unfold g
    rw [← rev, sum_mul, sum_mul]
    apply sum_congr rfl
    intro χ _
    ring
  simp_rw [ht]
  simp only [mul_sum, MulChar.mul_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  calc
    _ = (∑ η : DirichletCharacter ℂ N, η⁻¹ (a : ZMod N) *
        (∑ b : (ZMod N)ˣ, g b * η (b : ZMod N))) * (g a * ξ (a : ZMod N)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro η _
      ring
    _ = _ := by
      rw [invEval]
      unfold g f
      split_ifs <;> ring
