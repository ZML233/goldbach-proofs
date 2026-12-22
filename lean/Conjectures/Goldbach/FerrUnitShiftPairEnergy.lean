import Mathlib
import Conjectures.Goldbach.MultiplicativeLargeSieve

section
noncomputable section
namespace FU
open Finset
open scoped Classical
open Conjectures.Goldbach.MultiplicativeLargeSieve_aux
variable (N : ℕ) [NeZero N]

def f (a : (ZMod N)ˣ) : ℂ := if Nat.Prime (a : ZMod N).val then (1 : ℂ) else 0
def F (χ : DirichletCharacter ℂ N) : ℂ := ∑ a : (ZMod N)ˣ, f N a * χ (a : ZMod N)
def T (η : DirichletCharacter ℂ N) : ℂ :=
  ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F N χ) * F N (χ * η)


omit [NeZero N] in
lemma star_f (a : (ZMod N)ˣ) : star (f N a) = f N a := by
  unfold f
  split <;> simp

lemma orthF (a : (ZMod N)ˣ) :
    (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F N χ) * χ (a : ZMod N)) =
      (N.totient : ℂ) * f N (-a) := by
  unfold F
  simp_rw [star_sum, star_mul, star_f, mul_sum, sum_mul]
  rw [Finset.sum_comm]
  have he (χ : DirichletCharacter ℂ N) (b : (ZMod N)ˣ) :
      χ (-1) * (star (χ (b : ZMod N)) * f N b) * χ (a : ZMod N) =
      f N b * (star (χ (b : ZMod N)) * χ ((-a : (ZMod N)ˣ) : ZMod N)) := by
    rw [show ((-a : (ZMod N)ˣ) : ZMod N) = -1 * (a : ZMod N) by simp, map_mul]
    ring
  simp_rw [he, ← mul_sum, charOrthUnits]
  simp [mul_ite, mul_comm]

theorem valT (η : DirichletCharacter ℂ N) : T N η =
    (N.totient : ℂ) * ∑ a : (ZMod N)ˣ, f N a * f N (-a) * η (a : ZMod N) := by
  have he (χ : DirichletCharacter ℂ N) :
      χ (-1) * star (F N χ) * F N (χ * η) =
      ∑ a : (ZMod N)ˣ, f N a * η (a : ZMod N) * (χ (-1) * star (F N χ) * χ (a : ZMod N)) := by
    unfold F
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [MulChar.mul_apply]
    ring
  unfold T
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← mul_sum, orthF]
  rw [mul_sum]
  exact sum_congr rfl fun a _ => by ring

end FU
end
end

section
noncomputable section
namespace FU
open Finset
open scoped Classical
open Conjectures.Goldbach.MultiplicativeLargeSieve_aux
variable (N : ℕ) [NeZero N]

lemma parseval_unit (b : (ZMod N)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ N, ‖∑ a : (ZMod N)ˣ, b a * χ (a : ZMod N)‖ ^ 2) =
    (N.totient : ℝ) * ∑ a : (ZMod N)ˣ, ‖b a‖ ^ 2 := by
  have h := charParseval_normSq b
  unfold unitCharSum at h
  rw [Subsingleton.elim (unitFintype N) (inferInstance : Fintype (ZMod N)ˣ)] at h
  exact h

theorem energy :
    (∑ η : DirichletCharacter ℂ N, ‖T N η‖^2) = (N.totient : ℝ)^3 *
      (((Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ =>
        Nat.Prime (a : ZMod N).val ∧ Nat.Prime ((-a : (ZMod N)ˣ) : ZMod N).val)).card : ℝ) := by
  simp_rw [valT, norm_mul, mul_pow, Complex.norm_natCast]
  rw [← mul_sum, parseval_unit N (fun a => f N a * f N (-a))]
  have h (a : (ZMod N)ˣ) :
      ‖f N a * f N (-a)‖ ^ 2 =
        if Nat.Prime (a : ZMod N).val ∧ Nat.Prime ((-a : (ZMod N)ˣ) : ZMod N).val
        then (1:ℝ) else 0 := by
    unfold f
    split_ifs <;> simp_all
  simp_rw [h]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  ring
end FU
end

theorem Conjectures.Goldbach.FerrUnitShiftPairEnergy : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      let f := fun a : (ZMod N)ˣ => if Nat.Prime (a : ZMod N).val then (1 : ℂ) else 0
      let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, f a * χ (a : ZMod N)
      let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
      (∑ η : DirichletCharacter ℂ N, ‖T η‖^2) = (N.totient : ℝ)^3 * (((Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => Nat.Prime (a : ZMod N).val ∧ Nat.Prime ((-a : (ZMod N)ˣ) : ZMod N).val)).card : ℝ)) := by
  intro N _ _ _
  exact FU.energy N
end
