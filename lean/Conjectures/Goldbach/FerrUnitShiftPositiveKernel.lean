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
open FU Finset

theorem Conjectures.Goldbach.FerrUnitShiftPositiveKernel : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      let f := fun a : (ZMod N)ˣ => if Nat.Prime (a : ZMod N).val then (1 : ℂ) else 0
      let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, f a * χ (a : ZMod N)
      let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
      ∀ c : DirichletCharacter ℂ N → ℂ, 0 ≤ (∑ η : DirichletCharacter ℂ N, ∑ ξ : DirichletCharacter ℂ N, star (c η) * c ξ * T (η⁻¹ * ξ)).re) := by
  classical
  intro N _ _ _
  change ∀ c : DirichletCharacter ℂ N → ℂ, 0 ≤ (∑ η : DirichletCharacter ℂ N,
    ∑ ξ : DirichletCharacter ℂ N, star (c η) * c ξ * T N (η⁻¹ * ξ)).re
  intro c
  let b (a : (ZMod N)ˣ) (η : DirichletCharacter ℂ N) := c η * η (a : ZMod N)
  let w (a : (ZMod N)ˣ) := (N.totient:ℂ) * f N a * f N (-a)
  have he (η ξ : DirichletCharacter ℂ N) :
      star (c η) * c ξ * T N (η⁻¹ * ξ) =
        ∑ a : (ZMod N)ˣ, w a * (star (b a η) * b a ξ) := by
    rw [valT, mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    unfold w b
    rw [MulChar.mul_apply,star_mul,MulChar.star_apply']
    ring
  have hsum (η : DirichletCharacter ℂ N) :
      (∑ ξ : DirichletCharacter ℂ N, star (c η) * c ξ * T N (η⁻¹ * ξ)) =
        ∑ a : (ZMod N)ˣ, ∑ ξ : DirichletCharacter ℂ N, w a * (star (b a η) * b a ξ) := by
    simp_rw [he]
    rw [Finset.sum_comm]
  simp_rw [hsum]
  rw [Finset.sum_comm,Complex.re_sum]
  apply sum_nonneg
  intro a _
  simp_rw [← mul_sum, ← sum_mul, ← star_sum]
  rw [Complex.star_def, mul_comm ((starRingEnd ℂ) _),Complex.mul_conj]
  unfold w f
  split <;> split <;> simp [Complex.mul_re]
  exact mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
end
