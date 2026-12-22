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

theorem nonzero_even (N : ℕ) [NeZero N] (η : DirichletCharacter ℂ N)
    (h : T N η ≠ 0) : η (-1) = 1 := by
  apply (mul_eq_right₀ h).mp
  rw [valT,mul_left_comm, mul_sum (s := univ) (a := η (-1))]
  congr 1
  refine sum_equiv (Equiv.neg _) (by simp) fun a _ => ?_
  simp only [Equiv.neg_apply,neg_neg]
  rw [show ((-a : (ZMod N)ˣ) : ZMod N) = -1 * (a : ZMod N) by simp,map_mul]
  ring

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

lemma plain_orthF (a : (ZMod N)ˣ) :
    (∑ χ : DirichletCharacter ℂ N, star (F N χ) * χ (a : ZMod N)) =
      (N.totient : ℂ) * f N a := by
  unfold F
  simp_rw [star_sum, star_mul, star_f, sum_mul]
  rw [Finset.sum_comm]
  have he (χ : DirichletCharacter ℂ N) (b : (ZMod N)ˣ) :
      star (χ (b : ZMod N)) * f N b * χ (a : ZMod N) =
      f N b * (star (χ (b : ZMod N)) * χ (a : ZMod N)) := by ring
  simp_rw [he, ← mul_sum, charOrthUnits]
  simp [mul_ite, mul_comm]

lemma plain_corr (η : DirichletCharacter ℂ N) :
    (∑ χ : DirichletCharacter ℂ N, star (F N χ) * F N (χ * η)) =
      (N.totient : ℂ) * F N η := by
  have he (χ : DirichletCharacter ℂ N) :
      star (F N χ) * F N (χ * η) =
      ∑ a : (ZMod N)ˣ, f N a * η (a : ZMod N) * (star (F N χ) * χ (a : ZMod N)) := by
    unfold F
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by rw [MulChar.mul_apply];ring
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← mul_sum,plain_orthF]
  rw [F,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold f
  split <;> simp [mul_comm]

theorem odd_balance (η : DirichletCharacter ℂ N) (ho : η (-1) = -1) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = 1),
      star (F N χ) * F N (χ * η)) * 2 = (N.totient : ℂ) * F N η := by
  have hz : T N η = 0 := by
    by_contra h
    have he := nonzero_even N η h
    rw [ho] at he
    norm_num at he
  rw [← plain_corr, ← add_zero (∑ χ : DirichletCharacter ℂ N, star (F N χ) * F N (χ * η)), ← hz,
    T, ← sum_add_distrib,sum_filter,sum_mul]
  refine sum_congr rfl fun χ _ => ?_
  have hs : χ (-1)^2 = 1 := by rw [sq,← map_mul,neg_mul_neg,one_mul,map_one]
  rcases sq_eq_one_iff.mp hs with h|h
  · rw [ite_eq_left h,h]
    ring
  · rw [ite_eq_right (by rw [h];norm_num : χ (-1) ≠ 1),h]
    ring

end FU
end

theorem Conjectures.Goldbach.FerrUnitShiftOddHalfBalance : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      let f := fun a : (ZMod N)ˣ => if Nat.Prime (a : ZMod N).val then (1 : ℂ) else 0
      let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, f a * χ (a : ZMod N)
      let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
      ∀ η : DirichletCharacter ℂ N, η (-1) = -1 → (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = 1), star (F χ) * F (χ * η)) * 2 = (N.totient : ℂ) * F η) := by
  intro N _ _ _
  exact FU.odd_balance N
end
