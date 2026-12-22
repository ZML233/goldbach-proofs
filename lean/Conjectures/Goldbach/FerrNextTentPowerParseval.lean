import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
open Finset
open scoped Classical
namespace TentP
noncomputable section

lemma pl {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] (f : X → ℂ) (K : X → Y → ℂ) (m : ℕ)
    (e : ∀ x y, ∑ z, star (K x z) * K y z = if x = y then (m:ℂ) else 0) :
    ∑ z, ‖∑ x, f x * K x z‖^2 = (m:ℝ) * ∑ x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  have h (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = star z * z := by
    rw [Complex.ofReal_pow]; exact (Complex.conj_mul' z).symm
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,h,star_sum,star_mul']
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  calc
    _ = ∑ y, star (f y) * f x * ∑ z, star (K y z) * K x z := by
      apply sum_congr rfl
      intro y _
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [e]; simp [mul_ite]; ring

variable {t : ℕ} [NeZero t]
abbrev Ch (t : ℕ) := DirichletCharacter ℂ t
def hat (r : (ZMod t)ˣ → ℂ) (χ : Ch t) := ∑ u, r u * χ (u:ZMod t)

set_option maxHeartbeats 1000000 in
lemma forward (r : (ZMod t)ˣ → ℂ) : ∑ χ, ‖hat r χ‖^2 =
    (t.totient:ℝ) * ∑ u, ‖r u‖^2 := by
  refine pl (Y := Ch t) r (fun u χ => χ (u:ZMod t)) t.totient ?_
  intro x y
  simpa only [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit,
    ZMod.inv_coe_unit, Units.val_inj] using
    (DirichletCharacter.sum_char_inv_mul_char_eq ℂ x.isUnit (y : ZMod t))


end
end TentP
open TentP


theorem Conjectures.Goldbach.FerrNextTentPowerParseval : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let W := fun k : ℕ => ((min k (N-k) : ℕ) : ℝ) / (N:ℝ)
    let P := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0
    let L := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let F := fun (w : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ a : (ZMod N)ˣ, (((W (a : ZMod N).val * w (a : ZMod N).val : ℝ) : ℂ) * χ (a : ZMod N))
    (∑ χ : DirichletCharacter ℂ N, ‖F L χ - F P χ‖^2) = (N.totient:ℝ) * ∑ a : (ZMod N)ˣ, (W (a : ZMod N).val * (L (a : ZMod N).val - P (a : ZMod N).val))^2) := by
  classical
  intro N _ _ _ W P L F
  let r := fun a : (ZMod N)ˣ => ((W (a : ZMod N).val * (L (a : ZMod N).val - P (a : ZMod N).val) : ℝ) : ℂ)
  have h (χ : DirichletCharacter ℂ N) : F L χ - F P χ = hat r χ := by
    simp only [F,hat,r,mul_sub,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  simp_rw [h]
  rw [forward]
  simp only [r, Complex.norm_real, Real.norm_eq_abs,sq_abs]
