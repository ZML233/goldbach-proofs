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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.GCongr
open Finset
set_option maxHeartbeats 1000000 in

theorem Conjectures.Goldbach.FerrNextPacketNearFarWitness : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    ∀ (b : DirichletCharacter ℂ N → ℕ → ℂ),
    let C := fun (η : DirichletCharacter ℂ N) (j k : ℕ) => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (b χ j) * b (χ*η) k
    ∀ (η : DirichletCharacter ℂ N) (S : Finset ℕ) (γ : ℕ → ℝ) (a : ℕ → ℂ),
    let D := fun j k => star (a j) * a k * C η j k
    let E := fun (j k : ℕ) (t : ℝ) => Complex.exp ((((γ k - γ j) * t : ℝ) : ℂ) * Complex.I)
    ∀ (δ t : ℝ), 0 ≤ δ →
    let P := (S ×ˢ S).filter (fun p => |γ p.2 - γ p.1| ≤ δ)
    let Q := (S ×ˢ S).filter (fun p => δ < |γ p.2 - γ p.1|)
    let G := fun χ => ∑ j ∈ S, a j * b χ j * Complex.exp (((γ j * t : ℝ) : ℂ) * Complex.I)
    ((∑ p ∈ Q, ‖D p.1 p.2‖) < ‖∑ p ∈ P, D p.1 p.2 * E p.1 p.2 t‖) →
    (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (G χ) * G (χ*η)) ≠ 0) := by
  classical
  intro N _ _ _ b C η S γ a D E δ t _ P Q G h hz
  let f := fun p : ℕ × ℕ => D p.1 p.2 * E p.1 p.2 t
  have ph (j k : ℕ) :
      star (Complex.exp (((γ j * t : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((γ k * t : ℝ) : ℂ) * Complex.I) = E j k t := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    unfold E
    push_cast
    congr 1
    ring
  have tot : ∑ p ∈ S ×ˢ S, f p = 0 := by
    rw [← hz, sum_product, sum_comm]
    simp only [f, D, C, G, star_sum, star_mul', sum_mul, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← ph]
    exact sum_congr rfl fun _ _ => by ring
  have decomp : ∑ p ∈ P, f p + ∑ p ∈ Q, f p = 0 := by
    simpa only [P,Q,not_le,tot] using
      (sum_filter_add_sum_filter_not (S ×ˢ S) (fun p => |γ p.2 - γ p.1| ≤ δ) f)
  apply (not_le.mpr h)
  change ‖∑ p ∈ P, f p‖ ≤ _
  rw [eq_neg_of_add_eq_zero_left decomp, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  simp only [f, E, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
