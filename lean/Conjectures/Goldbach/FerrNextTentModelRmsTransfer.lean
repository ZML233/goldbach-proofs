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
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
open Finset
set_option maxHeartbeats 800000 in

theorem Conjectures.Goldbach.FerrNextTentModelRmsTransfer : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let W := fun k : ℕ => ((min k (N-k) : ℕ) : ℝ) / (N:ℝ)
    let L := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let F := fun (w : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ a : (ZMod N)ˣ, (((W (a : ZMod N).val * w (a : ZMod N).val : ℝ) : ℂ) * χ (a : ZMod N))
    let T := fun (g : DirichletCharacter ℂ N → ℂ) (η : DirichletCharacter ℂ N) => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (g χ) * g (χ * η)
    ∀ g : DirichletCharacter ℂ N → ℂ, ∀ A E : ℝ, 0 ≤ A → 0 ≤ E →
    (∑ χ : DirichletCharacter ℂ N, ‖F L χ‖^2) ≤ (N.totient:ℝ)*A^2 →
    (∑ χ : DirichletCharacter ℂ N, ‖F L χ - g χ‖^2) ≤ (N.totient:ℝ)*E^2 →
    ∀ η : DirichletCharacter ℂ N, ‖T (F L) η - T g η‖ ≤ (N.totient:ℝ) * (2*A*E+E^2)) := by
  classical
  intro N _ _ _ W L F T g A E ha he hf hd η
  let B := fun (f h : DirichletCharacter ℂ N → ℂ) =>
    ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (f χ) * h (χ * η)
  have bound (f h : DirichletCharacter ℂ N → ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hf : ∑ χ, ‖f χ‖^2 ≤ (N.totient:ℝ)*a^2)
      (hh : ∑ χ, ‖h χ‖^2 ≤ (N.totient:ℝ)*b^2) :
      ‖B f h‖ ≤ (N.totient:ℝ)*a*b := by
    have hs : ∑ χ, ‖h (χ*η)‖^2 = ∑ χ, ‖h χ‖^2 :=
      Equiv.sum_comp (Equiv.mulRight η) (fun χ => ‖h χ‖^2)
    unfold B
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, DirichletCharacter.norm_neg_one, one_mul, norm_star]
    apply le_of_sq_le_sq _ (by positivity)
    refine (sum_mul_sq_le_sq_mul_sq univ (fun χ => ‖f χ‖) (fun χ => ‖h (χ*η)‖)).trans ?_
    rw [hs]
    exact (mul_le_mul hf hh (by positivity) (by positivity)).trans_eq (by ring)
  let d := fun χ => F L χ - g χ
  have eq : T (F L) η - T g η = B d (F L) + B (F L) d - B d d := by
    simp only [T, B, d, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [star_sub]; ring
  rw [eq]
  apply (norm_sub_le _ _).trans
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add
    (bound d (F L) E A he ha hd hf) (bound (F L) d A E ha he hf hd)))
    (bound d d E E he he hd hd)).trans_eq ?_
  ring
