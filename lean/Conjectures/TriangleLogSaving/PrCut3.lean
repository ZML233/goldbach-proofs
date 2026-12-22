import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.Field.ZMod

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Pr3
noncomputable def P (m : ℕ) : ℝ := ∏ k ∈ Finset.range m, (1 - (2 : ℝ) ^ (-(k + 1 : ℤ)))
theorem lim : ∃ c : ℝ, 1 / 4 < c ∧ c < 1 / 3 ∧ Filter.Tendsto P Filter.atTop (nhds c) := by
  have step (m : ℕ) : P (m+1) = P m * (1-(1/2:ℝ)^(m+1)) := by
    unfold P
    rw [Finset.prod_range_succ, zpow_neg, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, zpow_natCast,
      one_div, inv_pow]
  have pos (m : ℕ) : 0 ≤ P m := by
    induction m with
    | zero => simp [P]
    | succ m ih =>
      rw [step]
      exact mul_nonneg ih (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
  have h : Antitone P := by
    apply antitone_nat_of_succ_le
    intro n
    rw [step]
    exact mul_le_of_le_one_right (pos n) (sub_le_self _ (by positivity))
  have eq : P 3 = 21/64 := by norm_num [P, Finset.prod_range_succ]
  have lower (m : ℕ) (hm : 3 ≤ m) :
      21/64 * (7/8 + (1/2:ℝ)^m) ≤ P m := by
    induction m, hm using Nat.le_induction with
    | base => rw [eq]; norm_num
    | succ n hn ih =>
      rw [step, pow_succ]
      have ht : P n ≤ 21/64 := (h hn).trans_eq eq
      linarith only [ih, mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (1/2:ℝ)^n)]
  have hb : ∀ m, (147/512:ℝ) ≤ P m := by
    intro m
    rcases le_total 3 m with hm | hm
    · linarith only [lower m hm, show 0 ≤ (1/2:ℝ)^m by positivity]
    · exact le_trans (by rw [eq]; norm_num : (147/512:ℝ) ≤ P 3) (h hm)
  have bd : BddBelow (Set.range P) := ⟨147/512, by rintro _ ⟨m,rfl⟩; exact hb m⟩
  exact ⟨⨅ m, P m, lt_of_lt_of_le (by norm_num : (1/4:ℝ) < 147/512) (le_ciInf hb),
    lt_of_le_of_lt (ciInf_le bd 3) (by rw [eq]; norm_num), tendsto_atTop_ciInf h bd⟩
end Pr3

namespace Pr3

open scoped Classical

theorem count (m : ℕ) :
    ((Finset.univ : Finset (Matrix (Fin m) (Fin m) (ZMod 2))).filter
      (fun A => IsUnit A)).card = ∏ k ∈ Finset.range m, (2 ^ m - 2 ^ k) := by
  let E : {A : Matrix (Fin m) (Fin m) (ZMod 2) // IsUnit A} ≃
      Matrix.GeneralLinearGroup (Fin m) (ZMod 2) :=
    { toFun := fun a => a.2.unit
      invFun := fun u => ⟨u.val, u.isUnit⟩
      left_inv := fun a => Subtype.ext a.2.unit_spec
      right_inv := fun u => Units.ext u.isUnit.unit_spec }
  calc
    _ = Nat.card {A : Matrix (Fin m) (Fin m) (ZMod 2) // IsUnit A} := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    _ = Nat.card (Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) := Nat.card_congr E
    _ = _ := by
      rw [Matrix.card_GL_field, ZMod.card]
      exact Fin.prod_univ_eq_prod_range (fun k => 2^m - 2^k : ℕ → ℕ) m

end Pr3

theorem Conjectures.TriangleLogSaving.PrCut3 : (
open scoped Classical in
let P : ℕ → ℝ := fun m => ∏ k ∈ Finset.range m, (1 - (2 : ℝ) ^ (-(k + 1 : ℤ)))
(∀ m : ℕ,
  ((Finset.univ : Finset (Matrix (Fin m) (Fin m) (ZMod 2))).filter
    (fun A => IsUnit A)).card = ∏ k ∈ Finset.range m, (2 ^ m - 2 ^ k)) ∧
(∃ c : ℝ, 1 / 4 < c ∧ c < 1 / 3 ∧ Filter.Tendsto P Filter.atTop (nhds c))) := by
  intro P
  exact ⟨Pr3.count, Pr3.lim⟩
