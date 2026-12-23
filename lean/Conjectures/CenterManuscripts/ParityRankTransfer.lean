import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum

theorem Conjectures.CenterManuscripts.ParityRankTransfer : (by
  classical
  exact ∀ (r m : ℕ) (w : ℂ), r = m → w = (-1:ℂ)^m → ((w = 1 ↔ Even r) ∧ (w = -1 ↔ Odd r))) := by
  intro r m w hr hw
  subst r
  subst w
  have h : (-1:ℂ) ≠ 1 := by norm_num
  exact ⟨neg_one_pow_eq_one_iff_even h, neg_one_pow_eq_neg_one_iff_odd h⟩
