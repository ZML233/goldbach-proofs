import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

private theorem dyadic_two_pos (n : ℤ) : 0 < (2 : ℚ)^n := zpow_pos (by norm_num) _

private theorem dyadic_lt {m n : ℤ} :
    (2 : ℚ)^m < (2 : ℚ)^n ↔ m < n :=
  zpow_lt_zpow_iff_right₀ (by norm_num)

private theorem dyadic_le {m n : ℤ} :
    (2 : ℚ)^m ≤ (2 : ℚ)^n ↔ m ≤ n :=
  zpow_le_zpow_iff_right₀ (by norm_num)

private theorem dyadic_half {n : ℤ} (hn : (2 : ℚ)^n < 1) : (2 : ℚ)^n ≤ 1/2 := by
  have h : n < 0 := dyadic_lt.mp (by simpa using hn)
  have h' : (2 : ℚ)^n ≤ (2 : ℚ)^(-1 : ℤ) := dyadic_le.mpr (by omega)
  norm_num at h'
  exact h'

private theorem dyadic_mixed {m n : ℤ} (h : (2 : ℚ)^m = 1 + (2 : ℚ)^n) :
    (2 : ℚ)^m = 2 := by
  have hm : 0 < m := dyadic_lt.mp (by simpa using (show 1 < (2 : ℚ)^m by
    linarith [dyadic_two_pos n]))
  have hnm : n < m := dyadic_lt.mp (by linarith)
  have hle : (2 : ℚ)^n ≤ (2 : ℚ)^(m-1) := dyadic_le.mpr (by omega)
  rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one] at hle
  have hm' : m ≤ 1 := dyadic_le.mp (by simpa using (show (2 : ℚ)^m ≤ 2 by linarith))
  have he : m = 1 := by omega
  simp [he]


theorem Conjectures.CenterManuscripts.PeriodDyadicParameters : (by
  classical
  exact let U := fun x : ℚ => ∃ n : ℤ, x = 2^n ∨ x = -(2^n); ∀ t : ℚ, (U t ∧ U (1-t)) ↔ t = -1 ∨ t = 1/2 ∨ t = 2) := by
  dsimp only
  intro t
  constructor
  · rintro ⟨⟨m, hm | hm⟩, ⟨n, hn | hn⟩⟩
    · have hm' : (2 : ℚ)^m ≤ 1/2 := dyadic_half (by linarith [dyadic_two_pos n])
      have hn' : (2 : ℚ)^n ≤ 1/2 := dyadic_half (by linarith [dyadic_two_pos m])
      exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (hm.trans (dyadic_mixed (n := n) (by linarith))))
    · have h := dyadic_mixed (m := n) (n := m) (by linarith)
      exact Or.inl (by linarith)
    · linarith [dyadic_two_pos m, dyadic_two_pos n]
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, Or.inr (by norm_num)⟩, ⟨1, Or.inl (by norm_num)⟩⟩
    · exact ⟨⟨-1, Or.inl (by norm_num)⟩, ⟨-1, Or.inl (by norm_num)⟩⟩
    · exact ⟨⟨1, Or.inl (by norm_num)⟩, ⟨0, Or.inr (by norm_num)⟩⟩
