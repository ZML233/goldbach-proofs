import Mathlib

theorem Conjectures.CenterManuscripts.DigitPermutationRecovery : (by
  classical
  exact ∀ l r : List ℕ, l.length=r.length → (∀ j, j ≠ 0 → l.count j=r.count j) → l.Perm r) := by
  intro l r hl h
  have forward (a b : List ℕ) (len : a.length = b.length)
      (count : ∀ j, j ≠ 0 → a.count j = b.count j) (hz : a.count 0 ≤ b.count 0) :
      a.Perm b := by
    have hsub : a.Subperm b := by
      apply List.subperm_iff_count.mpr
      intro j
      by_cases hj : j = 0
      · rwa [hj]
      · exact (count j hj).le
    obtain ⟨c, hperm, hle⟩ := hsub
    have hc := hle.eq_of_length (hperm.length_eq.trans len)
    subst c
    exact hperm.symm
  rcases le_total (l.count 0) (r.count 0) with hz | hz
  · exact forward l r hl h hz
  · exact (forward r l hl.symm (fun j hj => (h j hj).symm) hz).symm
