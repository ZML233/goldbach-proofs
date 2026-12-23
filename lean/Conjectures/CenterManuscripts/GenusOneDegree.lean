import Mathlib

theorem Conjectures.CenterManuscripts.GenusOneDegree : (by
  classical
  exact ∀ d b : ℕ, 3 ≤ d → b ≤ 16 → 3 * (if b = 0 then d else max 3 b) ≤ 16 * d) := by
  classical
  intro d b hd hb
  split_ifs with hb0
  · omega
  · have hmax : max 3 b ≤ 16 := max_le (by omega) hb
    omega
