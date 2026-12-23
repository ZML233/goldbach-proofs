import Mathlib

theorem Conjectures.CenterManuscripts.SurfaceSlopeChoice : (by
  classical
  exact ∀ b D : ℕ, 1 ≤ b → ∃ L : ℕ, 1 ≤ L ∧ b^L * D + 1 < (2*b)^L) := by
  classical
  intro b D hb
  have hpow_all : ∀ n : ℕ, n + 1 < 2^(n+1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hle : n + 2 ≤ 2 * (n + 1) := by omega
      calc n + 2 ≤ 2 * (n + 1) := hle
        _ < 2 * 2^(n+1) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
        _ = 2^(n+2) := by ring
  let L := D + 1
  have hL1 : 1 ≤ L := by omega
  have hpow : D + 1 < 2^L := hpow_all D
  refine ⟨L, hL1, ?_⟩
  have hbL : 1 ≤ b^L := Nat.one_le_pow L b hb
  have hbpos : 0 < b^L := pow_pos (by omega : 0 < b) L
  calc b^L * D + 1 ≤ b^L * D + b^L := Nat.add_le_add_left hbL _
    _ = b^L * (D + 1) := by ring
    _ < b^L * 2^L := Nat.mul_lt_mul_of_pos_left hpow hbpos
    _ = (2 * b)^L := by rw [mul_pow]; ring
