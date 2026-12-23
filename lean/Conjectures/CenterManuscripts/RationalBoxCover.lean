import Mathlib

theorem Conjectures.CenterManuscripts.RationalBoxCover : (
by
  classical
  exact ∀ (T : ℕ) (q : ℚ), q.num.natAbs ≤ T → q.den ≤ T → q ∈ Set.image2 (fun (a : ℤ) (b : ℕ) => (a : ℚ) / b) (Set.Icc (-(T : ℤ)) T) (Set.Icc 1 T)) := by
  classical
  intro T q hnum hden
  have hnum_mem : q.num ∈ Set.Icc (-(T : ℤ)) T := by
    rw [Set.mem_Icc]
    have hcast : (q.num.natAbs : ℤ) ≤ (T : ℤ) := by exact_mod_cast hnum
    have h0 : (0 : ℤ) ≤ (T : ℤ) := by exact_mod_cast Nat.zero_le T
    rcases Int.natAbs_eq q.num with h | h
    · rw [h]; constructor <;> linarith
    · rw [h]; constructor <;> linarith
  have hden_mem : q.den ∈ Set.Icc 1 T := by
    rw [Set.mem_Icc]
    exact ⟨q.den_pos, hden⟩
  rw [Set.mem_image2]
  exact ⟨q.num, hnum_mem, q.den, hden_mem, Rat.num_div_den q⟩

