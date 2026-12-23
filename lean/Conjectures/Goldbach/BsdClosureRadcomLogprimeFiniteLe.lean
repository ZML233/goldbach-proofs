import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomLogprimeFiniteLe : (by classical exact ∀ b : ℝ, {p : Nat.Primes | Real.log (p.val : ℝ) ≤ b}.Finite) := by
  intro b
  let N : ℕ := Nat.ceil (Real.exp b) + 1
  have hsub : {p : Nat.Primes | Real.log (p.val : ℝ) ≤ b} ⊆ (fun p : Nat.Primes => p.val) ⁻¹' Set.Iic N := by
    intro p hp
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic] at hp ⊢
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    have hle : (p.val : ℝ) ≤ Real.exp b := (Real.log_le_iff_le_exp hp0).mp hp
    have hceil : Real.exp b ≤ (Nat.ceil (Real.exp b) : ℝ) := Nat.le_ceil _
    have hleN : (p.val : ℝ) ≤ (N : ℝ) := by
      dsimp [N]
      push_cast
      linarith
    exact_mod_cast hleN
  have hinj : Set.InjOn (fun p : Nat.Primes => p.val) ((fun p : Nat.Primes => p.val) ⁻¹' Set.Iic N) := by
    intro a _ b _ h
    exact Subtype.ext h
  exact ((Set.finite_Iic N).preimage hinj).subset hsub
