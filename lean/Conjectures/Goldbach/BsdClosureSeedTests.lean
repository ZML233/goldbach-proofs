import Mathlib

theorem Conjectures.Goldbach.BsdClosureSeedTests : (by classical exact ∀ (p : Nat.Primes), (letI : Fact p.val.Prime := ⟨p.property⟩; Nat.card (IsLocalRing.ResidueField (PadicInt p.val)) = p.val)) := by
  intro p
  have : Fact p.val.Prime := ⟨p.property⟩
  exact (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _)
