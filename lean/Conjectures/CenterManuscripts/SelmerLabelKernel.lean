import Mathlib

theorem Conjectures.CenterManuscripts.SelmerLabelKernel : (by
  classical
  exact ∀ (S T : Type) [AddCommGroup S] [AddCommGroup T] [Fintype S] (ρ : S →+ T) (sol : S → Prop) [DecidablePred sol], (∀ ξ, sol ξ ↔ ρ ξ = 0) → (Finset.univ.filter sol).card = Nat.card ρ.ker) := by
  intro S T _ _ _ ρ sol _ hsol
  classical
  change (Finset.univ.filter sol).card = Nat.card {ξ : S // ξ ∈ ρ.ker}
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext ξ
  simp [hsol, AddMonoidHom.mem_ker]
