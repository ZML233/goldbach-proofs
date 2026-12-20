import YesMetaZFC.Tactic.ObtainDep
import YesMetaZFC.Tactic.Balance

theorem Conjectures.YesMetaSetTheory.DslBaselineSmoke : (pack⟨0, 1⟩ : Nat × Nat).1 = 0 ∧ True := by
  balance [And.intro, rfl, True.intro]
