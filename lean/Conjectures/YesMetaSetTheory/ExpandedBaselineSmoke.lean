import YesMetaZFC.Logic.Arithmetic.BinaryWord
import YesMetaZFC.Tactic.ObtainDep
import YesMetaZFC.Tactic.Balance

theorem Conjectures.YesMetaSetTheory.ExpandedBaselineSmoke : (pack⟨YesMetaZFC.Logic.Arithmetic.BinaryWord.word_l (fun _ => false) 0, 1⟩ : Nat × Nat).1 = 1 ∧ True := by
  balance [And.intro, rfl, True.intro]
