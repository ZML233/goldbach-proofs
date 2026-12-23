import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13b

theorem Conjectures.Bsd.ClosureC11WordUnary : (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Tensor] (W : C.Ob), W.word Unit = W) := by
  intro C _ W
  exact Conjectures.Bsd.SeedC03.Sheet.Ob.word_unary W
