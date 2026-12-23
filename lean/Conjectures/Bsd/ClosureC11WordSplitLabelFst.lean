import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13c

theorem Conjectures.Bsd.ClosureC11WordSplitLabelFst : (∀ {I : Type*} {J : Type*} {K : Type*} (e : J ⊕ K ≃ I) (α : Type*) (l : I → α) (j : J), ((Conjectures.Bsd.SeedC10C13c.Word.splitLabel e α) l).1 j = l (e (Sum.inl j))) := by
  intro I J K e α l j
  exact Conjectures.Bsd.SeedC10C13c.Word.splitLabel_fst e α l j
