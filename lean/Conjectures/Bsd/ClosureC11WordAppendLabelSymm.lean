import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13c

theorem Conjectures.Bsd.ClosureC11WordAppendLabelSymm : (∀ {I : Type*} {J : Type*} (e : J ⊕ Unit ≃ I) (α : Type*) (l : (J → α) × α) (j : J), (Conjectures.Bsd.SeedC10C13c.Word.appendLabel e α).symm l (e (Sum.inl j)) = l.1 j) := by
  intro I J e α l j
  exact Conjectures.Bsd.SeedC10C13c.Word.appendLabel_symm_inl e α l j
