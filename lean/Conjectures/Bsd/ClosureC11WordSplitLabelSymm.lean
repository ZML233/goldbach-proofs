import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13c

-- Direct specialization of the verified BSD seed in Conjectures.Bsd.ClosureExportRadcomC10C13c.
-- The seed supplies the complete proof of Conjectures.Bsd.SeedC10C13c.Word.splitLabel_symm_inl.

theorem Conjectures.Bsd.ClosureC11WordSplitLabelSymm : (∀ {I : Type*} {J : Type*} {K : Type*} (e : J ⊕ K ≃ I) (α : Type*) (l : (J → α) × (K → α)) (j : J), (Conjectures.Bsd.SeedC10C13c.Word.splitLabel e α).symm l (e (Sum.inl j)) = l.1 j) := by
  exact @Conjectures.Bsd.SeedC10C13c.Word.splitLabel_symm_inl
