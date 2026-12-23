import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13i

theorem Conjectures.Bsd.ClosureC13MixedDomAntitone : (∀ (m u : Finset ℕ), Antitone (Conjectures.Bsd.SeedC10C13.C13.mixedDom m u)) := by
  intro m u A B hab X hx
  refine ⟨hx.1, ?_⟩
  intro x hr hn
  have h := hx.2 hr hn
  have hle := Conjectures.Bsd.SeedC03.HMat.quad_le hab x
  simp only [Conjectures.Bsd.SeedC03.HMat.sub_quad] at h ⊢
  exact lt_of_lt_of_le h (sub_le_sub_left hle _)
