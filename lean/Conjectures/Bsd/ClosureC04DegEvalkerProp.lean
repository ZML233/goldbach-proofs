import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Full3

theorem Conjectures.Bsd.ClosureC04DegEvalkerProp : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [W.Here] {P : Conjectures.Bsd.SeedC04.GoodSet} [W.KD P] {F G : W.C.RF}, Conjectures.Bsd.SeedC03.Sheet.Table.WeakRF F P → Conjectures.Bsd.SeedC03.Sheet.Table.WeakRF G P → ∀ (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ), W.deg (Conjectures.Bsd.SeedC03.Sheet.Table.T F w) (Conjectures.Bsd.SeedC03.Sheet.Table.evalKer F B w) * Conjectures.Bsd.SeedC03.Sheet.Table.ρ G = W.deg (Conjectures.Bsd.SeedC03.Sheet.Table.T G w) (Conjectures.Bsd.SeedC03.Sheet.Table.evalKer G B w) * Conjectures.Bsd.SeedC03.Sheet.Table.ρ F) := by
  intro W hW P hKD F G hf hg B w
  exact Conjectures.Bsd.SeedC03.Coh.deg_evalKer_prop hf hg B w
