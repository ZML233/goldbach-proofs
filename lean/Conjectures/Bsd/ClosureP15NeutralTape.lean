import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

theorem Conjectures.Bsd.ClosureP15NeutralTape : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [W.Here]
    {P : Conjectures.Bsd.SeedC04.GoodSet} [W.RRegular P]
    (w : ℝ) (X : (W.R P).Ob), W.Neutral ((W.rf X).T w)) := by
  intro W _ P _ w X
  exact (W.isRF X).tape.neutral w
