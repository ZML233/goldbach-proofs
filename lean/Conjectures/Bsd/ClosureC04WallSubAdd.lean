import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Full

theorem Conjectures.Bsd.ClosureC04WallSubAdd : (∀ {J : Type} (p q : Conjectures.Bsd.SeedC04.Wall J), p - q + q = p) := by
  intro J p q
  change Conjectures.Bsd.SeedC04.Wall.setT p (p.t - q.t + q.t) = p
  rw [sub_add_cancel]
  rfl
