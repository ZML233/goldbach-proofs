import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC05Ext

theorem Conjectures.Bsd.ClosureC05PermAtomSq : (∀ {I : Type*} {n : ℕ} (π : Equiv.Perm I) (x : Fin n × I) (z : Fin n → Conjectures.Bsd.SeedC05.PermCharge.Signs I), Conjectures.Bsd.SeedC05.PermCharge.atom π x z ^ 2 = 1) := by
  exact Conjectures.Bsd.SeedC05.PermCharge.atom_sq
