import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureHwCelltestsRadial.Part2

theorem Conjectures.Bsd.ClosureHwCelltestsRadial : (∀ {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Conjectures.Bsd.SeedTests.Window.Color} {r : ℕ}, Conjectures.Bsd.SeedTests.Window.CellTests S θ χ r → Sᶜ.Finite → (∀ p ∈ S, Conjectures.Bsd.SeedTests.Window.TraceAngle p (θ p)) → Conjectures.Bsd.SeedTests.Window.KernelFacts S → Conjectures.Bsd.SeedTests.Window.RadialScores S (Conjectures.Bsd.SeedTests.Window.colored θ χ) r) := by
  intro S θ χ r h hS ht hf
  exact Conjectures.Bsd.SeedTests.Window.CellTests.radial h hS ht hf


