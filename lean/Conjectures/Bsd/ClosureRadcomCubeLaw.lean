import Mathlib
import Conjectures.Bsd.ClosureExportTowerBridge
import Conjectures.Bsd.ClosureRadcomCubeLaw.EllCube

/-!
Ported and adapted from openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
Apache-2.0 License), OAI/NumberTheory/BSD/RADCOM/EC/*, adapted to
Conjectures.Bsd.SeedEcTower and toolchain v4.36.0.
-/

open CategoryTheory Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.AG Conjectures.Bsd.SeedEcTower.AG.Space

theorem Conjectures.Bsd.ClosureRadcomCubeLaw : (Conjectures.Bsd.SeedEcTower.CubeLaw) := by
  refine ⟨?_⟩
  intro E A _ _ Y x y z
  have h := Curve.Triple.four_walls x y z
  have h₁ := Curve.Triple.four_walls x y 0
  have h₂ := Curve.Triple.four_walls x z 0
  have h₃ := Curve.Triple.four_walls y z 0
  dsimp only at h h₁ h₂ h₃
  simp only [add_zero, sub_zero, Curve.pic_theta_zero] at h₁ h₂ h₃
  rw [E.pic_poincare, E.pic_poincare, E.pic_poincare, ← add_assoc x]
  linear_combination (norm := abel) h₁ + h₂ + h₃ - h
