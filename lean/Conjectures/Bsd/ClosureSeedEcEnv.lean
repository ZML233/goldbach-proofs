import Mathlib

noncomputable section

namespace Conjectures.Bsd.SeedECEnv

open WeierstrassCurve

def shortCurve (a b : ℤ) : WeierstrassCurve ℤ := ⟨0, 0, 0, a, b⟩

def curveTrace (W : WeierstrassCurve ℤ) (p : Nat.Primes) : ℤ :=
  (p.val : ℤ) + 1 - Nat.card ((W.map (Int.castRingHom (ZMod p.val))).toAffine.Point)

structure Env where
  r : ℕ
  r_pos : 0 < r
  rad : ℤ
  rad_ne : rad ≠ 0
  bad : Finset Nat.Primes
  ell : Nat.Primes
  ell_large : 11 ≤ ell.val
  C : ℕ
  C_large : 100 ≤ C
  bad_le : ∀ p ∈ bad, p.val ≤ C
  θ : Nat.Primes → ℝ
  flip : Nat.Primes → Bool

def Env.Untwisted (E : Env) : Prop := E.rad = 1

def Env.angle (E : Env) (p : Nat.Primes) : ℝ :=
  if E.flip p then E.θ p + Real.pi else E.θ p

structure Matches (E : Env) (W : WeierstrassCurve ℤ) (r : ℕ) : Prop where
  rank_or : r = 0 ∨ (r = E.r ∧ E.Untwisted)
  cos : ∀ p, p ∉ E.bad →
    2 * Real.sqrt p.val * Real.cos (E.angle p) = (curveTrace W p : ℝ)

abbrev Env.Matches (E : Env) (W : WeierstrassCurve ℤ) (r : ℕ) : Prop :=
  Conjectures.Bsd.SeedECEnv.Matches E W r

def Admissible (W : WeierstrassCurve ℤ) : Prop :=
  W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 ∧ W.Δ ≠ 0

def Existence : Prop :=
  ∀ W : WeierstrassCurve ℤ, Admissible W → ∀ r : ℕ,
    ∀ P : Fin r → (W.map (Int.castRingHom ℚ)).toAffine.Point, LinearIndependent ℤ P →
    ∃ E : Env, E.Matches W r

end Conjectures.Bsd.SeedECEnv

namespace Conjectures.Bsd

theorem ClosureSeedEcEnv (a b d : ℤ) (h : d = 1 + 16*a + 64*b) :
    ((d : ℂ)^2 / 8)^2 = ((d : ℂ)/4)^3 + ((d : ℂ)^2 * a) * ((d : ℂ)/4) + ((d : ℂ)^3 * b) := by
  have hc : (d : ℂ) = 1 + 16*a + 64*b := by exact_mod_cast h
  linear_combination (d : ℂ)^3 / 64 * hc

end Conjectures.Bsd
