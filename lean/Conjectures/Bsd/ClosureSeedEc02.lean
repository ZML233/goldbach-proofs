import Mathlib
import Conjectures.Bsd.ClosureSeedEc01b
import Conjectures.Bsd.ClosureRcAHwExistsShort

noncomputable section

namespace Conjectures.Bsd.SeedEC

def localFactor (E : WeierstrassCurve ℚ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

def IsLFunction (E : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)

def HasOrder (W : Curve) (a : ℕ) : Prop :=
  ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic)
    (u : WeierstrassCurve.VariableChange ℚ) (_ : u • E = W.weier ℚ)
    (L : ℂ → ℂ), IsLFunction E L ∧ analyticOrderAt L 1 = (a : ℕ∞)

def LowerShort : Prop :=
  ∀ (W : Curve) (a : ℕ), 0 < a → HasOrder W a →
    ∃ P : Fin a → W.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0

end Conjectures.Bsd.SeedEC

namespace Conjectures.Bsd

theorem ClosureSeedEc02 : (by
  classical
  exact
    ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
      ∃ (W : Conjectures.Bsd.SeedEC.Curve) (c : WeierstrassCurve.VariableChange ℚ),
        c • E = W.weier ℚ) := by
  intro E hE
  letI : E.IsElliptic := hE
  obtain ⟨W, h1, h2, h3, hd, c, hc⟩ := Conjectures.Bsd.ClosureRcAHwExistsShort E
  have he : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, h1, h2, h3]
    ring
  let W' : Conjectures.Bsd.SeedEC.Curve :=
    ⟨W.a₄, W.a₆, fun h => hd (by rw [he, h, mul_zero])⟩
  have hWeq : W = W'.integral := by
    ext <;> first | assumption | rfl
  refine ⟨W', c, ?_⟩
  rw [hc, hWeq]
  rfl

end Conjectures.Bsd
