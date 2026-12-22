import Mathlib
import Conjectures.Bsd.LfunctionRational

/- Port of localFactor_reg from openai/math (Apache-2.0),
   lean/OAI/NumberTheory/RankCircuits/Analytic/HW/Local.lean, via the ported module. -/

theorem Conjectures.Bsd.PortErLocalFactorRegular : (
by
  classical
  exact
    let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    ∀ (E : WeierstrassCurve ℚ) (p : Nat.Primes) (s : ℂ), 1 ≤ s.re →
     AnalyticAt ℂ (fun z => lf E z p) s ∧ lf E s p ≠ 0) := by
  classical
  dsimp only
  intro E p s hs
  exact OAI.NumberTheory.RankCircuits.HW.localFactor_reg E p hs
