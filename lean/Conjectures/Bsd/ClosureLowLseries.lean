import Mathlib
import Conjectures.Bsd.LfunctionRational
import Conjectures.Bsd.LfunctionUniqueRational
import Conjectures.Bsd.EulerProductRational

theorem Conjectures.Bsd.ClosureLowLseries : (by
  classical
  exact
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (L : ℂ → ℂ),
      (Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re →
          HasProd (fun p : Nat.Primes =>
            (letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
             ((E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))).eval₂
               (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L s)) →
      ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) := by
  intro E _ L hL s hs
  exact (hL.2 s hs).unique (Conjectures.Bsd.EulerProductRational E s hs)
