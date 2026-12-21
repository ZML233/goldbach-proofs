import Mathlib

open Filter Topology

theorem Conjectures.Bsd.LfunctionUniqueRational : (by
  classical
  exact
    let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L₁ L₂ : ℂ → ℂ),
      IsLFunction E L₁ → IsLFunction E L₂ → L₁ = L₂) := by
  intro F IsL _ E _ L₁ L₂ h₁ h₂
  have ha : AnalyticOnNhd ℂ L₁ Set.univ := fun z _ => h₁.1.analyticAt z
  have hb : AnalyticOnNhd ℂ L₂ Set.univ := fun z _ => h₂.1.analyticAt z
  apply ha.eq_of_eventuallyEq hb (z₀ := 2)
  have hw : ∀ᶠ s : ℂ in 𝓝 (2:ℂ), 3/2 < s.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hw] with s hs
  exact (h₁.2 s hs).unique (h₂.2 s hs)
