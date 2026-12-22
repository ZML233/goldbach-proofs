import Mathlib

/-
Ported from the openai/math library (Apache-2.0 license), file
lean/OAI/NumberTheory/RankCircuits/Analytic/HW/Radial.lean (Continued.eq and helpers).
Copyright the openai/math authors. Modifications: definitions inlined into a single
self-contained statement, adapted to toolchain 4.36 and current Mathlib.
-/

theorem Conjectures.Bsd.PortErEulerHalfplaneGlue : (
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
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L G : ℂ → ℂ, Euler E L → Euler E G →
      (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s ∧ DifferentiableAt ℂ G s) →
      ∀ s : ℂ, 1 < s.re → L s = G s
) := by
  classical
  intro lf IsL Euler E _ L G hL hG hd s hs
  have ho : IsOpen {s : ℂ | (1 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have ho2 : IsOpen {s : ℂ | (3 / 2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ {s : ℂ | (1 : ℝ) < s.re} :=
    convex_halfSpace_gt Complex.reCLM.isLinear 1
  have aL : AnalyticOnNhd ℂ L {s | (1 : ℝ) < s.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hd z hz).1.differentiableWithinAt) ho
  have aG : AnalyticOnNhd ℂ G {s | (1 : ℝ) < s.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hd z hz).2.differentiableWithinAt) ho
  have hnear : L =ᶠ[nhds (2 : ℂ)] G := by
    filter_upwards [ho2.mem_nhds (show (3 / 2 : ℝ) < (2 : ℂ).re by norm_num)] with z hz using
      (hL z hz).unique (hG z hz)
  exact aL.eqOn_of_preconnected_of_eventuallyEq aG hc.isPreconnected
    (show (1 : ℝ) < (2 : ℂ).re by norm_num) hnear hs
