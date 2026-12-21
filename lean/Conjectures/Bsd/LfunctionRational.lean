import Conjectures.Bsd.LfunctionRational.Part106
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

open Filter Topology

theorem Conjectures.Bsd.LfunctionRational : (by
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
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃! L : ℂ → ℂ, IsLFunction E L) := by
  intro localFactor IsLFunction E hE
  obtain ⟨L, _, hcomp⟩ := OAI.NumberTheory.RankCircuits.LT.modularity.completion E hE
  refine ⟨L, hcomp.1, fun L' hL' => ?_⟩
  have ha : AnalyticOnNhd ℂ L' Set.univ := fun z _ => hL'.1.analyticAt z
  have hb : AnalyticOnNhd ℂ L Set.univ := fun z _ => hcomp.1.1.analyticAt z
  have heq : Set.EqOn L' L Set.univ := by
    refine ha.eqOn_of_preconnected_of_frequently_eq hb isPreconnected_univ (Set.mem_univ (2 : ℂ)) ?_
    have hw : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 3 / 2 < s.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
    exact (hw.filter_mono nhdsWithin_le_nhds).frequently.mono fun s hs =>
      (hL'.2 s hs).unique (hcomp.1.2 s hs)
  exact funext fun z => heq (Set.mem_univ z)
