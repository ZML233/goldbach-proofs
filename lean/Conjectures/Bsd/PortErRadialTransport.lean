import Mathlib

/-
Ported from the openai/math library (Apache-2.0 license),
lean/OAI/NumberTheory/RankCircuits/Analytic/HW/Radial.lean (Continued.eq, Estimate.transfer).
Modifications: definitions inlined into a single self-contained statement, proof restructured
for toolchain 4.36 and current Mathlib.
-/

theorem Conjectures.Bsd.PortErRadialTransport : (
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
    let IsC : WeierstrassCurve ℚ → (ℂ → ℂ) → (ℂ → ℂ) → Prop := fun E L Λ =>
      IsL E L ∧ Differentiable ℂ Λ ∧
      (∃ N : ℕ, 0 < N ∧ ∀ s : ℂ, 0 < s.re →
        Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
      (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s)
    let RankBound : WeierstrassCurve ℚ → Prop := fun E =>
      ∀ L : ℂ → ℂ, IsL E L → ∃ a : ℕ, analyticOrderAt L 1 = a ∧ (Module.rank ℤ E.toAffine.Point) ≤ a
    let EllipticRH : WeierstrassCurve ℚ → Prop := fun E =>
      ∀ L Λ : ℂ → ℂ, IsC E L Λ → ∀ s : ℂ, Λ s = 0 → s.re = 1
    let Radial : WeierstrassCurve ℚ → Prop := fun E =>
      ∃ L : ℂ → ℂ, Euler E L ∧
        (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s ∧ L s ≠ 0) ∧
        ∀ r : ℕ, (r : Cardinal) ≤ (Module.rank ℤ E.toAffine.Point) →
          ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            c < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic → Radial E → ∀ L : ℂ → ℂ, IsL E L →
     (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧ (∀ r : ℕ, (r : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
        ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          c < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re)
) := by
  intro lf IsL Euler IsC RankBound EllipticRH Radial E _ hR L hL
  obtain ⟨L0, hE0, hd, hr⟩ := hR
  obtain ⟨hdiff, hEu⟩ := hL
  have hopen : ∀ c : ℝ, IsOpen {s : ℂ | c < s.re} := fun c =>
    isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {s : ℂ | (1 : ℝ) < s.re} :=
    convex_halfSpace_gt Complex.reCLM.isLinear 1
  have han0 : AnalyticOnNhd ℂ L0 {s : ℂ | (1 : ℝ) < s.re} :=
    DifferentiableOn.analyticOnNhd (fun s hs => (hd s hs).1.differentiableWithinAt) (hopen 1)
  have han : AnalyticOnNhd ℂ L {s : ℂ | (1 : ℝ) < s.re} :=
    fun z _ => hdiff.analyticAt z
  have hnear : L0 =ᶠ[nhds (2 : ℂ)] L := by
    filter_upwards [(hopen (3 / 2)).mem_nhds (show (3 / 2 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
      using (hE0 z hz).unique (hEu z hz)
  have heq : ∀ s : ℂ, 1 < s.re → L0 s = L s := fun s hs =>
    han0.eqOn_of_preconnected_of_eventuallyEq han hconv.isPreconnected
      (show (1 : ℝ) < (2 : ℂ).re by norm_num) hnear hs
  refine ⟨fun s hs => by rw [← heq s hs]; exact (hd s hs).2, ?_⟩
  intro r hrk c hc
  filter_upwards [hr r hrk c hc, self_mem_nhdsWithin] with x hx hpos
  have hre : 1 < (1 + (x : ℂ)).re := by simpa using (show 0 < x from hpos)
  have hev : L =ᶠ[nhds (1 + (x : ℂ))] L0 :=
    ((hopen 1).eventually_mem hre).mono fun y hy => (heq y hy).symm
  rw [hev.deriv_eq, hev.self_of_nhds]
  exact hx
