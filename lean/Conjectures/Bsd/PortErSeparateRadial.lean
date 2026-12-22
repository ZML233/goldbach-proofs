import Mathlib

/-
Ported from the openai/math library (Apache-2.0 license),
lean/OAI/NumberTheory/RankCircuits/Analytic/HW/Radial.lean (radial_iff_separate, Continued.eq,
Estimate.transfer). Copyright the openai/math authors. Changes: definitions inlined, proof
restated for toolchain 4.36 without the upstream structures.
-/

private theorem PortErSeparateRadial_eq {L L' : ℂ → ℂ}
    (hd : ∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s)
    (hd' : ∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L' s)
    (hnear : ∀ s : ℂ, 3 / 2 < s.re → L s = L' s) {s : ℂ} (hs : 1 < s.re) : L s = L' s := by
  have hopen : ∀ c : ℝ, IsOpen {s : ℂ | c < s.re} := fun c =>
    isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {s : ℂ | (1 : ℝ) < s.re} :=
    convex_halfSpace_gt Complex.reCLM.isLinear 1
  have ha : AnalyticOnNhd ℂ L {s : ℂ | (1 : ℝ) < s.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hd z hz).differentiableWithinAt) (hopen 1)
  have ha' : AnalyticOnNhd ℂ L' {s : ℂ | (1 : ℝ) < s.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hd' z hz).differentiableWithinAt) (hopen 1)
  have hnr : L =ᶠ[nhds (2 : ℂ)] L' := by
    filter_upwards [(hopen (3 / 2)).mem_nhds (show (3 / 2 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
      using hnear z hz
  exact ha.eqOn_of_preconnected_of_eventuallyEq ha' hconv.isPreconnected
    (show (1 : ℝ) < (2 : ℂ).re by norm_num) hnr hs

theorem Conjectures.Bsd.PortErSeparateRadial : (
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
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic → Iff (Radial E) (∀ r : ℕ, (r : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
      ∃ L : ℂ → ℂ, Euler E L ∧ (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s ∧ L s ≠ 0) ∧
        ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), c < (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) x)) := by
  intro lf IsL Euler IsC RankBound EllipticRH Radial E hE
  constructor
  · rintro ⟨L, hL, h, he⟩ r hr
    exact ⟨L, hL, h, he r hr⟩
  · intro h
    obtain ⟨L, hL, hn, -⟩ := h 0 (by simp)
    refine ⟨L, hL, hn, fun r hr => ?_⟩
    obtain ⟨L', hL', hn', he⟩ := h r hr
    have heq : ∀ s : ℂ, 1 < s.re → L s = L' s := fun s hs =>
      PortErSeparateRadial_eq (fun z hz => (hn z hz).1) (fun z hz => (hn' z hz).1)
        (fun z hz => (hL z hz).unique (hL' z hz)) hs
    intro c hc
    filter_upwards [he c hc, self_mem_nhdsWithin] with x hx hpos
    have hr1 : 1 < (1 + (x : ℂ)).re := by simpa using (show 0 < x from hpos)
    have hev : L =ᶠ[nhds (1 + (x : ℂ))] L' :=
      ((isOpen_lt continuous_const Complex.continuous_re).eventually_mem
        (show (1 + (x : ℂ)) ∈ {s : ℂ | (1 : ℝ) < s.re} from hr1)).mono fun y hy => heq y hy
    rw [hev.deriv_eq, hev.self_of_nhds]
    exact hx
