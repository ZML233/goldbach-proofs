import Mathlib
import Conjectures.Bsd.PortErOrderViaRadius
import Conjectures.Bsd.PortErRadialTransport
import Conjectures.Bsd.PortErRadialCardinalComparison
import Conjectures.Bsd.PortErSeparateRadial

theorem Conjectures.Bsd.ClosureUppRadialBridge : (by
  classical
  exact
    ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
    let pointRank : Cardinal.{0} := Module.rank ℤ E.toAffine.Point
    let localFactor : ℂ → Nat.Primes → ℂ := fun s p =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let Euler : (ℂ → ℂ) → Prop := fun L =>
      ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor s) (L s)
    let IsLFunction : (ℂ → ℂ) → Prop := fun L => Differentiable ℂ L ∧ Euler L
    let RankBound : Prop :=
      ∀ L : ℂ → ℂ, IsLFunction L → ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank ≤ (a : Cardinal)
    let Radial : Prop :=
      ∃ L : ℂ → ℂ, Euler L ∧
        (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s ∧ L s ≠ 0) ∧
        ∀ r : ℕ, (r : Cardinal) ≤ pointRank →
          ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            c < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re
    let Continued : (ℂ → ℂ) → Prop := fun L =>
      Euler L ∧ ∀ {s : ℂ}, 1 < s.re → DifferentiableAt ℂ L s
    let Estimate : (ℂ → ℂ) → ℕ → Prop := fun L r =>
      ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), c < x * (logDeriv L (1 + x)).re
    ((∀ (L : ℂ → ℂ) (a r : ℕ), IsLFunction L →
        analyticOrderAt L 1 = (a : ℕ∞) → Iff (Estimate L r) (r ≤ a)) ∧
     (Iff Radial (∀ r : ℕ, (r : Cardinal) ≤ pointRank →
        ∃ L : ℂ → ℂ, Continued L ∧ (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧ Estimate L r)) ∧
     (Radial → RankBound))) := by
  intro E hE pointRank localFactor Euler IsLFunction RankBound Radial Continued Estimate
  refine ⟨?_,?_,?_⟩
  · intro L a r hL horder
    have nz : ∃ s : ℂ, L s ≠ 0 := by
      by_contra! h
      apply ENat.coe_ne_top a
      exact horder.symm.trans (analyticOrderAt_eq_top.mpr (Filter.Eventually.of_forall h))
    obtain ⟨b,hb,ht⟩ := Conjectures.Bsd.PortErOrderViaRadius L hL.1 nz
    have e : b = a := ENat.coe_inj.mp (hb.symm.trans horder)
    subst b
    constructor
    · intro h
      by_contra! hn
      have hlt : (a : ℝ) < r := by exact_mod_cast hn
      obtain ⟨c,hac,hcr⟩ := exists_between hlt
      obtain ⟨x,hx,hx'⟩ := ((h c hcr).and (ht.eventually_lt_const hac)).exists
      exact (lt_asymm hx hx')
    · intro hr c hc
      exact ht.eventually_const_lt (hc.trans_le (by exact_mod_cast hr : (r : ℝ) ≤ a))
  · refine (Conjectures.Bsd.PortErSeparateRadial E hE).trans ?_
    constructor
    · intro h r hr
      obtain ⟨L,eu,hd,est⟩ := h r hr
      exact ⟨L,⟨eu,fun {_} hs => (hd _ hs).1⟩,fun s hs => (hd s hs).2,est⟩
    · intro h r hr
      obtain ⟨L,co,nz,est⟩ := h r hr
      exact ⟨L,co.1,fun s hs => ⟨co.2 hs,nz s hs⟩,est⟩
  · intro hrad L hL
    obtain ⟨nz,low⟩ := Conjectures.Bsd.PortErRadialTransport E hE hrad L hL
    obtain ⟨a,ha,ht⟩ := Conjectures.Bsd.PortErOrderViaRadius L hL.1
      ⟨2,nz 2 (by norm_num)⟩
    exact ⟨a,ha,Conjectures.Bsd.PortErRadialCardinalComparison E hE a _ ht low⟩
