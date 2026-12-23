import Mathlib
import Conjectures.Bsd.ClosureRcAHwExistsShort
import Conjectures.Bsd.ClosureRadcomIndependentOfShort

open WeierstrassCurve in
theorem Conjectures.Bsd.ClosureLowShortBridge : (by
  classical
  exact
    let pointRank : WeierstrassCurve ℚ → Cardinal.{0} := fun E => Module.rank ℤ E.toAffine.Point
    let localFactor : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let IsLFunction : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ Euler E L
    let Upper : Prop :=
      ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
        (∃! L : ℂ → ℂ, IsLFunction E L) ∧
        ∀ L : ℂ → ℂ, IsLFunction E L →
          (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
          ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal)
    let weier : ℤ → ℤ → WeierstrassCurve ℚ := fun a b =>
      (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ)
    let HasOrder : ℤ → ℤ → ℕ → Prop := fun a b k =>
      ∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧
        ∃ (c : WeierstrassCurve.VariableChange ℚ), c • E = weier a b ∧
          ∃ L : ℂ → ℂ, IsLFunction E L ∧ analyticOrderAt L 1 = (k : ℕ∞)
    let LowerShort : Prop :=
      ∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
        ∀ k : ℕ, 0 < k → HasOrder a b k →
          ∃ P : Fin k → (weier a b).toAffine.Point,
            ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0
    ((∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
        ∃ (a b : ℤ) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
          (c : WeierstrassCurve.VariableChange ℚ), c • E = weier a b) ∧
     (Upper → LowerShort →
        (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (L : ℂ → ℂ) (m : ℕ),
          IsLFunction E L → (m : ℕ∞) ≤ analyticOrderAt L 1 →
          ∃ P : Fin m → E.toAffine.Point,
            ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) ∧
        (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (L : ℂ → ℂ) (m : ℕ),
          IsLFunction E L → (m : ℕ∞) ≤ analyticOrderAt L 1 →
          (m : Cardinal) ≤ pointRank E)))) := by
  intro pointRank localFactor Euler IsLFunction Upper weier HasOrder LowerShort
  constructor
  · intro E hE
    obtain ⟨⟨a₁,a₂,a₃,a,b⟩,h₁,h₂,h₃,hΔ,c,hc⟩ :=
      Conjectures.Bsd.ClosureRcAHwExistsShort E
    change a₁ = 0 at h₁
    change a₂ = 0 at h₂
    change a₃ = 0 at h₃
    subst a₁ a₂ a₃
    refine ⟨a,b,?_,c,hc⟩
    intro heq
    apply hΔ
    simp only [Δ,b₂,b₄,b₆,b₈]
    linear_combination -16 * heq
  · intro upper short
    have transfer := Conjectures.Bsd.ClosureRadcomIndependentOfShort upper short
    constructor
    · intro E hE L m hL hm
      exact transfer E hE L hL m hm
    · intro E hE L m hL hm
      obtain ⟨P,hP⟩ := transfer E hE L hL m hm
      have hi : LinearIndependent ℤ P := Fintype.linearIndependent_iff.mpr (by
        intro v hv i
        exact congrFun (hP v (by rw [hv]; simp)) i)
      simpa using hi.cardinal_le_rank
