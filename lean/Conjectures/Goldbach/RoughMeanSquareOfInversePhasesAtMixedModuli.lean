import Conjectures.Goldbach.RoughMeanSquareOfInversePhasesAtMixedModuli.Square
import Conjectures.Goldbach.RoughMeanSquareOfInversePhasesAtMixedModuli.Estimate
open Mixed Finset
open scoped ComplexConjugate
set_option maxHeartbeats 1500000 in

theorem Conjectures.Goldbach.RoughMeanSquareOfInversePhasesAtMixedModuli : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q N X W : ℕ) (U : Finset (ℕ × ℕ × ℕ)) (A : ℕ × ℕ × ℕ → ℕ → ℂ),
    1 ≤ q → 1 ≤ N → 1 ≤ X → 1 ≤ W → q.Coprime N →
    (∀ u ∈ U, 1 ≤ u.1 ∧ u.1 ≤ X ∧ 1 ≤ u.2.1 ∧ 1 ≤ u.2.2) →
    (∀ u ∈ U, ‖A u 1‖ + (∑ d ∈ Finset.Ico 1 W, ‖A u (d+1) - A u d‖) ≤ 1) →
    let D := fun u v : ℕ × ℕ × ℕ =>
      Nat.dist (u.2.2 * v.2.1 * v.1) (v.2.2 * u.2.1 * u.1)
    let F := fun (u : ℕ × ℕ × ℕ) (d : ℕ) =>
      let r := u.1 * q
      let z := ((u.2.1 * d : ℕ) : ZMod r)
      if Nat.Coprime (u.2.1 * d) r then
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((N * u.2.2 * z⁻¹.val : ℕ) : ℂ) / (r : ℂ))
      else 0
    (∑ d ∈ Finset.Icc 1 W, ‖∑ u ∈ U, A u d * F u d‖^2) ≤
      C * ((q : ℝ) * (X : ℝ))^ε *
      ∑ u ∈ U, ∑ v ∈ U, ((X : ℝ) * Real.sqrt q +
        (W : ℝ) * (Nat.gcd (D u v) q : ℝ) / (q : ℝ))) := by
  intro ε hε
  let t := ε/6
  have ht : 0 < t := by unfold t;positivity
  obtain ⟨C,hC,B⟩ := BettinChandee.divisor_bound t ht
  have hf : 0 < factor C t := by unfold factor;positivity
  refine ⟨3*factor C t,by positivity,?_⟩
  intro q N X W U A hq _ hX hW hc hU hA D F
  have E : 6*t = ε := by unfold t;ring
  refine (expandBound U (fun u d => A u d * wave q N u d) W).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro u hu
  rw [mul_sum]
  apply sum_le_sum
  intro v hv
  change ‖∑ d ∈ Icc 1 W, A u d * wave q N u d * conj (A v d * wave q N v d)‖ ≤
    3*factor C t*((q:ℝ)*X)^ε * rhs q X W u v
  rw [mul_assoc (3:ℝ) _ (((q:ℝ)*X)^ε),mul_assoc (3:ℝ)]
  have hR : 0 ≤ rhs q X W u v := by unfold rhs;positivity
  apply applyAbel hW hq (hU u hu).1 (hU v hv).1 (hA u hu) (hA v hv) (by positivity)
  intro p r n hn
  rw [← E]
  exact short hC ht B hq hX hc (hU u hu).1 (hU u hu).2.1
    (hU v hv).1 (hU v hv).2.1 p r n hn
