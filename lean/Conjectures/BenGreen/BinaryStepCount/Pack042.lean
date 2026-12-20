import Conjectures.BenGreen.BinaryStepCount.Pack070
import Conjectures.BenGreen.BinaryStepCount.Pack071
import Conjectures.BenGreen.BinaryStepCount.Pack072

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/LocalToProductWitness.lean
section
open scoped BigOperators
namespace Green17
open Classical
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2400 in
theorem ternary_correlation_productWitness_of_swapInverse
    (hinv : ∀ q : ℝ, 0 < q → SwapBandInverse q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ l d μ : ℝ, 0 < l ∧ l < 1 ∧ 0 < d ∧ 0 < μ ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (f g h : (I → Sym3) → ℂ),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        μ ≤ ∑ b : BernoulliRestriction I Sym3,
          if hasWordProductOverlap symUniform (maskSlice (fun i => b.1 i = true) f b.2) d
          then bernoulliRestrictionMass l symUniform b else 0 := by
  obtain ⟨a,ha,ha1,H⟩ := ternary_correlation_to_restricted_swap
  let τ := ε^128
  have hτ : 0 < τ := pow_pos hε _
  obtain ⟨l,d,μ,hl,hla,hd,hμ,Hw⟩ :=
    optionExpectedSwap_productWitness τ a hτ ha ha1.le (hinv _ (by positivity))
  refine ⟨l,d,μ,hl,hla.trans_lt ha1,hd,hμ,?_⟩
  intro I _ _ f g h hf hg hh hcor
  have hswap : τ ≤ optionExpectedSwap a symUniform f := by
    rw [← ternary_restricted_swap_eq_optionExpectedSwap]
    exact (pow_le_pow_left₀ hε.le hcor 128).trans (H f g h hf hg hh)
  exact Hw (I := I) (S := Sym3) symUniform f (fun _ _ => by norm_num [symUniform])
    (by intro i; simp [symUniform,Sym3]) hf hswap

end Green17
end
