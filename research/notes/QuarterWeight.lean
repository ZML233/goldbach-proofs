import QuarterSharpStandalone

namespace QuarterFifth.Wide
open Finset Filter Switch ArithmeticFunction
open scoped Classical

/-- Excess prime factors in the cofactor r after switching out q. -/
noncomputable def excess (N : ℕ) : ℕ :=
  ∑ x ∈ rest N, (cardFactors x.2 - 1 : ℕ)

theorem excess_split (N : ℕ) :
    excess N = (layerCount N 3).card + 2 * (layerCount N 4).card := by
  unfold excess layerCount
  rw [two_mul]
  simp only [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨q,r⟩ hx
  have hp := (mem_sdiff.mp hx).1
  obtain ⟨hl,hu⟩ := product_range hp
  simp only [products, mem_filter, mem_product, mem_Icc] at hp
  obtain ⟨⟨_,⟨hr,_⟩⟩,hq,_⟩ := hp
  have he : cardFactors (q*r) = 1 + cardFactors r := by
    rw [cardFactors_mul hq.ne_zero (by omega), cardFactors_apply_prime hq]
  change cardFactors r - 1 = (if cardFactors (q*r) = 3 then 1 else 0) +
    ((if cardFactors (q*r) = 4 then 1 else 0) + (if cardFactors (q*r) = 4 then 1 else 0))
  split_ifs <;> omega

/-- Unconditional reduction to a single weighted estimate, retaining all P2. -/
theorem weighted_lower :
    ∀ᶠ N : ℕ in atTop, Even N →
      1.62186 * theta N + (layerCount N 4).card ≤
        ((pairs N).card : ℝ) + (marked N).card + (layerCount N 2).card + excess N := by
  filter_upwards [clean_lower] with N h he
  have hr : (rest N).card + (marked N).card = (products N).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have eq : (clean N).card + (layerCount N 4).card =
      (pairs N).card + (marked N).card + (layerCount N 2).card + excess N := by
    rw [excess_split]
    have := Switch.partition N
    have := split_rest N
    omega
  have hh := congrArg (fun k : ℕ => (k : ℝ)) eq
  push_cast at hh
  linarith only [hh,h he]
end QuarterFifth.Wide
#print axioms QuarterFifth.Wide.excess_split
#print axioms QuarterFifth.Wide.weighted_lower
