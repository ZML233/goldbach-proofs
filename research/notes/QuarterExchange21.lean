import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset
namespace QuarterFifth.Exchange21

/-- Each element of T is one copy of a triple. Each p has its own capacity. -/
theorem trim (T : Finset ℕ) (hit : ℕ → ℕ → Prop) [∀ p, DecidablePred (hit p)]
    (cap : ℕ → ℕ) (P : Finset ℕ) :
    ∃ U ⊆ T, (∀ p ∈ P, (U.filter (hit p)).card ≤ cap p) ∧
      T.card ≤ U.card + ∑ p ∈ P, ((T.filter (hit p)).card - cap p) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨T, Subset.rfl, by simp, by simp⟩
  | @insert p P hp ih =>
    obtain ⟨U, hu, good, loss⟩ := ih
    let k := (U.filter (hit p)).card - cap p
    obtain ⟨D, hd, hcard⟩ := exists_subset_card_eq
      (show k ≤ (U.filter (hit p)).card from Nat.sub_le _ _)
    have du : D ⊆ U := hd.trans (filter_subset _ _)
    refine ⟨U \ D, (sdiff_subset).trans hu, ?_, ?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · have eq : ((U \ D).filter (hit q)) = (U.filter (hit q)) \ D := by
          ext j
          simp only [mem_filter,mem_sdiff]
          tauto
        rw [eq, card_sdiff_of_subset hd, hcard]
        unfold k
        omega
      · exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (good q hq)
    · rw [sum_insert hp, card_sdiff_of_subset du, hcard]
      have h1 := card_le_card (filter_subset_filter (hit p) hu)
      have h2 := card_le_card du
      unfold k at *
      omega

/-- A constant plus all singleton marks is unchanged by the exchange. -/
theorem invisible (c a b d : ℝ) :
    (c+a)+(c+b)+(c+d) = (c+a+b+d)+c+c := by linarith

theorem capacity : (0.07712 : ℝ)*0.574 < 0.044787 ∧
    (0.044787 : ℝ)*0.095 > 0.0042 := by norm_num

theorem obstruction {x u v z δ : ℝ} (hx : -0.0002 ≤ x)
    (loss : 2*δ - 0.0001 ≤ z - x) (step : 0.004 ≤ δ) :
    0.00736699 < z ∧ (u+3*δ)+(v-δ) ≥ u+v+0.008 := by
  constructor <;> linarith

#print axioms trim
#print axioms invisible
#print axioms capacity
#print axioms obstruction
end QuarterFifth.Exchange21
