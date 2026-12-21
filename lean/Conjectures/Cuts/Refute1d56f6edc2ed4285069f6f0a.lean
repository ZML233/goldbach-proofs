import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.NormNum

theorem Conjectures.Cuts.Refute1d56f6edc2ed4285069f6f0a : ¬ (by classical exact ∀ (f : ℕ → ℂ) (a : ℂ), HasProd f a → HasProd (fun n => (f n)⁻¹) a⁻¹) := by
  intro h
  let c : ℂ := 1 / 2
  have hc : c ≠ 0 := by norm_num [c]
  have hnorm : ‖c‖ < 1 := by
    rw [show c = (1 : ℂ) / 2 from rfl, norm_div, norm_one, Complex.norm_two]
    norm_num
  have hp : HasProd (fun _ : ℕ => c) 0 := by
    simp only [HasProd, Finset.prod_const]
    exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm).comp
      (Filter.tendsto_card_atTop_atTop (α := ℕ))
  have hz : HasProd (fun _ : ℕ => (1 : ℂ)) 0 := by
    simpa only [mul_inv_cancel₀ hc, zero_mul] using hp.mul (h _ _ hp)
  exact zero_ne_one (hz.unique hasProd_one)
