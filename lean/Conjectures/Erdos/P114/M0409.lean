import Conjectures.Erdos.P114.M0400
noncomputable section
open Polynomial MeasureTheory Set
open scoped ENNReal
namespace EHP
theorem polynomial_weighted_length_lt_top (p B : ℂ[X]) (hn : 0 < p.natDegree) :
    (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) < ∞ := by
  obtain ⟨C, hC⟩ := ((isCompact_lemniscate p hn).image (B.continuous.norm.pow 2)).bddAbove
  have hle : (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) ≤
      ∫⁻ _ in lemniscate p, ENNReal.ofReal C ∂(μH[1] : Measure ℂ) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (isClosed_lemniscate p).measurableSet] with z hz
    exact ENNReal.ofReal_le_ofReal (hC ⟨z, hz, rfl⟩)
  apply hle.trans_lt
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (length_lt_top p hn)
end EHP
