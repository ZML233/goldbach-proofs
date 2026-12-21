import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillGauge
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.AHSpace

/- Positive Artin-Hasse gauge on the smaller disk for every odd prime.
   Adapted from PrimeGap186Kloosterman2Correlation.AHSpace after
   gfhdhytghd and Google DeepMind formal-papers, Apache-2.0. -/
open Dwork
noncomputable section
namespace Kl3Mill.AH
open DworkSpace
open Dwork.Birch.AH (expD euler_expD norm_expD_sub_one)

variable (p : ℕ) [Fact p.Prime]

private lemma norm_sum_potential (hp : 3 ≤ p) :
    ‖∑ i : Fin 3, potential p (rho p) i‖ < ‖dworkGamma p‖ := by
  refine lt_of_le_of_lt ?_ (margin hp)
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    (fun i _ => norm_potential_le hp le_rfl i)

def h : Linear.X p := expD (∑ i : Fin 3, potential p (rho p) i)

theorem norm_h_sub_one (hp : 3 ≤ p) : ‖h p - 1‖ < 1 :=
  norm_expD_sub_one (norm_sum_potential p hp)

theorem euler_h (hp : 3 ≤ p) (i : Fin 3) :
    eulerOp i (h p) = etaTail ((rho_le_B p).trans_lt
      (dworkB_le_p_mul_dworkC.trans_lt DworkSpace.p_mul_dworkC_lt)) i * h p := by
  rw [h, euler_expD i (norm_sum_potential p hp), map_sum, Finset.sum_eq_single i]
  · rw [euler_potential hp le_rfl ((rho_le_B p).trans_lt
      (dworkB_le_p_mul_dworkC.trans_lt DworkSpace.p_mul_dworkC_lt))]
  · exact fun j _ hji => euler_potential_ne hp le_rfl hji.symm
  · exact fun he => absurd (Finset.mem_univ i) he

theorem gauge (hp : 3 ≤ p) : Linear.Gauge (h p) := by
  intro i f
  rw [Linear.linearOp_apply, Linear.op, twistedOp_restrict, twistedOp_apply, eulerOp_mul,
    euler_h p hp, etaElem_eq_add_tail, Units.val_one, Int.cast_one, one_smul, ← smul_mul_assoc]
  ring
end Kl3Mill.AH
end
