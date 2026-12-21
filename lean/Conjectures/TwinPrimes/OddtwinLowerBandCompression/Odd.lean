import Conjectures.TwinPrimes.OddtwinLowerBandCompression.Defs
import Conjectures.Goldbach.DswCubic.Prop26Bridge

namespace Compress

open Finset Hat LowerRectSelected EightSecondProof
open scoped Classical

private lemma card_one_of_mass (n : ℕ) (m : Multiset ℕ)
    (hmin : ∀ j ∈ m, 3 / 10 ≤ (j : ℝ) / n)
    (S : Finset ↥(mLabels m)) (hpos : 0 < mass n m S) (hlt : mass n m S < 3 / 5) :
    S.card = 1 := by
  have hbound : (S.card : ℝ) * (3 / 10) ≤ mass n m S := by
    calc
      _ = ∑ _x ∈ S, (3 / 10 : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ mass n m S := by
        unfold mass
        refine sum_le_sum fun x _ => ?_
        exact hmin x.1.1 (Multiset.count_pos.mp
          ((Nat.zero_le _).trans_lt ((mem_mLabels m x.1).mp x.2)))
  have htwo : (S.card : ℝ) < 2 := by linarith only [hbound, hlt]
  have htwo' : S.card < 2 := by exact_mod_cast htwo
  have hne : S.card ≠ 0 := by
    intro h
    rw [card_eq_zero.mp h] at hpos
    simp [mass] at hpos
  omega

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
lemma high_eq (c : ℝ) (n : ℕ) (hn : 0 < n) (m : Multiset ℕ) (hm : m.sum = n)
    (hmin : ∀ j ∈ m, 3 / 10 ≤ (j : ℝ) / n) :
    B c high n m = sel (φ c) (1 / 2) n m := by
  unfold B raw sel
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : mass n m S ∈ high
  · have htotal : mass n m Sᶜ + mass n m S = 1 := by
      unfold mass
      rw [sum_compl_add_sum]
      exact DswCubicOT.RoughDiscrepancy.sum_partWeight hn hm
    have hlo : 42 / 100 ≤ mass n m S := hS.1
    have hhi : mass n m S < 19 / 40 := hS.2
    have hmid : mass n m S ≤ 1 / 2 := by linarith only [hhi]
    have h₁ := card_one_of_mass n m hmin S
      (by linarith only [hlo]) (by linarith only [hhi])
    have h₂ := card_one_of_mass n m hmin Sᶜ
      (by linarith only [htotal, hhi]) (by linarith only [htotal, hlo])
    rw [if_pos hS, if_pos hmid, φ, if_pos hS, h₁, h₂, mul_comm]
  · simp only [φ, if_neg hS, mul_zero, ite_self]

end Compress
