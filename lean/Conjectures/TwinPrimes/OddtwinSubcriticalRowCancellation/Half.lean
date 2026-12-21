import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.RowDefs
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Full
import Conjectures.Goldbach.DswCubic.Prop26Bridge

namespace SubRow

open Finset Hat SubRectSelected EightSecondProof
open scoped Classical

private lemma upper_one (n : ℕ) (m : Multiset ℕ)
    (hmin : ∀ j ∈ m, 263 / 1000 ≤ (j : ℝ) / n)
    (S : Finset ↥(mLabels m)) (hpos : 0 < mass n m S) (hlt : mass n m S < 526 / 1000) :
    S.card = 1 := by
  have hbound : (S.card : ℝ) * (263 / 1000) ≤ mass n m S := by
    calc
      _ = ∑ _x ∈ S, (263 / 1000 : ℝ) := by rw [sum_const, nsmul_eq_mul]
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
private lemma upper_eq (n : ℕ) (hn : 0 < n) (m : Multiset ℕ) (hm : m.sum = n)
    (hmin : ∀ j ∈ m, 263 / 1000 ≤ (j : ℝ) / n) :
    marks upper n m = sel (selWt upper) (1 / 2) n m := by
  unfold marks raw sel
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : mass n m S ∈ upper
  · have htotal : mass n m Sᶜ + mass n m S = 1 := by
      unfold mass
      rw [sum_compl_add_sum]
      exact DswCubicOT.RoughDiscrepancy.sum_partWeight hn hm
    have hlo : 19 / 40 ≤ mass n m S := hS.1
    have hhi : mass n m S ≤ 1 / 2 := hS.2
    have h₁ := upper_one n m hmin S
      (by linarith only [hlo]) (by linarith only [hhi])
    have h₂ := upper_one n m hmin Sᶜ
      (by linarith only [htotal, hhi]) (by linarith only [htotal, hlo])
    rw [ite_eq_left hS, ite_eq_left hhi, selWt, ite_eq_left hS, h₁, h₂, mul_comm]
  · simp only [selWt, ite_eq_right hS, mul_zero, ite_self]

lemma half (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (i : ℕ) (hi : 2400 ≤ i) (hi' : i ≤ 2649) :
    Hat.Vanish (F := F) (row i upper) := by
  refine SubRow.switched F h2 i hi (by omega) upper (263/1000)
    (by norm_num) (by norm_num) ?_ ?_ upper_eq
  · have hle : (i : ℝ) ≤ 2649 := by exact_mod_cast hi'
    linarith only [hle]
  · intro t ht
    exact ⟨le_trans (by norm_num : (6:ℝ)/25 ≤ 19/40) ht.1, ht.2⟩

end SubRow
