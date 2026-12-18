import QuarterRecovery

namespace QuarterFifth.Recovery
open Finset Filter

theorem clean_below_limit (c : ℝ) (hc : c < 4 * Real.log (3/2)) :
    ∀ᶠ N : ℕ in atTop, Even N → c * theta N ≤ Signed.mass N := by
  let d := (4 * Real.log (3/2) - c)/3
  have hd : 0 < d := by unfold d; linarith
  filter_upwards [QuarterFifth.count_lower d hd, Switch.negligible d hd] with N h hb he
  have heq : Signed.mass N + (Switch.bad N).card = (hits N).card := by
    unfold Signed.mass
    exact_mod_cast card_filter_add_card_filter_not (s := hits N) (fun p => Squarefree (N-p))
  specialize h he
  unfold theta at *
  unfold d at *
  linarith only [h,hb,heq]

theorem clean_decimal11 :
    ∀ᶠ N : ℕ in atTop, Even N → 1.62186043 * theta N ≤ Signed.mass N := by
  apply clean_below_limit
  have h := Real.sum_range_le_log_div (x := (1/5 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1 + (1/5 : ℝ)) / (1 - 1/5) = 3/2 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

#print axioms clean_decimal11
end QuarterFifth.Recovery
