import Conjectures.Goldbach.BuchstabD1aMultibandL4.Reduction
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Low.Control
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Low.Counting
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Alt.Closed
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Sum

/- SPDX-License-Identifier: Apache-2.0
The logarithmic count argument adapts BuchstabD1aMultibandL2c/Low/Logged.lean
by the Goldbach-Proofs contributors. The fifth band contributes a single
new negative moment before comparison with the number of good primes.
-/
noncomputable section
namespace L4Study
open Finset Filter L2c07 L2c07.Ordered
open scoped Classical

private theorem single (N x : ℕ) :
    T [(0.3328,0.36)] N x = ((L4Occ.E N x).card:ℝ) := by
  have h (S : Finset ℕ) : (tuples [S]).card = S.card := by
    have ht := tuples_card (F:=fun _ : Unit => S)
      (fun {_ _} h => False.elim (h (Subsingleton.elim _ _))) () []
    have h₀ : (tuples []).card = 1 := by simp [tuples]
    simpa only [List.map_cons,List.map_nil,List.count_nil,Nat.sub_zero,h₀,one_mul] using ht
  rw [T,List.map_cons,List.map_nil,h]
  norm_num [sectionAt,L4Occ.E]

private theorem logged (N : ℕ) :
    avg N (L4Occ.net N) = avg N (score N) - 9 * count N [(0.3328,0.36)] := by
  unfold count avg
  rw [← mul_div_assoc,← sub_div,mul_sum,← sum_sub_distrib]
  refine congrArg (· / scale N) (sum_congr rfl fun p _ => ?_)
  rw [single,L4Occ.net]
  ring

theorem count_if_edge
    (hc : ∀ᶠ N : ℕ in atTop, Even N → L2c07.Ordered.count N [(0.3328,0.36)] ≤ 1.57) :
    CountBound := by
  intro η hη
  apply eventually_atTop.mp
  filter_upwards [L2cAlt.closed_root LFunction_eq_zero_re,
    L4Alt.closed_rows LFunction_eq_zero_re
      (L2cCurve.all_prices L2cCurve.expandBB LFunction_eq_zero_re) 0.00002 (by norm_num),
    hc,L4Occ.Pack.Dense.control EXBrick.SW613.L4.brick_ready,
    square_bound WangSieve.sing_half,eventually_gt_atTop 1]
      with N h₀ h₁ h₂ h₃ h₄ hn he
  have hpos := scale_pos WangSieve.sing_half hn
  have hl := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < N)
  have hb : 0 < scale N := by rw [← base_eq]; exact mul_pos hl hpos
  have lo : 48 * 4.270845 ≤ avg N (L4Occ.net N) := by
    rw [logged]
    linarith only [h₀ he,h₁ he,h₂ he,log_rows hn]
  have hlo : 48 * 4.270845 * H N ≤
      48 * (good N).card + 16000 * (squareCost N).card + L4Occ.penalty N := by
    apply (mul_le_mul_iff_right₀ hl).mp
    rw [mul_left_comm,base_eq]
    exact ((le_div_iff₀ hb).mp lo).trans (L4Occ.log_upper hn he)
  have hpen : L4Occ.penalty N / H N ≤ 81.65492 := h₃ he
  have hhi := (div_le_iff₀ hpos).mp hpen
  change (2566571/1000000-η) * theta N ≤ _
  rw [← scale_eq,good_eq]
  linarith only [hlo,hhi,h₄,hpos,mul_pos hη hpos]

end L4Study
end
