import Conjectures.Goldbach.BuchstabD1aMultibandL4.Low.Tile
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Low.Total

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, BuchstabD1a1717GrhThreshold and
BuchstabD1aMultibandL1 at aad9fe7. Adapted from L2c (d48a8dcf) for a fifth marked band and its reward.
-/
section
open Filter LC4 Finset
namespace L4Occ.Pack.Dense
theorem per_pattern (hb : EXBrick.SW613.L4.brickReady 6.594) {d : ℕ} (hd : 2 ≤ d) (hr : d+1 ≤ 11) (v : List ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (coeff v:ℝ) * (targets d v N).card / WangSieve.H N ≤
      6.598 * ((fee d v:ℝ) / S) := by
  by_cases hc : coeff v = 0
  · simp [fee,hc]
  have hp : (0:ℝ) < coeff v := by exact_mod_cast Nat.pos_of_ne_zero hc
  let c := (659800000 / 100000000 : ℝ) * mass (slot d v) / ((v.map Nat.factorial).prod:ℝ)
  have h : c < 6.598 * ((fee d v:ℝ) / S) / (coeff v:ℝ) := by
    apply (lt_div_iff₀ hp).mpr
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left (price_lt d v hc)
      (by norm_num : (0:ℝ) < 6.598))
    dsimp [c]; ring
  obtain ⟨n,hn⟩ := normalized_bound
    hb hd hr v _ (sub_pos.mpr h)
  filter_upwards [eventually_ge_atTop n] with N hN hev
  rw [mul_div_assoc,mul_comm]
  apply (le_div_iff₀ hp).mp
  exact (hn N hN hev).trans_eq (add_sub_cancel ..)


end L4Occ.Pack.Dense

end

section
open Filter Finset LC4
namespace L4Occ.Pack.Dense

theorem control (hb : EXBrick.SW613.L4.brickReady 6.594) : ∀ᶠ N : ℕ in atTop, Even N →
    (∑ c ∈ patterns, (coeff c.2:ℝ) * (targets (c.1-1) c.2 N).card) / WangSieve.H N ≤
      81.65492 := by
  have h : ∀ᶠ N : ℕ in atTop, ∀ c ∈ patterns, Even N →
      (coeff c.2:ℝ) * (targets (c.1-1) c.2 N).card / WangSieve.H N ≤
        6.598 * ((fee (c.1-1) c.2:ℝ) / S) := by
    apply (eventually_all_finset _).mpr
    intro c hc
    obtain ⟨hl,hu,_⟩ := (enumeration.1 c.1 c.2).mp (List.mem_toFinset.mp hc)
    exact per_pattern hb (by omega) (by omega) c.2
  filter_upwards [h] with N hn he
  rw [Finset.sum_div]
  refine (sum_le_sum fun c hc => hn c hc he).trans ?_
  rw [← mul_sum, ← Finset.sum_div, ← Nat.cast_sum, paid]
  norm_num [S]


end L4Occ.Pack.Dense

end
