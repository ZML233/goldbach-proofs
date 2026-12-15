import QuarterJoint

namespace QuarterFifth.Recovery
open Finset

/-- Above the roughness cutoff only the prime output is screened.
    Cost of changing one odd local factor. -/
theorem hybrid_local {p : ℝ} (hp : 2 < p) :
    2/(p-2) - 1/(p-1) = p/((p-2)*(p-1)) := by
  have h : p - 2 ≠ 0 := by linarith
  have k : p - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Diagonal quadratic form with the normalization of a square sieve. -/
theorem diagonal_floor (T : Finset ℕ) (h y : ℕ → ℝ) (G : ℝ)
    (hp : ∀ i ∈ T, 0 < h i) (hg : 0 < G)
    (hs : T.sum h = G) (hy : T.sum y = 1) :
    1/G ≤ ∑ i ∈ T, (y i)^2 / h i := by
  have hi : ∀ i ∈ T, 2/G * y i - 1/G^2 * h i ≤ (y i)^2 / h i := by
    intro i hit
    have hpos := hp i hit
    field_simp
    nlinarith only [sq_nonneg (G*y i - h i)]
  have H := sum_le_sum hi
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hy, hs] at H
  refine le_trans (le_of_eq ?_) H
  field_simp
  ring

/-- A cofactor with prime factors at least s cannot contain six
    factors if s^6 exceeds its cap. -/
theorem cofactor_cap (s m : ℕ) (hs : m < s^6) (T : Finset ℕ)
    (ht : T.card = 6) (hl : ∀ p ∈ T, s ≤ p) : ¬ T.prod id ≤ m := by
  have H : (∏ _p ∈ T, s) ≤ T.prod id := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p hp => hl p hp)
  rw [prod_const,ht] at H
  exact not_le.mpr (hs.trans_le H)

theorem hybrid_budget {triples odd evenBand rest b : ℝ}
    (ht : triples ≤ 0.0239*b) (ho : odd ≤ 0.0017*b)
    (he : evenBand ≤ 0.0214*b) (hr : rest ≤ 0.00268998*b) :
    triples + odd + evenBand + rest ≤ 0.04968998*b := by
  linarith

end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.hybrid_local
#print axioms QuarterFifth.Recovery.diagonal_floor
#print axioms QuarterFifth.Recovery.cofactor_cap
#print axioms QuarterFifth.Recovery.hybrid_budget
