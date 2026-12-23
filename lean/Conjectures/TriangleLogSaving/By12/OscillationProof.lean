import Conjectures.TriangleLogSaving.By12.Estimate
import Conjectures.TriangleLogSaving.By12.Ordered
import Conjectures.TriangleLogSaving.By12.CancelBound

namespace BY
open Finset

theorem oscillation_from_sieve (hs : Sieve) : Oscillation := by
  intro c η hc he hh r ε hε
  obtain ⟨t,ht,K,hK⟩ := Estimate.threshold r ε hε
  obtain ⟨N,hN⟩ := can_cancel hs c η hc he hh t ht
  refine ⟨N,K,?_⟩
  intro n k hn hk hv
  obtain ⟨R,hR,hfit,hcanc⟩ := hN n k hn hv
  have hF : 0 < ((F n k).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (powersetCard_nonempty.mpr hv.2.2.2.2))
  refine lt_of_le_of_lt (ordered_bound hv.2.2.2.2 r) ?_
  have h := mul_lt_mul_of_pos_left (hK n k hk R hR hfit (hcanc r)) hF
  rw [sizeD, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm r k,
    ← mul_assoc, mul_comm _ ε] at h
  exact h
end BY
