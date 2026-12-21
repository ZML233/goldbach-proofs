import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Price
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.LongTail
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.ACDone

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Combining short intervals, the finite list of analytic
certificates, and the uniform tail argument.
-/
namespace Neighbours.Sieve

lemma Run.threshold {a m : ℕ} (h : Run a (m+1)) :
    (cardH m:ℝ)/8000 ≤ topLog a m := by
  have hb : 2^baseBits m ≤ a+m := by
    unfold baseBits
    split
    · rename_i hx
      simpa using h.large hx
    exact le_trans h.initial (Nat.le_add_right _ _)
  have ht := topLog_lb a m (baseBits m) hb
  rw [cardH,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [ht]

theorem Run.impossible {a k : ℕ} (h : Run a k) : False := by
  have hk := h.long
  cases k with
  | zero => omega
  | succ m =>
    obtain ⟨d,e,f,b,hc⟩ := cards18_324 m (by omega) h.finite
    exact exclude h (by omega) h.threshold hc

end Neighbours.Sieve
