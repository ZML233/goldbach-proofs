import Conjectures.TwinPrimes.OddtwinElementaryKernelTransport.Defs
import Conjectures.TwinPrimes.OddtwinTriangularKernelIdentity

namespace ElementaryKernelTransport

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
lemma triangular (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (c k : ℝ) (step : ℕ → ℝ) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
    d c M M κ n s h - S c k step grid κ n s h =
      k * D κ n s h (flat n) (flat n) + adj step κ n s h := by
  exact Conjectures.TwinPrimes.OddtwinTriangularKernelIdentity F c k step κ n s h

end ElementaryKernelTransport
