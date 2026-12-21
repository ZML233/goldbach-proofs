import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillAPI
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.GroupRadius

/- Contract for grouping the rank-nine system along the orbit of its two
   Teichmüller coefficients. The iteration order follows Dwork.frobMatIter. -/
open Dwork Dwork.Birch Dwork.Birch.Split
noncomputable section
namespace Kl3Mill

def blockIter {p : ℕ} [Fact p.Prime] {R : PosReal} (hR : 1 < R.1) (q : ℕ)
    (M : Matrix I9 I9 (TateDisk p R)) :
    ℕ → (z : ℂ_[p]) → ‖z‖ ≤ 1 → Matrix I9 I9 ℂ_[p]
  | 0, _, _ => 1
  | n+1, z, hz => M.map (TateDisk.eval (z^(q^n)) (by
        rw [norm_pow]
        exact (pow_le_one₀ (norm_nonneg _) hz).trans hR.le)) * blockIter hR q M n z hz

structure GroupedNine {p r s : ℕ} [Fact p.Prime] (d : ℕ)
    (H : MillNine p r s) {R : PosReal} (hR : 1 < R.1) (a b : ℂ_[p]) where
  M : Matrix I9 I9 (TateDisk p R)
  grade : Graded wt9 ((p^d : ℕ) : ℂ_[p]) (M.map TateDisk.evalZero)
  quot : quotient * M = (H.Z ^ d).map (algebraMap ℂ_[p] (TateDisk p R)) * quotient
  ode : ∀ i j, TateDisk.D (M i j) +
      ((p^d : ℕ) : ℂ_[p]) • ∑ k, TateDisk.frob (p^d) (Nat.pow_pos (Fact.out : p.Prime).pos)
        (pathNine p r s (R.pow (p^d)) a b i k) * M k j =
      ∑ k, M i k * TateDisk.restrict (PosReal.le_pow hR.le (Nat.pow_pos (Fact.out : p.Prime).pos))
        (pathNine p r s (R.pow (p^d)) a b k j)
  iter : ∀ (m : ℕ) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1),
    blockIter hR (p^d) M m z hz = orbitNine (millC_gt p r) H.A a b z hz (d*m)

end Kl3Mill
end
