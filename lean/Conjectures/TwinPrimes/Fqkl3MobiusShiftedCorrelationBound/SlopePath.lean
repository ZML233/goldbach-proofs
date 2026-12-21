import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.Contract
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.SlopeDisk
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.SlopeRadiusData
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.SlopeQRadius
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.DirectFrob

/- Assembly of the generalized rank-six slope and q-step descent, following
Kl3Mill's replacement-curve calculation and the approved
PrimeGap186Kloosterman2Correlation Radius/SixReduction development, Apache-2.0. -/
noncomputable section
namespace Kl3Mill
open Dwork Dwork.Birch

theorem path_ss {p d r s : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hd : 1 ≤ d)
    (hrs : (r = 17 ∧ s = 16) ∨ (r = 19 ∧ s = 18))
    (hunit : (r : PadicResField p)^2 * (r+2*(s : PadicResField p)) ≠ 0)
    {R : PosReal} (hR : 1 < R.1)
    (hrad : (R.pow (p^d)).1 = (p:ℝ) ^ (21 * (1 / ((p:ℝ)-1)) / (10*(r:ℝ))))
    (a b : ℂ_[p]) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (M : Matrix (Fin 6) (Fin 6) (TateDisk p R))
    (hdet : (M.map TateDisk.evalZero).det ≠ 0)
    (hode : Direct.Compatible hR (p^d) (by exact (Fact.out : p.Prime).two_le.trans (le_self_pow₀ (Fact.out : p.Prime).one_le (by omega))) M (pathG p r s (R.pow (p^d)) a b)) :
    IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
      (-((pathG p r s (R.pow (p^d)) a b).map (ofTateDiskField (p := p)
        (PosReal.one_lt_pow hR (Nat.pow_pos (Fact.out : p.Prime).pos)))))) := by
  refine semisimple_of_no_stable_Q (by decide) d hd hR _ M hdet hode ?_
  have hbig : 1 < (R.pow (p^d)).1 := PosReal.one_lt_pow hR (Nat.pow_pos (Fact.out : p.Prime).pos)
  rcases hrs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨hcoord, hu, hv⟩ := radius_data (p := p) (R := R.pow (p^d)) 8 (Or.inl rfl)
        (by simpa only using hrad)
    exact noStable_conn 8 ha hb hbig hcoord hu hv hunit
  · obtain ⟨hcoord, hu, hv⟩ := radius_data (p := p) (R := R.pow (p^d)) 9 (Or.inr rfl)
        (by simpa only using hrad)
    exact noStable_conn 9 ha hb hbig hcoord hu hv hunit

end Kl3Mill

