import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillAPI
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillAH
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillTheta
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillOrigin
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillOrbit

/- Rank-three system for all odd primes with the Frobenius and character
   normalizations of the verified Dwork trace theorem by Google DeepMind
   formal-papers, Apache-2.0. -/
noncomputable section
namespace Kl3Mill

def buildSeed (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) : MillSeed p where
  K := Linear.mat (AH.h p)
  theta := AH.theta p hp
  K_ode := Linear.mat_ode (AH.gauge p hp) (AH.norm_h_sub_one p hp)
  K_lower := fun {i j} hij => (Linear.mat_origin (AH.gauge p hp) (AH.norm_h_sub_one p hp)).1 hij
  K_diag := (Linear.mat_origin (AH.gauge p hp) (AH.norm_h_sub_one p hp)).2
  K_trace := fun {d m} hd hm => Linear.mat_trace (AH.gauge p hp) (AH.norm_h_sub_one p hp) hd hm
  D_theta := AH.D_theta p hp
  theta_coeff_zero := AH.theta_coeff_zero p hp
  prod_theta := fun {d m} hd hm => AH.prod_theta p hp hd hm

end Kl3Mill
end
