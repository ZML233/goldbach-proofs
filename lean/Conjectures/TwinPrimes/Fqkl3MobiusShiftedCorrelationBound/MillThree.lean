import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Matrix
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DworkGamma
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.WeightedBanach

/- The explicit companion from PrimeGap186Kloosterman2Correlation.Kl3Connection
   based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0. -/
open Dwork Dwork.Birch
noncomputable section
namespace Kl3Mill
def three (p : ℕ) [Fact p.Prime] (R : PosReal) : Matrix (Fin 3) (Fin 3) (TateDisk p R) :=
  nil3 + ((dworkGamma p)^3 • (TateDisk.T : TateDisk p R)) • top3

end Kl3Mill
end
