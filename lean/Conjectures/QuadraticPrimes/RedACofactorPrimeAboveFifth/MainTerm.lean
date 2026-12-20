import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.IntegralSum0
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.IntegralSum1
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.IntegralSum2
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.IntegralSum3
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.IntegralSum4
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.IntegralSum5

/- Check the partition of the support and sum its contributions. -/

noncomputable section
open scoped BigOperators Classical
open Finset Filter
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedSieve
open Conjectures.QuadraticPrimes.RedASquarefreeMod
open Conjectures.QuadraticPrimes.RedASquarefreeSieve
open Conjectures.QuadraticPrimes.RedASquarefreeChebyshev

namespace Conjectures.QuadraticPrimes.MarkedCofactor

namespace Profile
namespace Lift
open Columns Sift Columns.Grid
namespace Rosser
namespace Scope
namespace Desk
namespace Engine
namespace Packed
namespace Island
def regionDesk : Support := ((((region0++(region1++region2))++(region3++(region4++region5)))++((region6++(region7++region8))++(region9++(region10++region11))))++(((region12++(region13++region14))++(region15++(region16++region17)))++((region18++(region19++region20))++((region21++region22)++(region23++region24)))))

def volumeDesk : ℤ := ((((volume0 + (volume1 + volume2)) + (volume3 + (volume4 + volume5))) + ((volume6 + (volume7 + volume8)) + (volume9 + (volume10 + volume11)))) + (((volume12 + (volume13 + volume14)) + (volume15 + (volume16 + volume17))) + ((volume18 + (volume19 + volume20)) + ((volume21 + volume22) + (volume23 + volume24)))))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem incomeDesk : ledger.success regionDesk volumeDesk :=
  (Register.success.add (Register.success.add (Register.success.add (Register.success.add income0 (Register.success.add income1 income2)) (Register.success.add income3 (Register.success.add income4 income5))) (Register.success.add (Register.success.add income6 (Register.success.add income7 income8)) (Register.success.add income9 (Register.success.add income10 income11)))) (Register.success.add (Register.success.add (Register.success.add income12 (Register.success.add income13 income14)) (Register.success.add income15 (Register.success.add income16 income17))) (Register.success.add (Register.success.add income18 (Register.success.add income19 income20)) (Register.success.add (Register.success.add income21 income22) (Register.success.add income23 income24)))))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem union_sort : Group.collect regionDesk = Group.collect allKeys := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem receipts : ledger.success allKeys 3376607595404709978 := by
  have h := Group.paid incomeDesk union_sort
  rw [show volumeDesk = 3376607595404709978 by decide +kernel] at h
  exact h

end Island
end Packed
end Engine
end Desk
end Scope
end Rosser
end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Packed
namespace Island


def profitTotal : ℝ := (3376607595404709978:ℝ) / 100000

theorem collected :
    Earns 10 slack qcap (ledger.rates.listed allKeys) profitTotal := by
  have h := final_income (a := ledger.rates) (p := ledger.plan)
    (v := 3376607595404709978) receipts
  simpa only [profitTotal,Int.cast_ofNat] using h

end Island
end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
