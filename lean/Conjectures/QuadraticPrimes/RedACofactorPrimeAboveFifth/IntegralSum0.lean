import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Coefficients3

/- Contributions to the main term, in units of 1 / 100000. -/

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
def floor21u0 : Support := [[3,4,4,5,7]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice21u0 : ledger.success floor21u0 (-2416376448950137) :=
  Rack.approved (t := ledger) (D := floor21u0) (v := (-2416376448950137)) (by decide +kernel)

def floor21u1 : Support := [[3,3,3,6,9],[3,3,4,6,8],[3,3,5,6,7],[3,3,6,6,6],[3,4,4,6,7],[3,4,5,6,6],[3,5,5,5,6],[4,4,4,6,6],[4,4,5,5,6],[3,3,3,3,12],[3,3,3,4,11],[3,3,3,5,10],[3,3,3,7,8],[3,3,4,4,10],[3,3,5,5,8],[3,4,4,4,9],[4,4,4,4,8],[4,5,5,5,5]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice21u1 : ledger.success floor21u1 (7078940964337835) :=
  Rack.approved (t := ledger) (D := floor21u1) (v := (7078940964337835)) (by decide +kernel)

def floor21u2 : Support := [[3,3,4,5,9],[3,3,4,7,7],[3,4,4,5,8],[3,4,5,5,7],[4,4,4,5,7]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice21u2 : ledger.success floor21u2 (9062347507189268) :=
  Rack.approved (t := ledger) (D := floor21u2) (v := (9062347507189268)) (by decide +kernel)

def floor21u3 : Support := [[3,3,3,6,10],[3,3,4,6,9],[3,3,5,6,8],[3,3,6,6,7],[3,4,4,6,8],[3,4,5,6,7],[3,4,6,6,6],[3,5,5,6,6],[4,4,4,6,7],[4,4,5,6,6],[4,5,5,5,6],[3,3,3,3,13],[3,3,3,4,12],[3,3,3,5,11],[3,3,3,7,9],[3,3,3,8,8],[3,3,4,4,11],[3,3,4,5,10],[3,3,5,5,9],[3,4,4,4,10],[3,5,5,5,7],[4,4,4,4,9],[4,4,4,5,8],[5,5,5,5,5]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice21u3 : ledger.success floor21u3 (23876321835060671) :=
  Rack.approved (t := ledger) (D := floor21u3) (v := (23876321835060671)) (by decide +kernel)

def region21 : Support := ((floor21u0++floor21u1)++(floor21u2++floor21u3))

def volume21 : ℤ := (((-2416376448950137) + (7078940964337835)) + ((9062347507189268) + (23876321835060671)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income21 : ledger.success region21 volume21 :=
  (Register.success.add (Register.success.add slice21u0 slice21u1) (Register.success.add slice21u2 slice21u3))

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
