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
def floor1u0 : Support := [[22]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice1u0 : ledger.success floor1u0 (-3862535883449017426) :=
  Rack.approved (t := ledger) (D := floor1u0) (v := (-3862535883449017426)) (by decide +kernel)

def floor1u1 : Support := [[23]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice1u1 : ledger.success floor1u1 (-3122717692780208955) :=
  Rack.approved (t := ledger) (D := floor1u1) (v := (-3122717692780208955)) (by decide +kernel)

def floor1u2 : Support := [[24]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice1u2 : ledger.success floor1u2 (-2311990943763186193) :=
  Rack.approved (t := ledger) (D := floor1u2) (v := (-2311990943763186193)) (by decide +kernel)

def floor1u3 : Support := [[25]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice1u3 : ledger.success floor1u3 (-1530283523072134367) :=
  Rack.approved (t := ledger) (D := floor1u3) (v := (-1530283523072134367)) (by decide +kernel)

def floor1u4 : Support := [[26]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice1u4 : ledger.success floor1u4 (-929975741811049284) :=
  Rack.approved (t := ledger) (D := floor1u4) (v := (-929975741811049284)) (by decide +kernel)

def floor1u5 : Support := [[27]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice1u5 : ledger.success floor1u5 (-518495128096913693) :=
  Rack.approved (t := ledger) (D := floor1u5) (v := (-518495128096913693)) (by decide +kernel)

def floor1u6 : Support := [[28]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice1u6 : ledger.success floor1u6 (-202800845154458598) :=
  Rack.approved (t := ledger) (D := floor1u6) (v := (-202800845154458598)) (by decide +kernel)

def floor1u7 : Support := [[3,3]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice1u7 : ledger.success floor1u7 (-615227737215635930) :=
  Rack.approved (t := ledger) (D := floor1u7) (v := (-615227737215635930)) (by decide +kernel)

def floor1u8 : Support := [[3,4]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice1u8 : ledger.success floor1u8 (-895686737948202095) :=
  Rack.approved (t := ledger) (D := floor1u8) (v := (-895686737948202095)) (by decide +kernel)

def floor1u9 : Support := [[3,5],[4,4]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice1u9 : ledger.success floor1u9 (-951828175346133696) :=
  Rack.approved (t := ledger) (D := floor1u9) (v := (-951828175346133696)) (by decide +kernel)

def floor1u10 : Support := [[3,6],[4,5]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice1u10 : ledger.success floor1u10 (-1599052270507036941) :=
  Rack.approved (t := ledger) (D := floor1u10) (v := (-1599052270507036941)) (by decide +kernel)

def floor1u11 : Support := [[4,6],[3,7],[5,5]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice1u11 : ledger.success floor1u11 (-2596268632380420173) :=
  Rack.approved (t := ledger) (D := floor1u11) (v := (-2596268632380420173)) (by decide +kernel)

def floor1u12 : Support := [[5,6],[3,8],[4,7]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice1u12 : ledger.success floor1u12 (-3420592788670818829) :=
  Rack.approved (t := ledger) (D := floor1u12) (v := (-3420592788670818829)) (by decide +kernel)

def floor1u13 : Support := [[6,6],[3,9],[4,8],[5,7]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice1u13 : ledger.success floor1u13 (-3752760048089745884) :=
  Rack.approved (t := ledger) (D := floor1u13) (v := (-3752760048089745884)) (by decide +kernel)

def floor1u14 : Support := [[6,7],[3,10],[4,9],[5,8]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice1u14 : ledger.success floor1u14 (-2974440745808752728) :=
  Rack.approved (t := ledger) (D := floor1u14) (v := (-2974440745808752728)) (by decide +kernel)

def region1 : Support := (((floor1u0++(floor1u1++floor1u2))++((floor1u3++floor1u4)++(floor1u5++floor1u6)))++(((floor1u7++floor1u8)++(floor1u9++floor1u10))++((floor1u11++floor1u12)++(floor1u13++floor1u14))))

def volume1 : ℤ := ((((-3862535883449017426) + ((-3122717692780208955) + (-2311990943763186193))) + (((-1530283523072134367) + (-929975741811049284)) + ((-518495128096913693) + (-202800845154458598)))) + ((((-615227737215635930) + (-895686737948202095)) + ((-951828175346133696) + (-1599052270507036941))) + (((-2596268632380420173) + (-3420592788670818829)) + ((-3752760048089745884) + (-2974440745808752728)))))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income1 : ledger.success region1 volume1 :=
  (Register.success.add (Register.success.add (Register.success.add slice1u0 (Register.success.add slice1u1 slice1u2)) (Register.success.add (Register.success.add slice1u3 slice1u4) (Register.success.add slice1u5 slice1u6))) (Register.success.add (Register.success.add (Register.success.add slice1u7 slice1u8) (Register.success.add slice1u9 slice1u10)) (Register.success.add (Register.success.add slice1u11 slice1u12) (Register.success.add slice1u13 slice1u14))))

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
open Columns Sift Columns.Grid
namespace Rosser
namespace Scope
namespace Desk
namespace Engine
namespace Packed
namespace Island
def floor3u0 : Support := [[6,13],[3,16],[4,15],[5,14],[7,12],[8,11],[9,10]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice3u0 : ledger.success floor3u0 (1679341896428829396) :=
  Rack.approved (t := ledger) (D := floor3u0) (v := (1679341896428829396)) (by decide +kernel)

def floor3u1 : Support := [[6,14],[3,17],[4,16],[5,15],[7,13],[8,12],[9,11],[10,10]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice3u1 : ledger.success floor3u1 (2074626850422178515) :=
  Rack.approved (t := ledger) (D := floor3u1) (v := (2074626850422178515)) (by decide +kernel)

def floor3u2 : Support := [[6,15],[3,18],[4,17],[5,16],[7,14],[8,13],[9,12],[10,11]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice3u2 : ledger.success floor3u2 (2514911001089507043) :=
  Rack.approved (t := ledger) (D := floor3u2) (v := (2514911001089507043)) (by decide +kernel)

def floor3u3 : Support := [[6,16],[3,19],[4,18],[5,17],[7,15],[8,14],[9,13],[10,12],[11,11]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice3u3 : ledger.success floor3u3 (3001089268457770930) :=
  Rack.approved (t := ledger) (D := floor3u3) (v := (3001089268457770930)) (by decide +kernel)

def floor3u4 : Support := [[6,17],[3,20],[4,19],[5,18],[7,16],[8,15],[9,14],[10,13],[11,12]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice3u4 : ledger.success floor3u4 (3422119907188109022) :=
  Rack.approved (t := ledger) (D := floor3u4) (v := (3422119907188109022)) (by decide +kernel)

def region3 : Support := ((floor3u0++floor3u1)++(floor3u2++(floor3u3++floor3u4)))

def volume3 : ℤ := (((1679341896428829396) + (2074626850422178515)) + ((2514911001089507043) + ((3001089268457770930) + (3422119907188109022))))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income3 : ledger.success region3 volume3 :=
  (Register.success.add (Register.success.add slice3u0 slice3u1) (Register.success.add slice3u2 (Register.success.add slice3u3 slice3u4)))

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
open Columns Sift Columns.Grid
namespace Rosser
namespace Scope
namespace Desk
namespace Engine
namespace Packed
namespace Island
def floor19u0 : Support := [[5,5,6,10],[5,6,6,9]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice19u0 : ledger.success floor19u0 (-9938537362000169) :=
  Rack.approved (t := ledger) (D := floor19u0) (v := (-9938537362000169)) (by decide +kernel)

def floor19u1 : Support := [[3,3,6,15],[3,4,6,14],[3,5,6,13],[3,6,6,12],[3,6,7,11],[3,6,8,10],[3,6,9,9],[4,4,6,13],[4,5,6,12],[4,6,6,11],[4,6,7,10],[4,6,8,9],[5,5,6,11],[5,6,6,10],[5,6,7,9],[5,6,8,8],[6,6,6,9],[6,6,7,8],[6,7,7,7],[3,3,3,18],[3,3,4,17],[3,3,5,16],[3,3,7,14],[3,3,8,13],[3,3,9,12],[3,3,10,11],[3,4,4,16],[3,4,5,15],[3,4,7,13],[3,4,8,12]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice19u1 : ledger.success floor19u1 (-6519523889467973) :=
  Rack.approved (t := ledger) (D := floor19u1) (v := (-6519523889467973)) (by decide +kernel)

def floor19u2 : Support := [[3,4,9,11],[3,4,10,10],[3,5,5,14],[3,5,7,12],[3,5,8,11],[3,5,9,10],[3,7,7,10],[3,7,8,9],[3,8,8,8],[4,4,4,15],[4,4,5,14],[4,4,7,12],[4,4,8,11],[4,4,9,10],[4,5,5,13],[4,5,7,11],[4,5,8,10],[4,5,9,9],[4,7,7,9],[4,7,8,8],[5,5,5,12],[5,5,7,10],[5,5,8,9],[5,7,7,8]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice19u2 : ledger.success floor19u2 (-2920085183916713) :=
  Rack.approved (t := ledger) (D := floor19u2) (v := (-2920085183916713)) (by decide +kernel)

def floor19u3 : Support := [[3,3,6,16],[3,4,6,15],[3,5,6,14],[3,6,6,13],[3,6,7,12],[3,6,8,11],[3,6,9,10],[4,4,6,14],[4,5,6,13],[4,6,6,12],[4,6,7,11],[4,6,8,10],[4,6,9,9],[5,5,6,12],[5,6,6,11],[5,6,7,10],[5,6,8,9],[6,6,6,10],[6,6,7,9],[6,6,8,8],[6,7,7,8],[3,3,3,19],[3,3,4,18],[3,3,5,17],[3,3,7,15],[3,3,8,14],[3,3,9,13],[3,3,10,12],[3,3,11,11],[3,4,4,17]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice19u3 : ledger.success floor19u3 (44474791540994) :=
  Rack.approved (t := ledger) (D := floor19u3) (v := (44474791540994)) (by decide +kernel)

def floor19u4 : Support := [[3,4,5,16],[3,4,7,14],[3,4,8,13],[3,4,9,12],[3,4,10,11],[3,5,5,15],[3,5,7,13],[3,5,8,12],[3,5,9,11],[3,5,10,10],[3,7,7,11],[3,7,8,10],[3,7,9,9],[3,8,8,9],[4,4,4,16],[4,4,5,15],[4,4,7,13],[4,4,8,12],[4,4,9,11],[4,4,10,10],[4,5,5,14],[4,5,7,12],[4,5,8,11],[4,5,9,10],[4,8,8,8],[5,5,5,13],[5,5,7,11],[5,5,8,10],[5,5,9,9],[5,7,8,8]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice19u4 : ledger.success floor19u4 (1636716421646) :=
  Rack.approved (t := ledger) (D := floor19u4) (v := (1636716421646)) (by decide +kernel)

def floor19u5 : Support := [[7,7,7,7]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice19u5 : ledger.success floor19u5 (7245966) :=
  Rack.approved (t := ledger) (D := floor19u5) (v := (7245966)) (by decide +kernel)

def floor19u6 : Support := [[4,7,7,10],[4,7,8,9],[5,7,7,9]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice19u6 : ledger.success floor19u6 (417201876975769) :=
  Rack.approved (t := ledger) (D := floor19u6) (v := (417201876975769)) (by decide +kernel)

def region19 : Support := ((floor19u0++(floor19u1++floor19u2))++((floor19u3++floor19u4)++(floor19u5++floor19u6)))

def volume19 : ℤ := (((-9938537362000169) + ((-6519523889467973) + (-2920085183916713))) + (((44474791540994) + (1636716421646)) + ((7245966) + (417201876975769))))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income19 : ledger.success region19 volume19 :=
  (Register.success.add (Register.success.add slice19u0 (Register.success.add slice19u1 slice19u2)) (Register.success.add (Register.success.add slice19u3 slice19u4) (Register.success.add slice19u5 slice19u6)))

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
open Columns Sift Columns.Grid
namespace Rosser
namespace Scope
namespace Desk
namespace Engine
namespace Packed
namespace Island
def floor20u0 : Support := [[3,3,6,17],[3,4,6,16],[3,5,6,15],[3,6,6,14],[3,6,7,13],[3,6,8,12],[3,6,9,11],[3,6,10,10],[4,4,6,15],[4,5,6,14],[4,6,6,13],[4,6,7,12],[4,6,8,11],[4,6,9,10],[5,5,6,13],[5,6,6,12],[5,6,7,11],[5,6,8,10],[5,6,9,9],[6,6,6,11],[6,6,7,10],[6,6,8,9],[6,7,7,9],[6,7,8,8],[3,3,3,20],[3,3,4,19],[3,3,5,18],[3,3,7,16],[3,3,8,15],[3,3,9,14]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice20u0 : ledger.success floor20u0 (0) :=
  Rack.approved (t := ledger) (D := floor20u0) (v := (0)) (by decide +kernel)

def floor20u1 : Support := [[3,3,10,13],[3,3,11,12],[3,4,4,18],[3,4,5,17],[3,4,7,15],[3,4,8,14],[3,4,9,13],[3,4,10,12],[3,4,11,11],[3,5,7,14],[3,7,7,12],[3,7,8,11],[3,7,9,10],[4,4,7,14],[4,5,7,13],[4,7,7,11],[4,7,8,10],[4,7,9,9],[5,5,7,12],[5,7,7,10],[5,7,8,9],[7,7,7,8]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice20u1 : ledger.success floor20u1 (0) :=
  Rack.approved (t := ledger) (D := floor20u1) (v := (0)) (by decide +kernel)

def floor20u2 : Support := [[3,4,6,17],[3,6,7,14],[4,6,7,13],[5,6,7,12],[6,6,7,11],[6,7,7,10],[6,7,8,9],[3,3,4,20],[3,3,7,17],[3,4,4,19],[3,4,5,18],[3,4,7,16],[3,4,8,15],[3,4,9,14],[3,4,10,13],[3,4,11,12],[3,5,7,15],[3,7,7,13],[3,7,8,12],[3,7,9,11],[3,7,10,10],[4,4,7,15],[4,5,7,14],[4,7,7,12],[4,7,8,11],[4,7,9,10],[5,5,7,13],[5,7,7,11],[5,7,8,10],[5,7,9,9]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice20u2 : ledger.success floor20u2 (0) :=
  Rack.approved (t := ledger) (D := floor20u2) (v := (0)) (by decide +kernel)

def floor20u3 : Support := [[7,7,7,9],[7,7,8,8]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice20u3 : ledger.success floor20u3 (0) :=
  Rack.approved (t := ledger) (D := floor20u3) (v := (0)) (by decide +kernel)

def floor20u4 : Support := [[3,3,3,3,3]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice20u4 : ledger.success floor20u4 (-1544714929056598) :=
  Rack.approved (t := ledger) (D := floor20u4) (v := (-1544714929056598)) (by decide +kernel)

def floor20u5 : Support := [[3,3,3,3,4]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice20u5 : ledger.success floor20u5 (-4175670870757612) :=
  Rack.approved (t := ledger) (D := floor20u5) (v := (-4175670870757612)) (by decide +kernel)

def floor20u6 : Support := [[3,3,3,3,5],[3,3,3,4,4]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice20u6 : ledger.success floor20u6 (-9411705354544754) :=
  Rack.approved (t := ledger) (D := floor20u6) (v := (-9411705354544754)) (by decide +kernel)

def floor20u7 : Support := [[3,3,3,3,6],[3,3,3,4,5],[3,3,4,4,4]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice20u7 : ledger.success floor20u7 (-25795554997212818) :=
  Rack.approved (t := ledger) (D := floor20u7) (v := (-25795554997212818)) (by decide +kernel)

def floor20u8 : Support := [[3,3,3,4,6],[3,3,3,3,7],[3,3,3,5,5],[3,3,4,4,5],[3,4,4,4,4]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice20u8 : ledger.success floor20u8 (-50447672199497568) :=
  Rack.approved (t := ledger) (D := floor20u8) (v := (-50447672199497568)) (by decide +kernel)

def floor20u9 : Support := [[3,3,3,5,6],[3,3,4,4,6],[3,3,3,3,8],[3,3,3,4,7],[3,3,4,5,5],[3,4,4,4,5],[4,4,4,4,4]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice20u9 : ledger.success floor20u9 (-64162913857811748) :=
  Rack.approved (t := ledger) (D := floor20u9) (v := (-64162913857811748)) (by decide +kernel)

def floor20u10 : Support := [[3,3,3,6,6],[3,3,4,5,6],[3,4,4,4,6],[3,3,3,3,9],[3,3,3,4,8],[3,3,3,5,7],[3,3,4,4,7],[3,3,5,5,5],[3,4,4,5,5],[4,4,4,4,5]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice20u10 : ledger.success floor20u10 (-71670656136476599) :=
  Rack.approved (t := ledger) (D := floor20u10) (v := (-71670656136476599)) (by decide +kernel)

def floor20u11 : Support := [[3,3,3,6,7],[3,3,4,6,6],[3,3,5,5,6],[3,4,4,5,6],[4,4,4,4,6],[3,3,3,3,10],[3,3,3,4,9],[3,3,3,5,8],[3,3,4,4,8],[3,3,4,5,7],[3,4,4,4,7],[3,4,5,5,5],[4,4,4,5,5]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice20u11 : ledger.success floor20u11 (-53993101541160353) :=
  Rack.approved (t := ledger) (D := floor20u11) (v := (-53993101541160353)) (by decide +kernel)

def floor20u12 : Support := [[3,3,3,6,8],[3,3,4,6,7],[3,3,5,6,6],[3,4,4,6,6],[3,4,5,5,6],[4,4,4,5,6],[3,3,3,3,11],[3,3,3,4,10],[3,3,3,5,9],[3,3,3,7,7],[3,3,4,4,9],[3,3,4,5,8],[3,3,5,5,7],[3,4,4,4,8],[3,5,5,5,5],[4,4,4,4,7],[4,4,5,5,5]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice20u12 : ledger.success floor20u12 (-18233306933208500) :=
  Rack.approved (t := ledger) (D := floor20u12) (v := (-18233306933208500)) (by decide +kernel)

def region20 : Support := (((floor20u0++(floor20u1++floor20u2))++(floor20u3++(floor20u4++floor20u5)))++((floor20u6++(floor20u7++floor20u8))++((floor20u9++floor20u10)++(floor20u11++floor20u12))))

def volume20 : ℤ := ((((0) + ((0) + (0))) + ((0) + ((-1544714929056598) + (-4175670870757612)))) + (((-9411705354544754) + ((-25795554997212818) + (-50447672199497568))) + (((-64162913857811748) + (-71670656136476599)) + ((-53993101541160353) + (-18233306933208500)))))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income20 : ledger.success region20 volume20 :=
  (Register.success.add (Register.success.add (Register.success.add slice20u0 (Register.success.add slice20u1 slice20u2)) (Register.success.add slice20u3 (Register.success.add slice20u4 slice20u5))) (Register.success.add (Register.success.add slice20u6 (Register.success.add slice20u7 slice20u8)) (Register.success.add (Register.success.add slice20u9 slice20u10) (Register.success.add slice20u11 slice20u12))))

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
open Columns Sift Columns.Grid
namespace Rosser
namespace Scope
namespace Desk
namespace Engine
namespace Packed
namespace Island
def floor24u0 : Support := [[3,3,3,7,13],[3,3,3,8,12],[3,3,3,9,11],[3,3,3,10,10],[3,3,4,4,15],[3,3,4,5,14],[3,3,4,7,12],[3,3,4,8,11],[3,3,4,9,10],[3,3,5,5,13],[3,3,5,7,11],[3,3,5,8,10],[3,3,5,9,9],[3,3,7,7,9],[3,3,7,8,8],[3,4,4,4,14],[3,4,4,5,13],[3,4,4,7,11],[3,4,4,8,10],[3,4,4,9,9],[3,4,5,5,12],[3,4,5,7,10],[3,4,5,8,9],[3,4,7,7,8],[3,5,5,7,9],[3,5,7,7,7],[4,4,4,7,10],[4,4,5,7,9],[4,4,7,7,7],[4,5,5,7,8]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice24u0 : ledger.success floor24u0 (0) :=
  Rack.approved (t := ledger) (D := floor24u0) (v := (0)) (by decide +kernel)

def floor24u1 : Support := [[5,5,5,7,7]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice24u1 : ledger.success floor24u1 (0) :=
  Rack.approved (t := ledger) (D := floor24u1) (v := (0)) (by decide +kernel)

def floor24u2 : Support := [[3,3,4,6,14],[3,3,6,7,11],[3,4,4,6,13],[3,4,5,6,12],[3,4,6,6,11],[3,4,6,7,10],[3,4,6,8,9],[3,5,6,7,9],[3,6,6,7,8],[3,6,7,7,7],[4,4,6,7,9],[4,5,6,7,8],[4,6,6,7,7],[5,5,6,7,7],[5,6,6,6,7],[3,3,3,4,17],[3,3,3,7,14],[3,3,4,4,16],[3,3,4,5,15],[3,3,4,7,13],[3,3,4,8,12],[3,3,4,9,11],[3,3,4,10,10],[3,3,5,7,12],[3,3,7,7,10],[3,3,7,8,9],[3,4,4,4,15],[3,4,4,5,14],[3,4,4,7,12],[3,4,4,8,11]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice24u2 : ledger.success floor24u2 (0) :=
  Rack.approved (t := ledger) (D := floor24u2) (v := (0)) (by decide +kernel)

def floor24u3 : Support := [[3,4,4,9,10],[3,4,5,5,13],[3,4,5,7,11],[3,4,5,8,10],[3,4,5,9,9],[3,4,7,7,9],[3,4,7,8,8],[3,5,5,7,10],[3,5,7,7,8],[4,4,4,7,11],[4,4,5,7,10],[4,4,7,7,8],[4,5,5,7,9],[4,5,7,7,7],[5,5,5,7,8]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice24u3 : ledger.success floor24u3 (0) :=
  Rack.approved (t := ledger) (D := floor24u3) (v := (0)) (by decide +kernel)

def floor24u4 : Support := [[29]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice24u4 : ledger.success floor24u4 (0) :=
  Rack.approved (t := ledger) (D := floor24u4) (v := (0)) (by decide +kernel)

def floor24u5 : Support := [[30]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice24u5 : ledger.success floor24u5 (0) :=
  Rack.approved (t := ledger) (D := floor24u5) (v := (0)) (by decide +kernel)

def floor24u6 : Support := [[3,26],[4,25],[5,24],[8,21],[9,20],[10,19],[11,18],[12,17],[13,16],[14,15]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice24u6 : ledger.success floor24u6 (0) :=
  Rack.approved (t := ledger) (D := floor24u6) (v := (0)) (by decide +kernel)

def floor24u7 : Support := [[6,24],[3,27],[4,26],[5,25],[8,22],[9,21],[10,20],[11,19],[12,18],[13,17],[14,16],[15,15]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice24u7 : ledger.success floor24u7 (0) :=
  Rack.approved (t := ledger) (D := floor24u7) (v := (0)) (by decide +kernel)

def floor24u8 : Support := [[3,5,21],[3,8,18],[3,9,17],[3,10,16],[3,11,15],[3,12,14],[3,13,13],[4,4,21],[4,5,20],[4,8,17],[4,9,16],[4,10,15],[4,11,14],[4,12,13],[5,5,19],[5,8,16],[5,9,15],[5,10,14],[5,11,13],[5,12,12],[8,8,13],[8,9,12],[8,10,11],[9,9,11],[9,10,10]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice24u8 : ledger.success floor24u8 (0) :=
  Rack.approved (t := ledger) (D := floor24u8) (v := (0)) (by decide +kernel)

def floor24u9 : Support := [[3,6,21],[4,6,20],[5,6,19],[6,6,18],[6,8,16],[6,9,15],[6,10,14],[6,11,13],[6,12,12],[3,3,24],[3,5,22],[3,8,19],[3,9,18],[3,10,17],[3,11,16],[3,12,15],[3,13,14],[4,4,22],[4,5,21],[4,8,18],[4,9,17],[4,10,16],[4,11,15],[4,12,14],[4,13,13],[5,5,20],[5,8,17],[5,9,16],[5,10,15],[5,11,14],[5,12,13],[8,8,14],[8,9,13],[8,10,12],[8,11,11],[9,9,12],[9,10,11],[10,10,10]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice24u9 : ledger.success floor24u9 (0) :=
  Rack.approved (t := ledger) (D := floor24u9) (v := (0)) (by decide +kernel)

def floor24u10 : Support := [[3,5,5,16],[3,5,8,13],[3,5,9,12],[3,5,10,11],[3,8,8,10],[3,8,9,9],[4,4,4,17],[4,4,5,16],[4,4,8,13],[4,4,9,12],[4,4,10,11],[4,5,5,15],[4,5,8,12],[4,5,9,11],[4,5,10,10],[4,8,8,9],[5,5,5,14],[5,5,8,11],[5,5,9,10],[5,8,8,8]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice24u10 : ledger.success floor24u10 (0) :=
  Rack.approved (t := ledger) (D := floor24u10) (v := (0)) (by decide +kernel)

def floor24u11 : Support := [[3,3,6,18],[3,5,6,16],[3,6,6,15],[3,6,8,13],[3,6,9,12],[3,6,10,11],[4,4,6,16],[4,5,6,15],[4,6,6,14],[4,6,8,12],[4,6,9,11],[4,6,10,10],[5,5,6,14],[5,6,6,13],[5,6,8,11],[5,6,9,10],[6,6,6,12],[6,6,8,10],[6,6,9,9],[6,8,8,8],[3,3,3,21],[3,3,5,19],[3,3,8,16],[3,3,9,15],[3,3,10,14],[3,3,11,13],[3,3,12,12],[3,5,5,17],[3,5,8,14],[3,5,9,13],[3,5,10,12],[3,5,11,11],[3,8,8,11],[3,8,9,10],[3,9,9,9],[4,4,4,18],[4,4,5,17],[4,4,8,14],[4,4,9,13],[4,4,10,12]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice24u11 : ledger.success floor24u11 (0) :=
  Rack.approved (t := ledger) (D := floor24u11) (v := (0)) (by decide +kernel)

def floor24u12 : Support := [[4,4,11,11],[4,5,5,16],[4,5,8,13],[4,5,9,12],[4,5,10,11],[4,8,8,10],[4,8,9,9],[5,5,5,15],[5,5,8,12],[5,5,9,11],[5,5,10,10],[5,8,8,9]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice24u12 : ledger.success floor24u12 (0) :=
  Rack.approved (t := ledger) (D := floor24u12) (v := (0)) (by decide +kernel)

def floor24u13 : Support := [[3,5,5,5,11],[3,5,5,8,8],[4,4,4,4,13],[4,4,4,5,12],[4,4,4,8,9],[4,4,5,5,11],[4,4,5,8,8],[4,5,5,5,10],[5,5,5,5,9]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice24u13 : ledger.success floor24u13 (0) :=
  Rack.approved (t := ledger) (D := floor24u13) (v := (0)) (by decide +kernel)

def floor24u14 : Support := [[3,3,3,6,15],[3,3,5,6,13],[3,3,6,6,12],[3,3,6,8,10],[3,3,6,9,9],[3,5,5,6,11],[3,5,6,6,10],[3,5,6,8,8],[3,6,6,6,9],[4,4,4,6,12],[4,4,5,6,11],[4,4,6,6,10],[4,4,6,8,8],[4,5,5,6,10],[4,5,6,6,9],[4,6,6,6,8],[5,5,5,6,9],[5,5,6,6,8],[6,6,6,6,6],[3,3,3,3,18],[3,3,3,5,16],[3,3,3,8,13],[3,3,3,9,12],[3,3,3,10,11],[3,3,5,5,14],[3,3,5,8,11],[3,3,5,9,10],[3,3,8,8,8],[3,5,5,5,12],[3,5,5,8,9],[4,4,4,4,14],[4,4,4,5,13],[4,4,4,8,10],[4,4,4,9,9],[4,4,5,5,12],[4,4,5,8,9],[4,5,5,5,11],[4,5,5,8,8],[5,5,5,5,10]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice24u14 : ledger.success floor24u14 (0) :=
  Rack.approved (t := ledger) (D := floor24u14) (v := (0)) (by decide +kernel)

def region24 : Support := (((floor24u0++(floor24u1++floor24u2))++((floor24u3++floor24u4)++(floor24u5++floor24u6)))++(((floor24u7++floor24u8)++(floor24u9++floor24u10))++((floor24u11++floor24u12)++(floor24u13++floor24u14))))

def volume24 : ℤ := ((((0) + ((0) + (0))) + (((0) + (0)) + ((0) + (0)))) + ((((0) + (0)) + ((0) + (0))) + (((0) + (0)) + ((0) + (0)))))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income24 : ledger.success region24 volume24 :=
  (Register.success.add (Register.success.add (Register.success.add slice24u0 (Register.success.add slice24u1 slice24u2)) (Register.success.add (Register.success.add slice24u3 slice24u4) (Register.success.add slice24u5 slice24u6))) (Register.success.add (Register.success.add (Register.success.add slice24u7 slice24u8) (Register.success.add slice24u9 slice24u10)) (Register.success.add (Register.success.add slice24u11 slice24u12) (Register.success.add slice24u13 slice24u14))))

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
