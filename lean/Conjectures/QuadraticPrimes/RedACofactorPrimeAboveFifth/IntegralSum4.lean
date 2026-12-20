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
def floor2u0 : Support := [[6,8],[3,11],[4,10],[5,9],[7,7]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice2u0 : ledger.success floor2u0 (-1717695078412796350) :=
  Rack.approved (t := ledger) (D := floor2u0) (v := (-1717695078412796350)) (by decide +kernel)

def floor2u1 : Support := [[6,9],[3,12],[4,11],[5,10],[7,8]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice2u1 : ledger.success floor2u1 (-650108133283722395) :=
  Rack.approved (t := ledger) (D := floor2u1) (v := (-650108133283722395)) (by decide +kernel)

def floor2u2 : Support := [[6,10],[3,13],[4,12],[5,11],[7,9],[8,8]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice2u2 : ledger.success floor2u2 (148481525820181816) :=
  Rack.approved (t := ledger) (D := floor2u2) (v := (148481525820181816)) (by decide +kernel)

def floor2u3 : Support := [[6,11],[3,14],[4,13],[5,12],[7,10],[8,9]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice2u3 : ledger.success floor2u3 (804767687040476683) :=
  Rack.approved (t := ledger) (D := floor2u3) (v := (804767687040476683)) (by decide +kernel)

def floor2u4 : Support := [[6,12],[3,15],[4,14],[5,13],[7,11],[8,10],[9,9]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice2u4 : ledger.success floor2u4 (1282652615505090160) :=
  Rack.approved (t := ledger) (D := floor2u4) (v := (1282652615505090160)) (by decide +kernel)

def region2 : Support := ((floor2u0++floor2u1)++(floor2u2++(floor2u3++floor2u4)))

def volume2 : ℤ := (((-1717695078412796350) + (-650108133283722395)) + ((148481525820181816) + ((804767687040476683) + (1282652615505090160))))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income2 : ledger.success region2 volume2 :=
  (Register.success.add (Register.success.add slice2u0 slice2u1) (Register.success.add slice2u2 (Register.success.add slice2u3 slice2u4)))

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
def floor5u0 : Support := [[4,21]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice5u0 : ledger.success floor5u0 (412944852141670950) :=
  Rack.approved (t := ledger) (D := floor5u0) (v := (412944852141670950)) (by decide +kernel)

def floor5u1 : Support := [[6,20],[8,18],[9,17],[10,16],[11,15],[12,14],[13,13]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice5u1 : ledger.success floor5u1 (2136664501991681274) :=
  Rack.approved (t := ledger) (D := floor5u1) (v := (2136664501991681274)) (by decide +kernel)

def floor5u2 : Support := [[7,19]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice5u2 : ledger.success floor5u2 (425014025285497021) :=
  Rack.approved (t := ledger) (D := floor5u2) (v := (425014025285497021)) (by decide +kernel)

def floor5u3 : Support := [[3,23]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice5u3 : ledger.success floor5u3 (381015135933681524) :=
  Rack.approved (t := ledger) (D := floor5u3) (v := (381015135933681524)) (by decide +kernel)

def region5 : Support := ((floor5u0++floor5u1)++(floor5u2++floor5u3))

def volume5 : ℤ := (((412944852141670950) + (2136664501991681274)) + ((425014025285497021) + (381015135933681524)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income5 : ledger.success region5 volume5 :=
  (Register.success.add (Register.success.add slice5u0 slice5u1) (Register.success.add slice5u2 slice5u3))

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
def floor10u0 : Support := [[3,6,10],[4,6,9],[5,6,8],[6,6,7],[3,3,13],[3,4,12],[3,5,11],[3,7,9],[3,8,8],[4,4,11]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice10u0 : ledger.success floor10u0 (803369708695992403) :=
  Rack.approved (t := ledger) (D := floor10u0) (v := (803369708695992403)) (by decide +kernel)

def floor10u1 : Support := [[4,5,10],[4,7,8],[5,5,9],[5,7,7]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice10u1 : ledger.success floor10u1 (368340043583092626) :=
  Rack.approved (t := ledger) (D := floor10u1) (v := (368340043583092626)) (by decide +kernel)

def floor10u2 : Support := [[3,6,11],[4,6,10],[5,6,9],[6,6,8],[6,7,7],[3,3,14],[3,4,13],[3,5,12],[3,7,10],[3,8,9]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice10u2 : ledger.success floor10u2 (558383814800292296) :=
  Rack.approved (t := ledger) (D := floor10u2) (v := (558383814800292296)) (by decide +kernel)

def floor10u3 : Support := [[4,4,12],[4,5,11],[4,7,9],[4,8,8],[5,5,10],[5,7,8]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice10u3 : ledger.success floor10u3 (348135496779299108) :=
  Rack.approved (t := ledger) (D := floor10u3) (v := (348135496779299108)) (by decide +kernel)

def region10 : Support := ((floor10u0++floor10u1)++(floor10u2++floor10u3))

def volume10 : ℤ := (((803369708695992403) + (368340043583092626)) + ((558383814800292296) + (348135496779299108)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income10 : ledger.success region10 volume10 :=
  (Register.success.add (Register.success.add slice10u0 slice10u1) (Register.success.add slice10u2 slice10u3))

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
def floor12u0 : Support := [[3,6,14],[4,6,13],[5,6,12],[6,6,11],[6,7,10],[6,8,9],[3,3,17],[3,4,16],[3,5,15],[3,7,13]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice12u0 : ledger.success floor12u0 (177601851955563542) :=
  Rack.approved (t := ledger) (D := floor12u0) (v := (177601851955563542)) (by decide +kernel)

def floor12u1 : Support := [[3,8,12],[3,9,11],[3,10,10],[4,4,15],[4,5,14],[4,7,12],[4,8,11],[4,9,10],[5,5,13],[5,7,11]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice12u1 : ledger.success floor12u1 (115861475085987097) :=
  Rack.approved (t := ledger) (D := floor12u1) (v := (115861475085987097)) (by decide +kernel)

def floor12u2 : Support := [[5,8,10],[5,9,9],[7,7,9],[7,8,8]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice12u2 : ledger.success floor12u2 (39706282947719942) :=
  Rack.approved (t := ledger) (D := floor12u2) (v := (39706282947719942)) (by decide +kernel)

def floor12u3 : Support := [[3,6,15],[4,6,14],[5,6,13],[6,6,12],[6,7,11],[6,8,10],[6,9,9],[3,3,18],[3,4,17],[3,5,16]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice12u3 : ledger.success floor12u3 (148517932663636158) :=
  Rack.approved (t := ledger) (D := floor12u3) (v := (148517932663636158)) (by decide +kernel)

def floor12u4 : Support := [[3,7,14],[3,8,13],[3,9,12],[3,10,11],[4,4,16],[4,5,15],[4,7,13],[4,8,12],[4,9,11],[4,10,10]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice12u4 : ledger.success floor12u4 (120090849794147589) :=
  Rack.approved (t := ledger) (D := floor12u4) (v := (120090849794147589)) (by decide +kernel)

def floor12u5 : Support := [[5,5,14],[5,7,12],[5,8,11],[5,9,10],[7,7,10],[7,8,9],[8,8,8]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice12u5 : ledger.success floor12u5 (56756386512788200) :=
  Rack.approved (t := ledger) (D := floor12u5) (v := (56756386512788200)) (by decide +kernel)

def region12 : Support := ((floor12u0++(floor12u1++floor12u2))++(floor12u3++(floor12u4++floor12u5)))

def volume12 : ℤ := (((177601851955563542) + ((115861475085987097) + (39706282947719942))) + ((148517932663636158) + ((120090849794147589) + (56756386512788200))))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income12 : ledger.success region12 volume12 :=
  (Register.success.add (Register.success.add slice12u0 (Register.success.add slice12u1 slice12u2)) (Register.success.add slice12u3 (Register.success.add slice12u4 slice12u5)))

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
def floor23u0 : Support := [[3,3,4,7,9],[3,3,5,7,8],[3,4,4,7,8],[3,4,5,7,7],[4,5,5,5,7]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice23u0 : ledger.success floor23u0 (12993268338534180) :=
  Rack.approved (t := ledger) (D := floor23u0) (v := (12993268338534180)) (by decide +kernel)

def floor23u1 : Support := [[3,3,3,6,12],[3,3,4,6,11],[3,3,5,6,10],[3,3,6,6,9],[3,3,6,7,8],[3,4,4,6,10],[3,4,5,6,9],[3,4,6,6,8],[3,4,6,7,7],[3,5,5,6,8],[3,5,6,6,7],[3,6,6,6,6],[4,4,4,6,9],[4,4,5,6,8],[4,4,6,6,7],[4,5,5,6,7],[4,5,6,6,6],[5,5,5,6,6],[3,3,3,3,15],[3,3,3,4,14],[3,3,3,5,13],[3,3,3,8,10],[3,3,3,9,9],[3,3,4,4,13],[3,3,4,5,12],[3,3,4,8,9],[3,3,5,5,11],[3,3,5,8,8],[3,3,7,7,7],[3,4,4,4,12]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice23u1 : ledger.success floor23u1 (26042151909545672) :=
  Rack.approved (t := ledger) (D := floor23u1) (v := (26042151909545672)) (by decide +kernel)

def floor23u2 : Support := [[3,4,4,5,11],[3,4,4,8,8],[3,4,5,5,10],[3,5,5,5,9],[4,4,4,4,11],[4,4,4,5,10],[4,4,5,5,9],[4,5,5,5,8],[5,5,5,5,7]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice23u2 : ledger.success floor23u2 (1034493476067719) :=
  Rack.approved (t := ledger) (D := floor23u2) (v := (1034493476067719)) (by decide +kernel)

def floor23u3 : Support := [[3,3,3,7,11],[3,3,4,7,10],[3,3,5,7,9],[3,4,4,7,9],[3,4,5,7,8],[3,5,5,7,7],[4,4,4,7,8],[4,4,5,7,7]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice23u3 : ledger.success floor23u3 (10838121025876635) :=
  Rack.approved (t := ledger) (D := floor23u3) (v := (10838121025876635)) (by decide +kernel)

def floor23u4 : Support := [[3,3,3,6,13],[3,3,4,6,12],[3,3,5,6,11],[3,3,6,6,10],[3,3,6,7,9],[3,3,6,8,8],[3,4,4,6,11],[3,4,5,6,10],[3,4,6,6,9],[3,4,6,7,8],[3,5,5,6,9],[3,5,6,6,8],[3,5,6,7,7],[3,6,6,6,7],[4,4,4,6,10],[4,4,5,6,9],[4,4,6,6,8],[4,4,6,7,7],[4,5,5,6,8],[4,5,6,6,7],[4,6,6,6,6],[5,5,5,6,7],[5,5,6,6,6],[3,3,3,3,16],[3,3,3,4,15],[3,3,3,5,14],[3,3,3,7,12],[3,3,3,8,11],[3,3,3,9,10],[3,3,4,4,14]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice23u4 : ledger.success floor23u4 (2509940630290667) :=
  Rack.approved (t := ledger) (D := floor23u4) (v := (2509940630290667)) (by decide +kernel)

def floor23u5 : Support := [[3,3,4,5,13],[3,3,4,7,11],[3,3,4,8,10],[3,3,4,9,9],[3,3,5,5,12],[3,3,5,8,9],[3,3,7,7,8],[3,4,4,4,13],[3,4,4,5,12],[3,4,4,8,9],[3,4,5,5,11],[3,4,5,8,8],[3,5,5,5,10],[4,4,4,4,12],[4,4,4,5,11],[4,4,4,8,8],[4,4,5,5,10],[4,5,5,5,9],[5,5,5,5,8]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice23u5 : ledger.success floor23u5 (58494558570989) :=
  Rack.approved (t := ledger) (D := floor23u5) (v := (58494558570989)) (by decide +kernel)

def floor23u6 : Support := [[3,3,5,7,10],[3,4,4,7,10],[3,4,5,7,9],[3,4,7,7,7],[3,5,5,7,8],[4,4,4,7,9],[4,4,5,7,8],[4,5,5,7,7]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice23u6 : ledger.success floor23u6 (2735222163594013) :=
  Rack.approved (t := ledger) (D := floor23u6) (v := (2735222163594013)) (by decide +kernel)

def floor23u7 : Support := [[3,3,3,6,14],[3,3,4,6,13],[3,3,5,6,12],[3,3,6,6,11],[3,3,6,7,10],[3,3,6,8,9],[3,4,4,6,12],[3,4,5,6,11],[3,4,6,6,10],[3,4,6,7,9],[3,4,6,8,8],[3,5,5,6,10],[3,5,6,6,9],[3,5,6,7,8],[3,6,6,6,8],[3,6,6,7,7],[4,4,4,6,11],[4,4,5,6,10],[4,4,6,6,9],[4,4,6,7,8],[4,5,5,6,9],[4,5,6,6,8],[4,5,6,7,7],[4,6,6,6,7],[5,5,5,6,8],[5,5,6,6,7],[5,6,6,6,6],[3,3,3,3,17],[3,3,3,4,16],[3,3,3,5,15]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice23u7 : ledger.success floor23u7 (182408895912) :=
  Rack.approved (t := ledger) (D := floor23u7) (v := (182408895912)) (by decide +kernel)

def region23 : Support := (((floor23u0++floor23u1)++(floor23u2++floor23u3))++((floor23u4++floor23u5)++(floor23u6++floor23u7)))

def volume23 : ℤ := ((((12993268338534180) + (26042151909545672)) + ((1034493476067719) + (10838121025876635))) + (((2509940630290667) + (58494558570989)) + ((2735222163594013) + (182408895912))))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income23 : ledger.success region23 volume23 :=
  (Register.success.add (Register.success.add (Register.success.add slice23u0 slice23u1) (Register.success.add slice23u2 slice23u3)) (Register.success.add (Register.success.add slice23u4 slice23u5) (Register.success.add slice23u6 slice23u7)))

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
