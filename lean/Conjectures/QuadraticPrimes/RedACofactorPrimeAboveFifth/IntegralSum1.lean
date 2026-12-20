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
def floor6u0 : Support := [[4,22]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice6u0 : ledger.success floor6u0 (396979865671134149) :=
  Rack.approved (t := ledger) (D := floor6u0) (v := (396979865671134149)) (by decide +kernel)

def floor6u1 : Support := [[5,21]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice6u1 : ledger.success floor6u1 (382363795753911024) :=
  Rack.approved (t := ledger) (D := floor6u1) (v := (382363795753911024)) (by decide +kernel)

def floor6u2 : Support := [[6,21],[3,24],[8,19],[9,18],[10,17],[11,16],[12,15],[13,14]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice6u2 : ledger.success floor6u2 (2281600476764885382) :=
  Rack.approved (t := ledger) (D := floor6u2) (v := (2281600476764885382)) (by decide +kernel)

def floor6u3 : Support := [[7,20]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice6u3 : ledger.success floor6u3 (389347086943955873) :=
  Rack.approved (t := ledger) (D := floor6u3) (v := (389347086943955873)) (by decide +kernel)

def region6 : Support := ((floor6u0++floor6u1)++(floor6u2++floor6u3))

def volume6 : ℤ := (((396979865671134149) + (382363795753911024)) + ((2281600476764885382) + (389347086943955873)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income6 : ledger.success region6 volume6 :=
  (Register.success.add (Register.success.add slice6u0 slice6u1) (Register.success.add slice6u2 slice6u3))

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
def floor8u0 : Support := [[3,3,3]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice8u0 : ledger.success floor8u0 (-15731583883975334) :=
  Rack.approved (t := ledger) (D := floor8u0) (v := (-15731583883975334)) (by decide +kernel)

def floor8u1 : Support := [[3,3,4]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice8u1 : ledger.success floor8u1 (-35884962533310499) :=
  Rack.approved (t := ledger) (D := floor8u1) (v := (-35884962533310499)) (by decide +kernel)

def floor8u2 : Support := [[3,3,5],[3,4,4]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice8u2 : ledger.success floor8u2 (-184929073338367962) :=
  Rack.approved (t := ledger) (D := floor8u2) (v := (-184929073338367962)) (by decide +kernel)

def floor8u3 : Support := [[3,3,6],[3,4,5],[4,4,4]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice8u3 : ledger.success floor8u3 (-301394886049193307) :=
  Rack.approved (t := ledger) (D := floor8u3) (v := (-301394886049193307)) (by decide +kernel)

def floor8u4 : Support := [[3,4,6],[3,3,7],[3,5,5],[4,4,5]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice8u4 : ledger.success floor8u4 (80689418310084398) :=
  Rack.approved (t := ledger) (D := floor8u4) (v := (80689418310084398)) (by decide +kernel)

def floor8u5 : Support := [[3,5,6],[4,4,6],[3,3,8],[3,4,7],[4,5,5]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice8u5 : ledger.success floor8u5 (617398816321731522) :=
  Rack.approved (t := ledger) (D := floor8u5) (v := (617398816321731522)) (by decide +kernel)

def floor8u6 : Support := [[3,6,6],[4,5,6],[3,3,9],[3,4,8],[3,5,7],[4,4,7],[5,5,5]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice8u6 : ledger.success floor8u6 (1225235801204666088) :=
  Rack.approved (t := ledger) (D := floor8u6) (v := (1225235801204666088)) (by decide +kernel)

def region8 : Support := ((floor8u0++(floor8u1++floor8u2))++((floor8u3++floor8u4)++(floor8u5++floor8u6)))

def volume8 : ℤ := (((-15731583883975334) + ((-35884962533310499) + (-184929073338367962))) + (((-301394886049193307) + (80689418310084398)) + ((617398816321731522) + (1225235801204666088))))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income8 : ledger.success region8 volume8 :=
  (Register.success.add (Register.success.add slice8u0 (Register.success.add slice8u1 slice8u2)) (Register.success.add (Register.success.add slice8u3 slice8u4) (Register.success.add slice8u5 slice8u6)))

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
def floor11u0 : Support := [[3,6,12],[4,6,11],[5,6,10],[6,6,9],[6,7,8],[3,3,15],[3,4,14],[3,5,13],[3,7,11],[3,8,10]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice11u0 : ledger.success floor11u0 (309124009203674887) :=
  Rack.approved (t := ledger) (D := floor11u0) (v := (309124009203674887)) (by decide +kernel)

def floor11u1 : Support := [[3,9,9],[4,4,13],[4,5,12],[4,7,10],[4,8,9],[5,5,11],[5,7,9],[5,8,8],[7,7,7]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice11u1 : ledger.success floor11u1 (220182344398348091) :=
  Rack.approved (t := ledger) (D := floor11u1) (v := (220182344398348091)) (by decide +kernel)

def floor11u2 : Support := [[3,6,13],[4,6,12],[5,6,11],[6,6,10],[6,7,9],[6,8,8],[3,3,16],[3,4,15],[3,5,14],[3,7,12]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice11u2 : ledger.success floor11u2 (194680802766791474) :=
  Rack.approved (t := ledger) (D := floor11u2) (v := (194680802766791474)) (by decide +kernel)

def floor11u3 : Support := [[3,8,11],[3,9,10],[4,4,14],[4,5,13],[4,7,11],[4,8,10],[4,9,9],[5,5,12],[5,7,10],[5,8,9]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice11u3 : ledger.success floor11u3 (189754166189761865) :=
  Rack.approved (t := ledger) (D := floor11u3) (v := (189754166189761865)) (by decide +kernel)

def floor11u4 : Support := [[7,7,8]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice11u4 : ledger.success floor11u4 (13253890611139017) :=
  Rack.approved (t := ledger) (D := floor11u4) (v := (13253890611139017)) (by decide +kernel)

def region11 : Support := ((floor11u0++floor11u1)++(floor11u2++(floor11u3++floor11u4)))

def volume11 : ℤ := (((309124009203674887) + (220182344398348091)) + ((194680802766791474) + ((189754166189761865) + (13253890611139017))))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income11 : ledger.success region11 volume11 :=
  (Register.success.add (Register.success.add slice11u0 slice11u1) (Register.success.add slice11u2 (Register.success.add slice11u3 slice11u4)))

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
def floor13u0 : Support := [[3,6,16],[4,6,15],[5,6,14],[6,6,13],[6,7,12],[6,8,11],[6,9,10],[3,3,19],[3,4,18],[3,5,17]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice13u0 : ledger.success floor13u0 (130666931439934848) :=
  Rack.approved (t := ledger) (D := floor13u0) (v := (130666931439934848)) (by decide +kernel)

def floor13u1 : Support := [[3,7,15],[3,8,14],[3,9,13],[3,10,12],[3,11,11],[4,4,17],[4,5,16],[4,7,14],[4,8,13],[4,9,12]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice13u1 : ledger.success floor13u1 (127222504481935336) :=
  Rack.approved (t := ledger) (D := floor13u1) (v := (127222504481935336)) (by decide +kernel)

def floor13u2 : Support := [[4,10,11],[5,5,15],[5,7,13],[5,8,12],[5,9,11],[5,10,10],[7,7,11],[7,8,10],[7,9,9],[8,8,9]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice13u2 : ledger.success floor13u2 (76672265731875770) :=
  Rack.approved (t := ledger) (D := floor13u2) (v := (76672265731875770)) (by decide +kernel)

def floor13u3 : Support := [[3,6,17],[4,6,16],[5,6,15],[6,6,14],[6,7,13],[6,8,12],[6,9,11],[6,10,10],[3,3,20],[3,4,19]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice13u3 : ledger.success floor13u3 (98230270707696840) :=
  Rack.approved (t := ledger) (D := floor13u3) (v := (98230270707696840)) (by decide +kernel)

def floor13u4 : Support := [[3,5,18],[3,7,16],[3,8,15],[3,9,14],[3,10,13],[3,11,12],[4,4,18],[4,5,17],[4,7,15],[4,8,14]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice13u4 : ledger.success floor13u4 (108628032037864626) :=
  Rack.approved (t := ledger) (D := floor13u4) (v := (108628032037864626)) (by decide +kernel)

def floor13u5 : Support := [[4,9,13],[4,10,12],[4,11,11],[5,5,16],[5,7,14],[5,8,13],[5,9,12],[5,10,11],[7,7,12],[7,8,11]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice13u5 : ledger.success floor13u5 (56619394211226447) :=
  Rack.approved (t := ledger) (D := floor13u5) (v := (56619394211226447)) (by decide +kernel)

def region13 : Support := ((floor13u0++(floor13u1++floor13u2))++(floor13u3++(floor13u4++floor13u5)))

def volume13 : ℤ := (((130666931439934848) + ((127222504481935336) + (76672265731875770))) + ((98230270707696840) + ((108628032037864626) + (56619394211226447))))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income13 : ledger.success region13 volume13 :=
  (Register.success.add (Register.success.add slice13u0 (Register.success.add slice13u1 slice13u2)) (Register.success.add slice13u3 (Register.success.add slice13u4 slice13u5)))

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
