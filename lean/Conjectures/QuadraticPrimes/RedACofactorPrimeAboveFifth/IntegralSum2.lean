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
def floor4u0 : Support := [[6,18],[3,21],[4,20],[5,19],[7,17],[8,16],[9,15],[10,14],[11,13],[12,12]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice4u0 : ledger.success floor4u0 (3733918681258742539) :=
  Rack.approved (t := ledger) (D := floor4u0) (v := (3733918681258742539)) (by decide +kernel)

def floor4u1 : Support := [[6,19],[8,17],[9,16],[10,15],[11,14],[12,13]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice4u1 : ledger.success floor4u1 (2180815923759007744) :=
  Rack.approved (t := ledger) (D := floor4u1) (v := (2180815923759007744)) (by decide +kernel)

def floor4u2 : Support := [[5,20]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice4u2 : ledger.success floor4u2 (418828912644906778) :=
  Rack.approved (t := ledger) (D := floor4u2) (v := (418828912644906778)) (by decide +kernel)

def floor4u3 : Support := [[7,18]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice4u3 : ledger.success floor4u3 (440923175781783309) :=
  Rack.approved (t := ledger) (D := floor4u3) (v := (440923175781783309)) (by decide +kernel)

def floor4u4 : Support := [[3,22]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice4u4 : ledger.success floor4u4 (412117766689012412) :=
  Rack.approved (t := ledger) (D := floor4u4) (v := (412117766689012412)) (by decide +kernel)

def region4 : Support := ((floor4u0++floor4u1)++(floor4u2++(floor4u3++floor4u4)))

def volume4 : ℤ := (((3733918681258742539) + (2180815923759007744)) + ((418828912644906778) + ((440923175781783309) + (412117766689012412))))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income4 : ledger.success region4 volume4 :=
  (Register.success.add (Register.success.add slice4u0 slice4u1) (Register.success.add slice4u2 (Register.success.add slice4u3 slice4u4)))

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
def floor7u0 : Support := [[4,23]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice7u0 : ledger.success floor7u0 (337258888449975371) :=
  Rack.approved (t := ledger) (D := floor7u0) (v := (337258888449975371)) (by decide +kernel)

def floor7u1 : Support := [[5,22]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice7u1 : ledger.success floor7u1 (335087858547366652) :=
  Rack.approved (t := ledger) (D := floor7u1) (v := (335087858547366652)) (by decide +kernel)

def floor7u2 : Support := [[6,22],[3,25],[4,24],[8,20],[9,19],[10,18],[11,17],[12,16],[13,15],[14,14]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice7u2 : ledger.success floor7u2 (1263733103283653691) :=
  Rack.approved (t := ledger) (D := floor7u2) (v := (1263733103283653691)) (by decide +kernel)

def floor7u3 : Support := [[5,23]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice7u3 : ledger.success floor7u3 (138644057220584790) :=
  Rack.approved (t := ledger) (D := floor7u3) (v := (138644057220584790)) (by decide +kernel)

def floor7u4 : Support := [[7,21]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice7u4 : ledger.success floor7u4 (242488245275643544) :=
  Rack.approved (t := ledger) (D := floor7u4) (v := (242488245275643544)) (by decide +kernel)

def floor7u5 : Support := [[6,23]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice7u5 : ledger.success floor7u5 (51750649939878740) :=
  Rack.approved (t := ledger) (D := floor7u5) (v := (51750649939878740)) (by decide +kernel)

def floor7u6 : Support := [[7,22]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice7u6 : ledger.success floor7u6 (117841210920950885) :=
  Rack.approved (t := ledger) (D := floor7u6) (v := (117841210920950885)) (by decide +kernel)

def floor7u7 : Support := [[7,23]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice7u7 : ledger.success floor7u7 (13264954299057015) :=
  Rack.approved (t := ledger) (D := floor7u7) (v := (13264954299057015)) (by decide +kernel)

def region7 : Support := (((floor7u0++floor7u1)++(floor7u2++floor7u3))++((floor7u4++floor7u5)++(floor7u6++floor7u7)))

def volume7 : ℤ := ((((337258888449975371) + (335087858547366652)) + ((1263733103283653691) + (138644057220584790))) + (((242488245275643544) + (51750649939878740)) + ((117841210920950885) + (13264954299057015))))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income7 : ledger.success region7 volume7 :=
  (Register.success.add (Register.success.add (Register.success.add slice7u0 slice7u1) (Register.success.add slice7u2 slice7u3)) (Register.success.add (Register.success.add slice7u4 slice7u5) (Register.success.add slice7u6 slice7u7)))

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
def floor9u0 : Support := [[3,6,7],[4,6,6],[5,5,6],[3,3,10],[3,4,9],[3,5,8],[4,4,8],[4,5,7]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice9u0 : ledger.success floor9u0 (1573405055480799405) :=
  Rack.approved (t := ledger) (D := floor9u0) (v := (1573405055480799405)) (by decide +kernel)

def floor9u1 : Support := [[3,6,8],[4,6,7],[5,6,6],[3,3,11],[3,4,10],[3,5,9],[3,7,7],[4,4,9],[4,5,8],[5,5,7]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice9u1 : ledger.success floor9u1 (1569989383952165705) :=
  Rack.approved (t := ledger) (D := floor9u1) (v := (1569989383952165705)) (by decide +kernel)

def floor9u2 : Support := [[3,6,9],[4,6,8],[5,6,7],[6,6,6],[3,3,12],[3,4,11],[3,5,10],[3,7,8],[4,4,10],[4,5,9]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice9u2 : ledger.success floor9u2 (1195257041601776061) :=
  Rack.approved (t := ledger) (D := floor9u2) (v := (1195257041601776061)) (by decide +kernel)

def floor9u3 : Support := [[4,7,7],[5,5,8]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice9u3 : ledger.success floor9u3 (185457797662244595) :=
  Rack.approved (t := ledger) (D := floor9u3) (v := (185457797662244595)) (by decide +kernel)

def region9 : Support := ((floor9u0++floor9u1)++(floor9u2++floor9u3))

def volume9 : ℤ := (((1573405055480799405) + (1569989383952165705)) + ((1195257041601776061) + (185457797662244595)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income9 : ledger.success region9 volume9 :=
  (Register.success.add (Register.success.add slice9u0 slice9u1) (Register.success.add slice9u2 slice9u3))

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
def floor15u0 : Support := [[3,7,18],[4,7,17],[5,7,16],[7,7,14],[7,8,13],[7,9,12],[7,10,11]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice15u0 : ledger.success floor15u0 (11154144454951350) :=
  Rack.approved (t := ledger) (D := floor15u0) (v := (11154144454951350)) (by decide +kernel)

def floor15u1 : Support := [[3,6,20],[4,6,19],[5,6,18],[6,6,17],[6,7,16],[6,8,15],[6,9,14],[6,10,13],[6,11,12],[3,3,23]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice15u1 : ledger.success floor15u1 (0) :=
  Rack.approved (t := ledger) (D := floor15u1) (v := (0)) (by decide +kernel)

def floor15u2 : Support := [[3,4,22],[3,7,19],[4,7,18],[5,7,17],[7,7,15],[7,8,14],[7,9,13],[7,10,12],[7,11,11]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice15u2 : ledger.success floor15u2 (0) :=
  Rack.approved (t := ledger) (D := floor15u2) (v := (0)) (by decide +kernel)

def floor15u3 : Support := [[6,7,17],[3,4,23],[3,7,20],[4,7,19],[5,7,18],[7,7,16],[7,8,15],[7,9,14],[7,10,13],[7,11,12]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice15u3 : ledger.success floor15u3 (0) :=
  Rack.approved (t := ledger) (D := floor15u3) (v := (0)) (by decide +kernel)

def floor15u4 : Support := [[3,3,3,3]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice15u4 : ledger.success floor15u4 (3387997886293445) :=
  Rack.approved (t := ledger) (D := floor15u4) (v := (3387997886293445)) (by decide +kernel)

def floor15u5 : Support := [[3,3,3,4]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice15u5 : ledger.success floor15u5 (15361251685314196) :=
  Rack.approved (t := ledger) (D := floor15u5) (v := (15361251685314196)) (by decide +kernel)

def floor15u6 : Support := [[3,3,3,5],[3,3,4,4]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice15u6 : ledger.success floor15u6 (69910598798712756) :=
  Rack.approved (t := ledger) (D := floor15u6) (v := (69910598798712756)) (by decide +kernel)

def floor15u7 : Support := [[3,3,3,6],[3,3,4,5],[3,4,4,4]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice15u7 : ledger.success floor15u7 (177044076984309389) :=
  Rack.approved (t := ledger) (D := floor15u7) (v := (177044076984309389)) (by decide +kernel)

def floor15u8 : Support := [[3,3,4,6],[3,3,3,7],[3,3,5,5],[3,4,4,5],[4,4,4,4]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice15u8 : ledger.success floor15u8 (197494769532780368) :=
  Rack.approved (t := ledger) (D := floor15u8) (v := (197494769532780368)) (by decide +kernel)

def floor15u9 : Support := [[3,3,5,6],[3,4,4,6],[3,3,3,8],[3,3,4,7],[3,4,5,5],[4,4,4,5]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice15u9 : ledger.success floor15u9 (122968709186734095) :=
  Rack.approved (t := ledger) (D := floor15u9) (v := (122968709186734095)) (by decide +kernel)

def floor15u10 : Support := [[3,3,6,6],[3,4,5,6],[4,4,4,6],[3,3,3,9],[3,3,4,8],[3,3,5,7],[3,4,4,7],[3,5,5,5],[4,4,5,5]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice15u10 : ledger.success floor15u10 (-23648505713532469) :=
  Rack.approved (t := ledger) (D := floor15u10) (v := (-23648505713532469)) (by decide +kernel)

def floor15u11 : Support := [[3,3,6,7],[3,4,6,6],[3,5,5,6],[4,4,5,6],[3,3,3,10],[3,3,4,9],[3,3,5,8],[3,4,4,8],[3,4,5,7],[4,4,4,7],[4,5,5,5]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice15u11 : ledger.success floor15u11 (-224522179577764617) :=
  Rack.approved (t := ledger) (D := floor15u11) (v := (-224522179577764617)) (by decide +kernel)

def floor15u12 : Support := [[3,3,6,8],[3,4,6,7],[3,5,6,6],[4,4,6,6],[4,5,5,6],[3,3,3,11],[3,3,4,10],[3,3,5,9],[3,3,7,7],[3,4,4,9],[3,4,5,8],[3,5,5,7],[4,4,4,8],[4,4,5,7],[5,5,5,5]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice15u12 : ledger.success floor15u12 (-392736247954989967) :=
  Rack.approved (t := ledger) (D := floor15u12) (v := (-392736247954989967)) (by decide +kernel)

def floor15u13 : Support := [[3,3,6,9],[3,4,6,8],[3,5,6,7],[3,6,6,6],[4,4,6,7],[4,5,6,6],[5,5,5,6],[3,3,3,12],[3,3,4,11],[3,3,5,10],[3,3,7,8],[3,4,4,10],[3,4,5,9],[3,4,7,7],[3,5,5,8],[4,4,4,9],[4,4,5,8],[4,5,5,7]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice15u13 : ledger.success floor15u13 (-481217296346042225) :=
  Rack.approved (t := ledger) (D := floor15u13) (v := (-481217296346042225)) (by decide +kernel)

def region15 : Support := (((floor15u0++(floor15u1++floor15u2))++((floor15u3++floor15u4)++(floor15u5++floor15u6)))++((floor15u7++(floor15u8++floor15u9))++((floor15u10++floor15u11)++(floor15u12++floor15u13))))

def volume15 : ℤ := ((((11154144454951350) + ((0) + (0))) + (((0) + (3387997886293445)) + ((15361251685314196) + (69910598798712756)))) + (((177044076984309389) + ((197494769532780368) + (122968709186734095))) + (((-23648505713532469) + (-224522179577764617)) + ((-392736247954989967) + (-481217296346042225)))))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income15 : ledger.success region15 volume15 :=
  (Register.success.add (Register.success.add (Register.success.add slice15u0 (Register.success.add slice15u1 slice15u2)) (Register.success.add (Register.success.add slice15u3 slice15u4) (Register.success.add slice15u5 slice15u6))) (Register.success.add (Register.success.add slice15u7 (Register.success.add slice15u8 slice15u9)) (Register.success.add (Register.success.add slice15u10 slice15u11) (Register.success.add slice15u12 slice15u13))))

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
def floor18u0 : Support := [[3,3,4,15],[3,4,4,14],[3,4,7,11],[3,4,8,10],[3,4,9,9],[4,4,7,10],[4,4,8,9],[4,5,5,11],[4,5,7,9]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice18u0 : ledger.success floor18u0 (-50171246212247493) :=
  Rack.approved (t := ledger) (D := floor18u0) (v := (-50171246212247493)) (by decide +kernel)

def floor18u1 : Support := [[3,3,6,14],[3,4,6,13],[3,5,6,12],[3,6,6,11],[3,6,8,9],[4,4,6,12],[4,5,6,11],[4,6,6,10],[4,6,8,8],[5,6,7,8],[6,6,6,8],[6,6,7,7],[3,3,3,17],[3,3,4,16],[3,3,5,15],[3,3,7,13],[3,3,8,12],[3,3,9,11],[3,3,10,10],[3,4,4,15],[3,4,5,14],[3,4,7,12],[3,4,8,11],[3,4,9,10],[3,5,5,13],[3,5,7,11],[3,5,8,10],[3,5,9,9],[3,7,7,9],[3,7,8,8]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice18u1 : ledger.success floor18u1 (-62456018726517936) :=
  Rack.approved (t := ledger) (D := floor18u1) (v := (-62456018726517936)) (by decide +kernel)

def floor18u2 : Support := [[4,4,4,14],[4,4,5,13],[4,4,7,11],[4,4,8,10],[4,4,9,9],[4,5,5,12],[4,5,7,10],[4,5,8,9],[4,7,7,8],[5,5,5,11],[5,5,7,9],[5,5,8,8],[5,7,7,7]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice18u2 : ledger.success floor18u2 (-9942526883038261) :=
  Rack.approved (t := ledger) (D := floor18u2) (v := (-9942526883038261)) (by decide +kernel)

def floor18u3 : Support := [[3,6,7,10],[4,6,7,9]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem slice18u3 : ledger.success floor18u3 (-15954990489014204) :=
  Rack.approved (t := ledger) (D := floor18u3) (v := (-15954990489014204)) (by decide +kernel)

def region18 : Support := ((floor18u0++floor18u1)++(floor18u2++floor18u3))

def volume18 : ℤ := (((-50171246212247493) + (-62456018726517936)) + ((-9942526883038261) + (-15954990489014204)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 14000000 in
theorem income18 : ledger.success region18 volume18 :=
  (Register.success.add (Register.success.add slice18u0 slice18u1) (Register.success.add slice18u2 slice18u3))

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
