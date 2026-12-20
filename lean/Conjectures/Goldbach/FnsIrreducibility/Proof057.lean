import Mathlib

/- OrbitPoly13 -/
section
namespace FNSBridge.Mod13
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

def curve (q t : K) : K :=
  -q^4*t^2 + 2*q^4*t - q^4 + 3*q^3*t^2 - 4*q^3*t - 6*q^2*t^2 + 9*q^2*t + q*t^3 + q*t^2 - 5*q*t + t
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

def discN (q t : K) : K :=
  -t^2*(q^3*t^2 + 3*q^2*t^2 - 20*q^2*t + 16*q^2 + 3*q*t^2 + 5*q*t - 8*q + t^2 - 2*t + 1)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

def discD (q t : K) : K := q*(t - 1)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

def discQ (q t : K) := discN q t / discD q t
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

def fourN (q t : K) : K :=
  q^4*t^4 + 4*q^3*t^4 - 20*q^3*t^3 + 16*q^3*t^2 + 6*q^2*t^4 - 20*q^2*t^3 + 38*q^2*t^2 - 40*q^2*t +
      16*q^2 + 4*q*t^4 - 4*q*t^3 - 12*q*t^2 + 20*q*t - 8*q + t^4 - 4*t^3 + 6*t^2 - 4*t + 1
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

def fourD (q t : K) : K := q^2*(t - 1)^2
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

def fourQ (q t : K) := fourN q t / fourD q t
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

def orbitN (q t : K) : K :=
  -t*(q - t)*(q*t - 2*q + 1)*(q^2*t - q^2 - q*t + t)^2
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

def orbitD (q t : K) : K := q*(q - 1)^3*(t - 1)^2
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

def orbitQ (q t : K) := orbitN q t / orbitD q t
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

def facN (q t : K) : K :=
  -q^4*t + 4*q^3*t + 2*q^3 - 10*q^2*t - q^2 + 2*q*t^2 + 6*q*t - t^2 - t
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

def facD (q _t : K) : K := (q - 1)^3
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

def facQ (q t : K) := facN q t / facD q t
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

def hauptN (q t : K) : K :=
  q^6*t - q^6 - 2*q^5*t - 2*q^5 + 2*q^4*t + 11*q^4 - q^3*t^2 + 6*q^3*t - 22*q^3 - q^2*t^2 -
      7*q^2*t + 20*q^2 + q*t^2 + 2*q*t - 8*q + 1
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

def hauptD (q _t : K) : K := q*(q - 1)^4
set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in

def hauptQ (q t : K) := hauptN q t / hauptD q t

end FNSBridge.Mod13
end
