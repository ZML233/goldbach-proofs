import Conjectures.Erdos.P114.M0013
import Conjectures.Erdos.P114.M0273
import Mathlib.Data.Fintype.Fin
open Finset
namespace EHP.Certificates
def samplingPiLower : ℚ := 31415926/10000000
def samplingPiUpper : ℚ := 31415927/10000000
def samplingAngleUpper (k : ℕ) : ℚ := samplingPiUpper/(2*(k:ℚ))
def samplingSinLower (k : ℕ) : ℚ :=
  samplingPiLower/(2*(k:ℚ))-(samplingAngleUpper k)^3/6
def samplingCosLower (k : ℕ) : ℚ := 1-(samplingAngleUpper k)^2/2
def samplingUpper (n k : ℕ) : ℚ :=
  2*samplingPiUpper*((n-k:ℕ):ℚ)*
    (1/((k:ℚ)*samplingSinLower k)-2/samplingPiUpper+
    4*(2/samplingPiLower-samplingCosLower k/((k:ℚ)*samplingAngleUpper k))/
      (2*(n:ℚ)-1)*(95/117:ℚ)^n)
def descentEntry (bounds : Array ℕ) (j : ℕ) : ℚ := (bounds[j]?.getD 0:ℚ)/100000000000000
def descentChooseRatio (n m j : ℕ) : ℚ :=
  (Nat.fast_choose n j:ℚ)/(Nat.fast_choose m j:ℚ)
def descentPowerBound (m h : ℕ) : ℚ :=
  if h=1 then 0 else 1+(1000/433-1)*((1000/433+1)/((m:ℚ)-1))^(h-1)
structure DerivativeDescentStep where
  k : ℕ
  radius : ℚ
  energyScale : ℚ
  sample : ℚ
  unitCoefficients : Array ℕ
  after : Array ℕ
namespace DerivativeDescentStep
def unit (s : DerivativeDescentStep) (j : ℕ) : ℚ :=
  (s.unitCoefficients[j]?.getD 0:ℚ) / 10^50
def rootTerm (s : DerivativeDescentStep) (n : ℕ) (old : Array ℕ) (j : ℕ)
    (line : ℚ := 49/60) : ℚ :=
  let fresh := s.unit j*((line/s.radius+s.sample)/(913/500))^j
  if 2≤j ∧ j<old.size then
    min (descentEntry old j / descentChooseRatio n (n-s.k) j / s.radius^j) fresh
  else fresh
def nextCap (s : DerivativeDescentStep) (n : ℕ) (old : Array ℕ) (j : ℕ) : ℚ :=
  let fresh := descentChooseRatio n (n-s.k) j*s.unit j*s.energyScale^j
  if 2≤j ∧ j<old.size then min (descentEntry old j) fresh else fresh
def valid (s : DerivativeDescentStep) (n : ℕ) (old : Array ℕ) (line : ℚ := 49/60) : Prop :=
  let m := n-s.k
  2≤s.k ∧ s.k+5≤n ∧ 0<s.radius ∧ 0≤s.sample ∧
  0<samplingSinLower s.k ∧ 0≤samplingCosLower s.k ∧ samplingUpper n s.k≤s.sample ∧
  ((1≤s.unit 0 ∧ (∀ i : Fin (m-1), let j := (i:ℕ)+2
    min ((Nat.fast_choose m j:ℚ)*((1000/433)/(m:ℚ))^j)
      ((∑ l∈range j, s.unit l*descentPowerBound m (j-l))/(j:ℚ)) ≤ s.unit j)) ∨
    (2≤m ∧ m≤17 ∧ s.unitCoefficients=PeeledRoots.peeledRow m)) ∧
  (line+s.sample*s.radius≤(913/500:ℚ)*s.radius ∨
    (∑ i∈range m, s.rootTerm n old (m-i) line)<1) ∧
  (line+s.sample*s.radius)/(913/500)≤s.energyScale ∧
  s.after.size=m+1 ∧ (∀ i : Fin (m-1), let j := (i:ℕ)+2
    s.nextCap n old j ≤ descentEntry s.after j)
instance (s : DerivativeDescentStep) (n : ℕ) (old : Array ℕ) (line : ℚ) :
    Decidable (s.valid n old line) := by
  unfold valid
  infer_instance
end DerivativeDescentStep
end EHP.Certificates
