import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
namespace EHP
def interpolationRootCoefficient {𝕜 : Type*} [Field 𝕜] (m : ℕ) (A : 𝕜) (i : ℕ) : 𝕜 :=
  let S := 1000*A/433
  let D := (S+A)/((m:𝕜)-1)
  match i with
  | 0 => 1
  | 1 => 0
  | 2 => (A^2+(S-A)*D)/2
  | 3 => (A^3+(S-A)*D^2)/3
  | j+4 => (Nat.fast_choose m (j+4):𝕜)*(S/(m:𝕜))^(j+4)
def interpolationSliceBound {𝕜 : Type*} [Field 𝕜] (n k : ℕ) (A s H v : 𝕜) (j : ℕ) : 𝕜 :=
  s*(2*s)^(k-(j+1))*(n.descFactorial k:𝕜)*v^(n-k)/(j.factorial:𝕜)+
    (Nat.fast_choose n j:𝕜)*(H+(1000*A/433)/((n-k:ℕ):𝕜))^(n-j)
def interpolationCoefficientBound {𝕜 : Type*} [Field 𝕜] (n k : ℕ) (A : 𝕜) (U : ℕ → 𝕜)
    (j : ℕ) : 𝕜 :=
  if j<k then U j else
    ((Nat.fast_choose n (n-j):𝕜)/(Nat.fast_choose (n-k) (n-j):𝕜))*interpolationRootCoefficient (n-k) A (n-j)
end EHP
