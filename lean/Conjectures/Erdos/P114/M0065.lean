import Conjectures.Erdos.P114.M0013
import Mathlib.Data.Fintype.Fin
open Finset
namespace EHP.Certificates
def peelCap (g : Array ℕ) (j : ℕ) : ℚ := (g[j]?.getD 0:ℚ)/10^50
def peelMean (n j : ℕ) : ℚ := (Nat.fast_choose n j:ℚ)*((1000/433)/(n:ℚ))^j
def peelNewton (g : Array ℕ) (j : ℕ) (h : ℚ) : ℚ :=
  (∑ i∈range j, if j-i=1 then 0 else peelCap g i*(1000/433)*h^(j-i-1))/(j:ℚ)
def peelWeight (m k d : ℕ) : ℚ :=
  |(if d=0 then 0 else (Nat.fast_choose k (d-1):ℚ))-(m:ℚ)*Nat.fast_choose k d|
def peelTranslated (m j : ℕ) (prev : Array ℕ) (h s : ℚ) : ℚ :=
  ∑ q∈range (m+1), peelCap prev q*s^q*(h/(m:ℚ))^(j-q)*peelWeight m (m-q) (m+1-j)
inductive PeelInterval where
  | newton (upper : ℚ)
  | translated (upper share scale : ℚ)
def PeelInterval.upper : PeelInterval → ℚ
  | .newton h | .translated h _ _ => h
def PeelInterval.valid (c : PeelInterval) (m j : ℕ) (prev curr : Array ℕ) (lo : ℚ) : Prop :=
  lo≤c.upper ∧ c.upper≤1 ∧ match c with
    | .newton h => peelNewton curr j h≤peelCap curr j
    | .translated h b s =>
      0≤b ∧ b<1 ∧ 0<s ∧ 1≤((m:ℚ)+1)*(b/(1+(m:ℚ)*b))*lo+(1-b)*s ∧
      peelTranslated m j prev h s≤peelCap curr j
instance instDecidablePeelInterval (c : PeelInterval) (m j : ℕ) (prev curr : Array ℕ) (lo : ℚ) :
    Decidable (c.valid m j prev curr lo) := by cases c <;> unfold PeelInterval.valid <;> infer_instance
def peelCover (m j : ℕ) (prev curr : Array ℕ) (lo : ℚ) : List PeelInterval → Bool
  | [] => decide (1≤lo)
  | c::cs => decide (c.valid m j prev curr lo) && peelCover m j prev curr c.upper cs
inductive PeelCoefficientProof where
  | mean
  | intervals (cells : List PeelInterval)
def PeelCoefficientProof.valid (p : PeelCoefficientProof) (m j : ℕ) (prev curr : Array ℕ) : Prop :=
  match p with
  | .mean => peelMean (m+1) j≤peelCap curr j
  | .intervals cells => peelCover m j prev curr 0 cells=true
instance instDecidablePeelCoefficient (p : PeelCoefficientProof) (m j : ℕ) (prev curr : Array ℕ) :
    Decidable (p.valid m j prev curr) := by cases p <;> unfold PeelCoefficientProof.valid <;> infer_instance
end EHP.Certificates
