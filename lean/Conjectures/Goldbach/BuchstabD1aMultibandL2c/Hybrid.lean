import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Weighted
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Geometry
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkFourier

/- A list of prime windows sharing one level and one sieve parity. -/
noncomputable section
namespace L2cCurve
open Finset Filter WangSieve L2cAlt Goldbach.Dyadic2k.HighModulus
open Dyadic2k.RI (oddTotientMass)

def MarkFit (N : ℕ) (L : List (Finset ℕ)) (l : Box) : Prop :=
  List.Forall₂ (fun s w => s ⊆ WangS4.marks N w.1 w.2) L l

def HighRoute (l : Box) (g : ℝ) (u : Bool) : Prop :=
  ∃ H, g + center l = H-0.00007 ∧ 0.57 ≤ H ∧
    ((H ≤ 0.5711 ∧ GoodFit l H) ∨ (u = true ∧ H ≤ 0.578 ∧ ZoneFit l H))

def lineW (N : ℕ) (η g : ℝ) (u : Bool) (L : List (Finset ℕ)) (a : Weight) :=
  a * ((L.map BB.Mark.tags).prod * tail N η (cutR g) (g+0.000002) u)

def HybridEstimate : Prop :=
  DirichletGRH → ∀ {l : Box} {g η e : ℝ} {u : Bool},
    Leaf l g u false → HighRoute l g u →
    0 < η → η < min (cutR g) (1/10^10) → 0 < e →
    ∀ᶠ N : ℕ in atTop, Even N → ∀ L : List (Finset ℕ),
      MarkFit N L l → L.Pairwise Disjoint → ∀ a : Weight, Seed η N a →
        let w := lineW N η g u L a
        |FIGold.upperSum N w - (N:ℝ) * oddTotientMass (WangS7.hbMax (Nat.clog 2 N)) w| ≤
          e * base N

end L2cCurve
end
