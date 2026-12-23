import Mathlib
import Conjectures.Goldbach.DswCubic.RoughDiscrepancy

section
open scoped Classical
open DswCubicOT.RoughDiscrepancy

noncomputable section
namespace FruitG1Affine.PrimeBand

def mid : Set ℝ := Set.Ico (1/3) (19/40)

def Zc (n : ℕ) (c : ℝ) (I : Set ℝ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(partLabels m),
    let t := ∑ x ∈ S, partWeight n m x
    if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * (t-c) * (-1:ℝ)^Sᶜ.card else 0

end FruitG1Affine.PrimeBand
end
end
