import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Tilt
noncomputable section
open V17 Finset MeasureTheory Filter
open scoped Classical
namespace SM4

def knot (m i : ℕ) : ℝ := (i:ℝ)/(4*m)
def bucket (K m i : ℕ) := (big K).filter fun p =>
  knot m i ≤ 1-y K p ∧ 1-y K p < knot m (i+1)
def mass (K m i : ℕ) : ℝ := ∑ p ∈ bucket K m i, 1/(p:ℝ)
def Fine (K m : ℕ) : Prop := 1 ≤ m ∧ h K/100 ≤ (m:ℝ) ∧ (m:ℝ) ≤ h K ∧
  ∀ i ∈ range m, (1/4)/h K ≤ mass K m i
def meanPre (K m i : ℕ) (x : X K) :=
  (∑ p ∈ bucket K m i, pre K x (1-y K p) / (p:ℂ)) / (mass K m i:ℂ)
def sample (K m : ℕ) (x : X K) (s : ℂ) :=
  (∑ i ∈ range m, Complex.exp (-s*(knot m i:ℂ)) * meanPre K m i x) / (4*(m:ℂ))
def sampleCoeff (K m n : ℕ) (s : ℂ) :=
  (∑ i ∈ range m, Complex.exp (-s*(knot m i:ℂ)) *
    ((∑ p ∈ bucket K m i, if y K n ≤ 1-y K p then 1/(p:ℂ) else 0) /
      (mass K m i:ℂ))) / (4*(m:ℂ))
def testCoeff (K n : ℕ) (s : ℂ) :=
  (Complex.exp (-s*(y K n:ℂ)) - Complex.exp (-s*((max (1/4:ℝ) (y K n):ℝ):ℂ))) / s
end SM4
end
