import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Window
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace V17
def near (G : ℂ → ℂ) (K : ℕ) (x : X K) (b : ℝ) (v : ℂ) (d : ℝ) : Prop :=
  ∀ w : ℂ, ‖w‖ ≤ 6 →
    ‖F G K x ((b:ℂ) + w / (h K:ℂ)) / (‖v‖:ℂ) -
      2 * Complex.cos (w + (((theta G b).re + Complex.arg v : ℝ):ℂ))‖ ≤ d^2
def positiveSum (K : ℕ) (s : Finset ℕ) (x : X K) (z : ℂ) :=
  ∑ n ∈ s, e (2*Real.pi*x (Fin.ofNat (K+1) n)) *
    Complex.exp (-Complex.I*z*(Real.log n:ℂ)) / (Real.sqrt n:ℂ)
def pureSum (K : ℕ) (s : Finset ℕ) (x : X K) (z : ℂ) :=
  ∑ n ∈ s, mult K x n * Complex.exp (-Complex.I*z*(Real.log n:ℂ)) / (Real.sqrt n:ℂ)
def headSet (K : ℕ) (H : ℝ) : Finset ℕ :=
  (Icc 1 K).filter fun (n : ℕ) => Real.log n ≤ H
def tailSet (K : ℕ) : Finset ℕ :=
  (Icc 1 K).filter fun (n : ℕ) => (K:ℝ) / (h K)^2 < n
def bandValue (K : ℕ) (ε c : ℝ) (r : ℤ) (y : Ω K) :=
  block K (low K ε) c y.2 + block K (side K ε) c y.2 / zed (P K) (M K ε) r
def bandEvent (K : ℕ) (ε c : ℝ) :=
  {y : Ω K | amp K ε (block K (low K ε) c y.2) (block K (side K ε) c y.2)}
end V17
end
