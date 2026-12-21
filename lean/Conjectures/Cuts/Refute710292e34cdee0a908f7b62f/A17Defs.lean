import Mathlib
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace V17
abbrev X (K : ℕ) := Fin (K+1) → ℝ
abbrev Ω (K : ℕ) := X K × X K
def μ (K : ℕ) : Measure (X K) := volume.restrict (Set.Icc (0 : X K) (fun _ => 1))
def law (K : ℕ) : Measure (Ω K) := (μ K).prod (μ K)
def e (x : ℝ) : ℂ := Complex.exp (Complex.I * x)
def h (K : ℕ) := Real.log (K:ℝ)
def t (K : ℕ) := 2*Real.pi*(K:ℝ)^2
def len (K : ℕ) := 2 * Real.sqrt (t K)
def lam (K : ℕ) := len K / K
def center (K j : ℕ) := t K + ((j:ℝ)+1/2)*lam K
def inner (K j : ℕ) : Prop := 1 ≤ j ∧ 100*j ≤ K
def R (K : ℕ) (ε : ℝ) : ℝ := (h K) ^ (ε / 100)
def B (K : ℕ) (ε : ℝ) := (R K ε)^10
def P (K : ℕ) : ℕ := 2 * ⌈10*h K⌉₊
def M (K : ℕ) (ε : ℝ) : ℕ := ⌊(R K ε)^20⌋₊
def delta (K : ℕ) := 2*h K / P K
def freq (K : ℕ) (ε : ℝ) := 4 * (M K ε:ℝ) * delta K
def u (K : ℕ) (ε : ℝ) (i j : ℕ) := (4*(M K ε:ℝ)+i-j)*delta K
def L (K : ℕ) (ε : ℝ) (i j : ℕ) := 2*h K + u K ε i j
def grid (p : ℕ) : Finset ℤ := Ico (-((p/2:ℕ):ℤ)) ((p:ℤ)-(p/2:ℕ))
def a (K : ℕ) (c : ℝ) (r : ℤ) := c + r * Real.pi / h K
def zed (p m : ℕ) (r : ℤ) := e (4*m*(2*Real.pi*r/p))
def ker (p m : ℕ) (r : ℤ) : ℝ :=
  ‖(∑ i ∈ range m, e (i*(2*Real.pi*r/p))) / (m:ℂ)‖^2
def wt (p m : ℕ) (r : ℤ) := (m:ℝ)/p * ker p m r
def hat (x : ℝ) := max 0 (1 - |x| / Real.pi)
def LG (G : ℂ → ℂ) : Prop :=
  G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) ∧
  ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w
def theta (G : ℂ → ℂ) (z : ℂ) :=
  (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I) - z*(Real.log Real.pi:ℂ)/2
def rr (K : ℕ) (z : ℂ) :=
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let c := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*c
def F (G : ℂ → ℂ) (K : ℕ) (x : X K) (z : ℂ) :=
  rr K z + ∑ n ∈ Icc 1 K, 2 * Complex.cos (theta G z +
    ((2*Real.pi*x (Fin.ofNat (K+1) n):ℝ):ℂ) - z * (Real.log n:ℂ)) / (Real.sqrt n:ℂ)
def low (K : ℕ) (ε : ℝ) : Finset ℕ := (Icc 1 K).filter fun (n : ℕ) => Real.log n ≤ B K ε
def side (K : ℕ) (ε : ℝ) : Finset ℕ := (Icc 1 K).filter fun (n : ℕ) =>
  freq K ε < Real.log n ∧ Real.log n ≤ freq K ε + B K ε / 10000
def mid (K : ℕ) (ε : ℝ) : Finset ℕ := ((Icc 1 K) \ (low K ε ∪ side K ε)).filter fun (n : ℕ) =>
  (n:ℝ) ≤ K / (h K)^2
def arg (K : ℕ) (x : X K) (n : ℕ) : ℝ :=
  ∑ p : Fin (K+1), (n.factorization p.val:ℝ)*x p
def mult (K : ℕ) (x : X K) (n : ℕ) := e (2*Real.pi*arg K x n)
def draw (K : ℕ) (ε : ℝ) (y : Ω K) : X K := fun i =>
  if i.val ∈ mid K ε then Int.fract (arg K y.1 i.val + y.2 i / (h K)^2) else y.2 i
def block (K : ℕ) (s : Finset ℕ) (c : ℝ) (y : X K) :=
  ∑ n ∈ s, e (2*Real.pi*y (Fin.ofNat (K+1) n) - c*Real.log n) / (Real.sqrt n:ℂ)
end V17
