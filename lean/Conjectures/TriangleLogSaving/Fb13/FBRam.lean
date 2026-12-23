import Conjectures.TriangleLogSaving.Fb13.FBArc

noncomputable section
namespace FB
open Finset Filter
open scoped Classical
open Real (log)

abbrev Frac := Σ _ : ℕ, ℕ
def units (q : ℕ) := (range q).filter fun a => Nat.Coprime a q
def packet (h : ℕ) : Finset Frac := (Icc 1 h).sigma units
def freq (p : Frac) : ℝ := (p.2:ℝ) / p.1
def mu (q : ℕ) : ℂ := (ArithmeticFunction.moebius q : ℂ)
def wt (q : ℕ) : ℂ := mu q / q.totient
def clockSum (q n : ℕ) : ℂ :=
  ∑ a ∈ units q, PF.phase (-((a:ℝ)/q)) n
def ram (h x : ℕ) : ℂ := ∑ p ∈ packet h, wt p.1 * PF.phase (-freq p) x
def diag (h n : ℕ) : ℂ := ∑ p ∈ packet h, (wt p.1)^2 * PF.phase (-freq p) n
def cap (X : ℕ) := ⌊(log X)^240⌋₊
def sig (X n : ℕ) : ℝ := (diag (cap X) n).re

def FixedGold (s : ℕ → ℕ → ℝ) : Prop :=
   ∀ᶠ X : ℕ in atTop, ∀ a b : ℕ, PF.span X a b →
     (∑ n ∈ (ev X).filter (fun m => b ≤ hi m),
      |psum n a b - s X n * ((b:ℝ) - a)|) ≤ (X:ℝ)^2 / (log X)^20

def FloorGold (s : ℕ → ℕ → ℝ) : Prop :=
   ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop,
      (((ev X).filter fun n => s X n < 1/2).card : ℝ) < η*X

def SmoothPrime : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ (α : ℝ) (a b : ℕ), PF.span X a b →
    ‖∑ x ∈ Ioc a b, ((theta x : ℂ) - ram (cap X) x) * PF.phase α x‖ ≤ PF.save X 100
def EnergyPrime : Prop :=
  ∀ᶠ X : ℕ in atTop, (∑ x ∈ range (2*X), ‖ram (cap X) x‖^2) ≤ (X:ℝ)*(log X)^130
def PairMain : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ (a b n : ℕ), PF.span X a b → b ≤ hi n → n ∈ ev X →
    ‖(∑ x ∈ Ioc a b, ram (cap X) x * ram (cap (2*X)) (n-x)) -
       diag (cap X) n * (((b:ℝ)-a:ℝ):ℂ)‖ ≤ PF.save X 25

def PhiBound : Prop := ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ 2*(q.totient:ℝ)^2
def GapBound : Prop :=
  ∀ h : ℕ, ∀ p ∈ packet h, ∀ r ∈ packet h, p ≠ r →
    ∀ z : ℤ, 1 ≤ (h:ℝ)^2 * |freq p - freq r - z|
def Geometric : Prop := ∀ (u B : ℝ), 0 < B →
    (∀ z : ℤ, 1 ≤ B * |u - z|) → ∀ a b : ℕ, ‖∑ j ∈ Ioc a b, PF.phase u j‖ ≤ B
def RamMean : Prop := ∀ q : ℕ, 1 ≤ q → clockSum q 1 = mu q
def MajorTheta : Prop :=
  ∀ K D : ℕ, ∀ᶠ X : ℕ in atTop, ∀ p ∈ packet ⌊(log X)^K⌋₊, ∀ β : ℝ,
    |β| * X ≤ 2*(log X)^K → ∀ a b : ℕ, PF.span X a b →
    ‖PF.arcSum (freq p + β) PF.theta a b -
       wt p.1 * (∑ j ∈ Ioc a b, PF.phase β j)‖ ≤ PF.save X D
end FB
end
