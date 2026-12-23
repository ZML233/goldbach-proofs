import Conjectures.TriangleLogSaving.Fb05.Model

noncomputable section
namespace Band
open Finset Filter
open scoped Classical
open Real (log)

def slack (n d k : ℕ) : ℝ := (n:ℝ) / ((d:ℝ) * (log n)^k)
def sample (S : Finset ℕ) (d : ℕ) := S.filter (d ∣ ·)
def amount (S U : Finset ℕ) : ℝ := (S ∩ U).card
def rounded (n k : ℕ) (S : Finset ℕ) :=
  S ⊆ pool n ∧
  |amount S (R n) - ∑ x ∈ R n, prob n x| ≤ slack n 1 k ∧
  |amount S (H n) - ∑ x ∈ H n, prob n x| ≤ slack n 1 k ∧
  ∀ d : ℕ, 1 ≤ d → d^2 ≤ n →
    |((sample S d).card:ℝ) - ∑ x ∈ AP n d, prob n x| ≤ slack n d k ∧
    |(∑ x ∈ sample S d, lam x) - ∑ x ∈ AP n d, prob n x * lam x| ≤ slack n d k

def Rounded : Prop :=
  ∃ U : ℕ → Finset ℕ, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, rounded n k (U n)

def Ready : Prop :=
  ∃ U : ℕ → Finset ℕ, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
    U n ⊆ pool n ∧ scale n / 10000 ≤ amount (U n) (R n) ∧
    amount (U n) (R n) - 4*amount (U n) (H n) ≤ -(amount (U n) (R n)/10000) ∧
    (∀ d : ℕ, Odd d → d^2 ≤ n →
      |((sample (U n) d).card:ℝ) - li n / d.totient| ≤ slack n d k) ∧
    (∀ d : ℕ, Odd d → d^3 ≤ n → |∑ x ∈ sample (U n) d, lam x| ≤ slack n d k)
end Band
end
