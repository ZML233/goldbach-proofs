import Mathlib

/-!
# Shared definitions for densities, box counts and Fourier coefficients
-/

section XBasePart

open Finset
open scoped Classical
noncomputable section
namespace S24

def F0 (a t : ℕ) : ℕ := a ^ 4 + (t * (a + 6 * t)) ^ 2

def rho (d n : ℕ) : ℕ :=
  ((range d ×ˢ range d).filter (fun p => F0 p.1 p.2 % d = n % d)).card

def chi (d : ℕ) : ℝ := if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0

def MainTerm : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (S : Finset ℕ) (c : ℝ) (P₀ : ℕ),
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧ 3 ∈ S ∧ 577 ∈ S ∧ 0 < c ∧
      ∀ P n D : ℕ, P₀ ≤ P → 1 ≤ P → 64 * P ^ 4 ≤ n → n ≤ 1024 * P ^ 4 → P ^ 2 ≤ D →
        c / (P : ℝ) ^ ε ≤
          ∑ d ∈ Icc 1 D, if Nat.Coprime d (16 * ∏ p ∈ S, p)
          then chi d * (rho d n : ℝ) / (d : ℝ) ^ 2 else 0

end S24
end

end XBasePart

section XCommonPart

open Finset
open scoped Classical
noncomputable section
namespace S24

def V (d : ℕ) (B : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ x ∈ B, W x * ((if F0 x.1 x.2 % d = n % d then (1 : ℂ) else 0) -
    ((rho d n : ℂ) / ((d : ℂ) ^ 2)))

def beta (d : ℕ) (B : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℂ) (k : ℤ) : ℂ :=
  ((d : ℂ)⁻¹) * ∑ n ∈ range d,
    V d B W n * Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * (n : ℂ) / (d : ℂ)))

def seg (L a u : ℕ) : Finset ℕ := (range (u + 1)).filter (fun x => x % L = a % L)

def rect (L a b u v : ℕ) : Finset (ℕ × ℕ) := seg L a u ×ˢ seg L b v

def Qmax (P : ℕ) := 1024 * P ^ 2

def Variance : Prop :=
  ∀ (L : ℕ), 1 ≤ L → 6 * 577 ∣ L →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ P a b u v : ℕ, 1 ≤ P → u ≤ P → v ≤ P →
        ∑ d ∈ Icc 1 (Qmax P), (if d.Coprime L then
          ∑ k ∈ Icc 1 d, ‖beta d (rect L a b u v) (fun _ => 1) (k : ℤ)‖ ^ 2 else 0)
          ≤ C * (P : ℝ) ^ ((11 : ℝ) / 4 + ε)
end S24
end

end XCommonPart

section XMinorPart

open Finset
open scoped Classical BigOperators
noncomputable section
namespace S24

def MinorBound : Prop :=
  ∀ L : ℕ, 1 ≤ L → 6 * 577 ∣ L →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ q P a b u v : ℕ, 1 ≤ q → q.Coprime L → 1 ≤ P → u ≤ P → v ≤ P →
       (∑ n ∈ range q, ‖V q (rect L a b u v) (fun _ => 1) n‖ ^ 2) ≤
         C * (q:ℝ) ^ (1+ε) * ((P:ℝ) + (q:ℝ)) ^ 2 / ((∏ p ∈ q.primeFactors, p : ℕ):ℝ)
end S24
end

end XMinorPart
