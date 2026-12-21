import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Defs

namespace SubCompress
open Hat SubRectSelected EightSecondProof Finset
open scoped Classical
noncomputable section

def Inside (I : Set ℝ) := ∀ t ∈ I, 6/25 ≤ t ∧ t ≤ 42/100

def pair {F : Type} [Field F] [Fintype F] (c : ℝ) (I J : Set ℝ)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :=
  Hat.D κ n s h (B c I n) (B c J n)

def piece (c : ℝ) (I : Set ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ U : Finset ↥(mLabels m),
    if (∀ x ∈ U, 1/10 ≤ (x.1.1:ℝ)/n) ∧ mass n m U ∈ I then
      w c (mass n m U) * (-1:ℝ)^Uᶜ.card * (P (1/100) (1/100) n m U)^2 else 0

def major (I : Set ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ U : Finset ↥(mLabels m),
    if (∀ x ∈ U, 1/10 ≤ (x.1.1:ℝ)/n) ∧ mass n m U ∈ I then
      (P (1/100) (1/100) n m U)^2 else 0

def cut (c : ℝ) (I : Set ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  if ∀ x ∈ m, 1/10 ≤ (x:ℝ)/n then B c I n m else 0

def gate (I : Set ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  if ∀ x ∈ m, 1/10 ≤ (x:ℝ)/n then
    ∑ U : Finset ↥(mLabels m), if mass n m U ∈ I then (1:ℝ) else 0
  else 0

end
end SubCompress
