import Conjectures.TriangleLogSaving.Jr16.Balance
import Conjectures.TriangleLogSaving.Jr16.Five

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset
open Puncture (V)

open Filter

def amount (r : ℕ) (u : Bool) := if u then countRow r + countRow (par r) else countRow r

/- `i` and `j` are half block indices: the scale of block `k` is `rate ^ (k / 2)`. -/
def Stable (K u : ℕ) (a b c d : V) (p q r t : ℤ) : Prop :=
  ∀ i j : ℕ, i ≤ K / 2 → j ≤ K / 2 → Clear a b c d i j → ∀ X Y Z T S : ℝ,
    system4 (shift a (rate ^ i)) (shift b (rate ^ i)) (shift c (rate ^ i))
      (shift d (rate ^ j)) (shift (fixedPart u K) (tailValue (initialValue u) (terminal K) (K / 2)))
      X Y Z T S →
    (p : ℝ)*X + q*Y + r*Z + t*T = (136*(K : ℝ)-2)*S →
    X = 0 ∧ Y = 0 ∧ Z = 0 ∧ T = 0

def Uniform (K : ℕ) : Prop :=
  ∀ u : Fin 560, ∀ a b c d : Fin 1131, ∀ P Q : Fin 2, ∀ p q r : Bool,
    Stable K u (bv P a p) (bv P b q) (bv P c r) (tvec Q d)
      (amount a p) (amount b q) (amount c r) (countRow d)

lemma fixed_mod (u K : ℕ) : fixedPart u K = fixedPart u (K % 2) := by
  funext j
  simp only [fixedPart,Nat.mod_mod]

lemma terminal_mod (K : ℕ) : terminal K = terminal (K % 2) := by
  simp only [terminal,Nat.mod_mod]

lemma parity_many (e : ℕ) (he : e < 2) : ∀ᶠ M : ℕ in atTop, Uniform (2*M+e) := by
  unfold Uniform
  simp only [eventually_all]
  intro u a b c d P Q p q r
  filter_upwards [eventually_unique (bv P a p) (bv P b q) (bv P c r) (tvec Q d)
    (fixedPart u e) (amount a p) (amount b q) (amount c r) (countRow d)
    (initialValue u) (terminal e) (136 * (e : ℤ) - 2)] with M hM
  intro i j hi hj hc X Y Z T S hs hp
  have h2 : (2*M+e)/2 = M := by omega
  have h3 : (2*M+e) % 2 = e := by omega
  rw [h2] at hi hj hs
  rw [fixed_mod,terminal_mod,h3] at hs
  apply hM i j hi hj hc X Y Z T S hs
  rw [hp]
  push_cast
  ring

lemma sufficiently_many : ∃ N, ∀ K, N ≤ K → Uniform K := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (parity_many 0 (by decide))
  obtain ⟨B,hB⟩ := eventually_atTop.mp (parity_many 1 (by decide))
  refine ⟨2*(A+B)+2,fun K hK => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one K with h|h
  · have e : K = 2*(K/2)+0 := by omega
    rw [e]
    exact hA _ (by omega)
  · have e : K = 2*(K/2)+1 := by omega
    rw [e]
    exact hB _ (by omega)

end TLS09.J16
