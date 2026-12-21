import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2

/-
SPDX-License-Identifier: Apache-2.0
The order-triple bound for primitive sums of three-full integers.
-/
open OrderTriple

theorem Conjectures.Erdos.Oai14OrderTriple : (
by
  classical
  exact
    let P := fun n : ℕ => ∏ p ∈ n.primeFactors.filter (fun p => 5 ≤ p ∧ n.factorization p = 3), p
    let full := fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → p^3 ∣ n
    ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
    full a → full b → full c →
    c^4362877 < (2^42 : ℕ)^4362877 * (P (a*b*c))^17550000
) := by
  intro P _ a b c ha hb e cop fa fb fc
  have h := primitive ha hb e cop
  have hh := Completion.solution Realization.suffices_bound h e (full_three ha fa) (full_three hb fb) (full_three h.c_pos fc)
  have hP : base (a*b*c) = P (a*b*c) := rfl
  rw [hP] at hh
  exact hh
