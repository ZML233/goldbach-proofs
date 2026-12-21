import Conjectures.Erdos.Oai14OrderWitness.Proof000
import Conjectures.Erdos.Oai14OrderWitness.Proof001
import Conjectures.Erdos.Oai14OrderWitness.Proof300
import Conjectures.Erdos.Oai14OrderWitness.Proof301
import Conjectures.Erdos.Oai14OrderWitness.Proof030
import Conjectures.Erdos.Oai14OrderWitness.Proof031
import Conjectures.Erdos.Oai14OrderWitness.Proof400
import Conjectures.Erdos.Oai14OrderWitness.Proof401
import Conjectures.Erdos.Oai14OrderWitness.Proof040
import Conjectures.Erdos.Oai14OrderWitness.Proof041
/-
SPDX-License-Identifier: Apache-2.0

Two terms in a primitive sum of positive three-full numbers have
a prime at least five of order exactly three.

Heights proves the analytic inequalities. Packing and Reduction justify
the finite exclusion. Each of the ten cases covers the full half-open
ranges of heights and prices, with the final impossible ranges removed
by the height and price bounds.
-/

open OrderTriple OrderTriple.Witness

theorem Conjectures.Erdos.Oai14OrderWitness : (by
  classical
  exact
    let P := fun n : ℕ => ∏ p ∈ n.primeFactors.filter (fun p => 5 ≤ p ∧ n.factorization p = 3), p
    let full := fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → p^3 ∣ n
    ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → Nat.Coprime a b →
    full a → full b → full c →
    (1 < P a ∧ 1 < P b) ∨ (1 < P a ∧ 1 < P c) ∨ (1 < P b ∧ 1 < P c)) := by
  have h : Cleared :=
    ⟨⟨safe000,safe001⟩,⟨safe300,safe301⟩,⟨safe030,safe031⟩,
      ⟨safe400,safe401⟩,⟨safe040,safe041⟩⟩
  intro P full a b c ha hb hs hab fa fb fc
  exact two_of_three h ha hb hs hab (full_three ha fa) (full_three hb fb)
    (full_three (by omega) fc)
