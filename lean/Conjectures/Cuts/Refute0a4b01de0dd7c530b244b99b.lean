import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Reduction
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalkAll
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QLedger00

/-
SPDX-License-Identifier: Apache-2.0
Consecutive squarefull and cubefull integers.

We use the quartic cover over y = n + 1 and its two opposite sixth-root
coordinates, following the approach of DeLise on powerful neighbours.
The local estimates and comparison adapt the OAI order-triple machinery
and the squarefull charts of Goldbach.FctBalanced. We bound a weighted
product of the cube, fourth and fifth power factors rather than just y.

The pure cube case is checked on the factors of the cube root minus one.
For the rest, path_all accounts for the cells in order and ledger_ok
certifies the longest progressions. Short progressions, stopping points
and connections between cells are checked along the path.
-/

open Neighbours.Check

theorem Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
let Full (k n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n;
∃ n > 0, Full 2 n ∧ Full 3 (n + 1)
)) := by
  rintro ⟨n,hn,hx,hy⟩
  exact no_neighbours ledger_ok path_all hn (full_of_powers hn hx)
    (full_of_powers (Nat.succ_pos n) hy)
