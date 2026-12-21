import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.LongDone

/-
SPDX-License-Identifier: Apache-2.0
Erdős 137. There is no powerful product of three or more consecutive
positive integers. The proof uses the restricted-triple and spectral
methods in Xiru An, Erdős 137, with different local and global bounds.
See https://github.com/dawncx0825/jsp-000141-erdos-137.

The short argument uses the degree-24 comparison for Erdős 366.
For length at least nineteen we use a single band and uniform parameters
in the OpenAI Beal spectral inequality.
-/

open Neighbours Neighbours.Sieve

theorem Conjectures.Cuts.Refute6c5accde5d58bf01914421c3 : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
let Powerful (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^2 ∣ n;
∃ k ≥ 3, ∃ n, Powerful (∏ x ∈ Finset.Ioc n (n + k), x)
)) := by
  rintro ⟨k,hk,n,h⟩
  have hf : Run (n+1) k := by
    refine ⟨Nat.succ_pos n,hk,toFull ?_ (blockPos (Nat.succ_pos n) k)⟩
    rw [blockIoc]
    exact h
  exact hf.impossible
