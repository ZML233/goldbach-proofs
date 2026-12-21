import Conjectures.Cuts.Refute7f7bbbb3ce1f746b5b86c659.Block0
import Conjectures.Cuts.Refute7f7bbbb3ce1f746b5b86c659.Block1
import Conjectures.Cuts.Refute7f7bbbb3ce1f746b5b86c659.Block2

/-
SPDX-License-Identifier: Apache-2.0
-/

open JointArrival

theorem JointArrival.scoreCertificate : Chunk 16211467933622188 53 0 (53 ^ 2) 132333111333111333111333167 :=
  (Chunk.join block0 (Chunk.join block1 block2 1669 84619047619047619047619083 (by decide +kernel)) 2809 132333111333111333111333167 (by decide +kernel))

theorem Conjectures.Cuts.Refute7f7bbbb3ce1f746b5b86c659 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let u := 2*((n/2-2)/2)+1
        let W := fun j : ℕ =>
          let T := (Finset.range k).image (fun i => u-2*(j*k+i))
          let A := T.filter Nat.Prime
          let B := T.filter (fun x => Nat.Prime (n-x))
          let a : ℚ := (A \ B).card
          let b : ℚ := (B \ A).card
          let c : ℚ := (A ∩ B).card
          let l := a+b+c
          c*(c-1)/(l*(l-1)) + 2*a*b*c/(l*(l-1)*(l-2))
        (k:ℚ) ≤ 4*∑ j ∈ Finset.range (k^2), W j) := by
  intro h
  have hb := below scoreCertificate (by decide)
  simp only [as_frozen] at hb
  exact (not_le_of_gt hb)
    (h 53 (by decide) 16211467933622188 (by decide) (by decide) ⟨8105733966811094, by decide⟩)
