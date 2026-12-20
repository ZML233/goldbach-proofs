import Mathlib
import Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture.Q17SelbergApplied
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Solution

/- The progression estimate is due to the Goldbach Proofs Contributors,
   Apache-2.0, at 6dbf5ce4c2880dd4309fb20484678a02c5147ac7.
   We use Q17SelbergApplied and its dependencies, including the zero theorem
   by Levent Alpöge with Claude. The window argument in WindowsMass adapts
   the counting of higher prime powers in Jia1996AlmostAllShortIntervals1over20.PrimeMass.
   The finite sieve and concentration estimates reuse our GN06 one-way work. -/

theorem Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 16384 ≤ n → Even n →
      let k := Nat.log 2 n
      let I := (Finset.Icc 3 (n-3)).filter Odd
      let good := fun x : ℕ => Nat.Prime x ∧ Nat.Prime (n-x)
      let jump := fun x i : ℕ =>
        let z := if i < 4 then x else n-x
        let d := Nat.minFac z
        let h := if i % 2 = 0 then d-1 else d+1
        let y := if i % 4 < 2 then x-h else x+h
        if Nat.Prime z ∨ y ∉ I then x else y
      ∃ h : ℕ → ℕ, (∀ x ∈ I, h x ≤ k^3) ∧
        ∀ x ∈ I, ¬ good x →
          8 + (∑ i ∈ Finset.range 8, h (jump x i)) ≤ 8*h x) := by
  exact Drift.solution Q17.shortProgressionMoment
