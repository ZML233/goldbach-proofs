import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.LocalBase
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.RealizeBase
import Mathlib.Data.Finset.Union

namespace Drift

def R (y p : ℕ) := (Local.right y).image (fun u => y+p-11+u)

def Lft (y p : ℕ) := (Local.left y).image (fun u => y-p-11+u)

def Out (y p : ℕ) := R y p ∪ Lft y p

/-- The last layer is only a set of destinations. Sources in all other
layers share one residue vector and one assignment of primes. -/
def Ladder (t : ℕ) : Prop :=
  let L := 64*t^2
  let M := 2^(256*t^2)
  let W := 2^(t^2)
  ∃ (S : ℕ → Finset ℕ) (p v : ℕ → ℕ),
    let A := (Finset.range L).biUnion S
    (S 0).Nonempty ∧
    A.card ≤ W*t^5 ∧
    (∀ y ∈ A, y ≤ M^2 ∧ y % 2 = 1 ∧ Nat.Coprime y 105) ∧
    (∀ y ∈ A, (p y).Prime ∧ M/2 ≤ p y ∧ p y ≤ M^2) ∧
    Set.InjOn p (↑A : Set ℕ) ∧
    (∀ y ∈ A, ∀ z ∈ A, y ≠ z → ¬ y ≡ z [MOD p y]) ∧
    (∀ q : ℕ, q.Prime → q ≤ W*t^10 → (∀ y ∈ A, ¬ q ∣ v q + y) ∧ (q ≤ 7 → v q = 0)) ∧
    (∀ y ∈ A, p y % 105 = Local.residue y) ∧
    (∀ y ∈ A, p y + 20 ≤ y) ∧
    (∀ y ∈ S 0, R y (p y) ⊆ S 1 ∧ Lft y (p y) ⊆ S 1) ∧
    ∀ i, 0 < i → i < L → ∀ y ∈ S i,
      (R y (p y) ⊆ S (i+1) ∧ Lft y (p y) ⊆ S 0) ∨
      (Lft y (p y) ⊆ S (i+1) ∧ R y (p y) ⊆ S 0)

end Drift
