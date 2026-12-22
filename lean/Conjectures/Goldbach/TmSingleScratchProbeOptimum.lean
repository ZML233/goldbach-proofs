import Conjectures.Goldbach.TmSingleScratchProbeOptimum.Lower
import Conjectures.Goldbach.TmSingleScratchProbeOptimum.Upper

open Scratch

theorem Conjectures.Goldbach.TmSingleScratchProbeOptimum : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let single := fun (r k : ℕ) =>
      ∃ (M : Machine k) (q : Fin k) (ans : Bool → Fin k),
        Function.Injective ans ∧ ∀ b : Bool,
          let State := Fin k × ℤ × (ℤ → Bool)
          let stepAt := fun c : State =>
            let x := c.2.1
            let f := c.2.2
            let row := M c.1
            ((if f x then row.2 else row.1)).map fun (w, right, q) =>
              (q, x + (if right then (1 : ℤ) else -1),
                fun i : ℤ => if i = x then w else f i)
          let valid := fun (z : ℕ → State) (T : ℕ) =>
            (∀ t : ℕ, t < T → stepAt (z t) = some (z (t + 1))) ∧
            stepAt (z T) = none
          let f := fun x : ℤ => if x = (r : ℤ) then b else false
          ∃ (z : ℕ → State) (a : ℤ), valid z (2*r) ∧ z 0 = (q,0,f) ∧
            z (2*r) = (ans b,0,f) ∧
            (∀ t, t ≤ 2*r → ∀ x : ℤ, x ≠ a → (z t).2.2 x = f x)
    ∀ r k : ℕ, 5 ≤ r → (single r k ↔ r + 5 ≤ k)) := by
  dsimp only
  intro r k hr
  exact ⟨lower hr,upper hr⟩
