import Conjectures.Goldbach.TmJointReadonlyProbeEntries.Lower
import Conjectures.Goldbach.TmJointReadonlyProbeEntries.Upper

open EntryRead

theorem Conjectures.Goldbach.TmJointReadonlyProbeEntries : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    ∀ (n k R : ℕ) (r : Fin n → ℕ), Function.Injective r →
      (∀ i, 1 ≤ r i ∧ r i ≤ R) → (∃ i, r i = R) →
      let shared :=
        ∃ (M : Machine k) (entry : Fin n → Fin k) (ans : Bool → Fin k),
          Function.Injective ans ∧ ∀ (i : Fin n) (b : Bool),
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
          let f := fun x : ℤ => if x = (r i : ℤ) then b else false
          ∃ z : ℕ → State, valid z (2*r i) ∧ z 0 = (entry i,0,f) ∧
            z (2*r i) = (ans b,0,f) ∧ ∀ t, t ≤ 2*r i → (z t).2.2 = f
      (shared ↔ (List.ofFn r).sum + 2*R + 1 ≤ k)) := by
  dsimp only
  intro n k R r ir hi hm
  exact ⟨lower ir hi hm,upper hi hm⟩
