import Conjectures.Goldbach.TmCopyReturnControlCoalescence.Lower
import Conjectures.Goldbach.TmCopyReturnControlCoalescence.Upper

open CopyBack

theorem Conjectures.Goldbach.TmCopyReturnControlCoalescence : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let copyAt := fun (r h k : ℕ) (u : ℕ) =>
      ∃ (M : Machine k) (q stop : Fin k),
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
        let f := fun (b : Bool) (x : ℤ) => if x = (r : ℤ) then b else false
        let g := fun (b : Bool) (x : ℤ) => if x = (h : ℤ) then b else f b x
        ∃ z : Bool → ℕ → State,
          (∀ b, valid (z b) (2*r) ∧ z b 0 = (q,0,f b) ∧ z b (2*r) = (stop,0,g b)) ∧
          (∀ t : ℕ, u ≤ t → t ≤ 2*r → (z false t).1 = (z true t).1)
    ∀ r h : ℕ, 1 ≤ h → h < r →
      (∀ k u : ℕ, r < u → u ≤ 2*r → copyAt r h k u → 2*r-h+1 ≤ u) ∧
      copyAt r h (r+4) (2*r-h+1)) := by
  dsimp only
  intro r l hp hl
  exact ⟨fun _ _ _ _ e => lower hp hl e,upper hp hl⟩
