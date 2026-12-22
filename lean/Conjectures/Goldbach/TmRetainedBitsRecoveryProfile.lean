import Conjectures.Goldbach.TmRetainedBitsRecoveryProfile.Lower
import Conjectures.Goldbach.TmRetainedBitsRecoveryProfile.Upper

open BitCache

theorem Conjectures.Goldbach.TmRetainedBitsRecoveryProfile : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    ∀ m h d : ℕ, h ≤ m →
      let Word := Fin m → Bool
      let f := fun (v : Word) (x : ℤ) =>
        decide (∃ i : Fin m, x = (d : ℤ) + 1 + (i.val : ℤ) ∧ v i = true)
      let works := fun (k : ℕ) (M : Machine k) (start : Word → Fin k)
          (ans : Fin k → Word) (T : Word → ℕ) =>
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
        (∃ (cache : Word → Fin (2^h)) (init : Fin (2^h) → Fin k),
          ∀ v, start v = init (cache v)) ∧
        ∀ v : Word, ∃ z : ℕ → State,
          valid z (T v) ∧ z 0 = (start v,0,f v) ∧
          (z (T v)).2 = (0,f v) ∧ ans (z (T v)).1 = v
      (∀ k M start ans T, works k M start ans T →
        ∀ (t N : ℕ) (g : Fin N → Word), Function.Injective g →
          (∀ i, T (g i) ≤ 2*(d+t)) → N ≤ 2^(h+t)) ∧
      (∃ k M start ans, works k M start ans (fun _ => if h = m then 0 else 2*(d+(m-h))))) := by
  dsimp only
  intro m h d hm
  exact ⟨fun _ _ _ _ _ hw => lower hw,upper m h d hm⟩
