import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomAleCurry : (by classical exact ∀ {α β : Type*} {l : Filter α} {m : Filter β} {F G : α × β → ℝ}, let ALEm : (β → ℝ) → (β → ℝ) → Prop := fun f g => ∀ ε : ℝ, 0 < ε → ∀ᶠ y in m, f y ≤ g y + ε; let ALEc : (α × β → ℝ) → (α × β → ℝ) → Prop := fun F G => ∀ ε : ℝ, 0 < ε → ∀ᶠ p in l.curry m, F p ≤ G p + ε; (∀ᶠ x in l, ALEm (fun y => F (x, y)) (fun y => G (x, y))) → ALEc F G) := by
  intro α β l m F G
  dsimp only
  intro h ε hε
  exact Filter.eventually_curry_iff.mpr (h.mono fun _ hx => hx ε hε)
