import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomAleTendsto : (by classical exact ∀ {α : Type*} {l : Filter α} {f : α → ℝ} {a : ℝ}, let ALE : (α → ℝ) → (α → ℝ) → Prop := fun f g => ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, f x ≤ g x + ε; ALE (fun _ => a) f → ALE f (fun _ => a) → Filter.Tendsto f l (nhds a)) := by
  classical
  intro α l f a
  dsimp only
  intro haf hfa
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [haf ((a - b) / 2) (by linarith)] with x hx
    linarith
  · intro b hb
    filter_upwards [hfa ((b - a) / 2) (by linarith)] with x hx
    linarith
