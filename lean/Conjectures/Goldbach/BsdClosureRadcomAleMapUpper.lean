import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomAleMapUpper : (by classical exact ∀ {α : Type*} {l : Filter α} {f : α → ℝ} {a : ℝ} {v : ℝ → ℝ}, let ALE : (α → ℝ) → (α → ℝ) → Prop := fun f g => ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, f x ≤ g x + ε; ALE f (fun _ => a) → ContinuousAt v a → Monotone v → ALE (fun x => v (f x)) (fun _ => v a)) := by
  intro α l f a v
  dsimp only
  intro hfa hc hv ε hε
  have h1 : ∀ᶠ y in nhds a, v y < v a + ε :=
    hc.eventually_lt continuousAt_const (lt_add_of_pos_right (v a) hε)
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, v (a + δ) < v a + ε := by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h1
    refine ⟨δ / 2, half_pos hδ, hball ?_⟩
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    linarith
  filter_upwards [hfa δ hδ] with x hx
  exact (hv hx).trans hδ'.le
