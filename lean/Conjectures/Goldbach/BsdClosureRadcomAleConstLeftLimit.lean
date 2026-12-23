import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomAleConstLeftLimit : (by classical exact ∀ {α β : Type*} {l : Filter α} {m : Filter β} {f : α → ℝ} {a : ℝ} {v : β → ℝ}, let ALE : (α → ℝ) → (α → ℝ) → Prop := fun f g => ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, f x ≤ g x + ε; m.NeBot → Filter.Tendsto v m (nhds a) → (∀ᶠ i in m, ALE (fun _ => v i) f) → ALE (fun _ => a) f) := by
  intro α β l m f a v ALE hm hv h ε hε
  let _ : m.NeBot := hm
  have hclose : ∀ᶠ i in m, a - ε/2 < v i :=
    hv.eventually (lt_mem_nhds (by linarith : a - ε/2 < a))
  obtain ⟨i, hi, hic⟩ := (h.and hclose).exists
  exact (hi (ε/2) (by positivity)).mono fun x hx => by
    change v i ≤ f x + ε/2 at hx
    change a ≤ f x + ε
    linarith only [hic, hx]
