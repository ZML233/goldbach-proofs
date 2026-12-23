import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomAleMulBdd : (by classical exact ∀ {α : Type*} {l : Filter α} {f g h : α → ℝ}, let ALE : (α → ℝ) → (α → ℝ) → Prop := fun f g => ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, f x ≤ g x + ε; ALE f g → (∀ᶠ x in l, 0 ≤ h x) → Filter.IsBoundedUnder (· ≤ ·) l h → ALE (fun x => h x * f x) (fun x => h x * g x)) := by
  intro α l f g h ALE hfg hh0 hbdd ε hε
  rcases hbdd with ⟨C, hC⟩
  let B : ℝ := max C 0
  have hB0 : 0 ≤ B := le_max_right C 0
  have hB1 : 0 < B + 1 := by linarith
  have hB : ∀ᶠ x in l, h x ≤ B := hC.mono (fun x hx => le_trans hx (le_max_left C 0))
  have hδpos : 0 < ε / (B + 1) := div_pos hε hB1
  have hfgδ := hfg (ε / (B + 1)) hδpos
  filter_upwards [hh0, hB, hfgδ] with x hx0 hxB hxfg
  have hmul : h x * f x ≤ h x * (g x + ε / (B + 1)) :=
    mul_le_mul_of_nonneg_left hxfg hx0
  have hbound : h x * (ε / (B + 1)) ≤ B * (ε / (B + 1)) :=
    mul_le_mul_of_nonneg_right hxB (le_of_lt hδpos)
  have hlast : B * (ε / (B + 1)) ≤ ε := by
    have h1 : B * (ε / (B + 1)) ≤ (B + 1) * (ε / (B + 1)) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hδpos)
    have h2 : (B + 1) * (ε / (B + 1)) = ε := by field_simp
    linarith
  calc h x * f x ≤ h x * (g x + ε / (B + 1)) := hmul
    _ = h x * g x + h x * (ε / (B + 1)) := by ring
    _ ≤ h x * g x + B * (ε / (B + 1)) := by linarith
    _ ≤ h x * g x + ε := by linarith
