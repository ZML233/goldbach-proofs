import Mathlib

theorem Conjectures.Bsd.ClosureMeshTriangleLower : (by classical exact ∀ {a b : ℝ} (g : ℝ → ℝ), a ≤ b → ∀ (R t : ℝ), 0 ≤ R → (∀ (x y : ℝ), a ≤ x → x ≤ y → y ≤ b → R * ((y - x) * (t - y)) ≤ g y - g x) → R * (((t - a) ^ 2 - (t - b) ^ 2) / 2) ≤ g b - g a) := by
  intro a b g hab R t hR h
  let U := fun x : ℝ => -(R*(t-x)^2/2) - g x
  have he : ∀ x y, a ≤ x → x ≤ y → y ≤ b → U y - U x ≤ R * (y-x)^2 := by
    intro x y hx hxy hy
    have hh := h x y hx hxy hy
    dsimp only [U]
    linarith only [hh,mul_nonneg hR (sq_nonneg (y-x))]
  have hf : ∀ n : ℕ, ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      ((n:ℝ)+1)*(U y - U x) ≤ R * (y-x)^2 := by
    intro n
    induction n with
    | zero => simpa using he
    | succ n ih =>
      intro x y hx hxy hy
      let m := (x+y)/2
      have h1 : x ≤ m := by dsimp [m]; linarith
      have h2 : m ≤ y := by dsimp [m]; linarith
      push_cast
      rcases le_total (U y) (U x) with h0|h0
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h0)).trans
          (by positivity)
      · have hl := ih x m hx h1 (h2.trans hy)
        have hr := ih m y (hx.trans h1) h2 hy
        dsimp only [m] at hl hr
        linarith only [hl,hr,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr h0)]
  have hc : U b ≤ U a := by
    by_contra! hd
    obtain ⟨n,hn⟩ := exists_nat_gt (R*(b-a)^2/(U b - U a))
    have h1 := (div_lt_iff₀ (sub_pos.mpr hd)).mp hn
    linarith only [hf n a b le_rfl hab le_rfl,h1,hd]
  dsimp only [U] at hc
  linarith only [hc]
