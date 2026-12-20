import Mathlib

theorem Conjectures.Goldbach.Hpz58sRemainder : (by
  classical
  exact
    ∀ (n : ℕ) (x t : ℕ → ℝ),
      x 0 = 0 → x (n+1) = 0 → (∀ j ≤ n+1, 0 ≤ x j) →
      let s := fun j : ℕ => x (j+1) + x j
      let d := fun j : ℕ => x (j+1) - x j
      (∑ j ∈ Finset.range (n+1), (d j)^2 / (2*s j)) =
        (∑ j ∈ Finset.range n, x (j+1) * (t j - t (j+1) - ((t j)^2 + (t (j+1))^2)/2)) +
        ∑ j ∈ Finset.range (n+1), s j * (t j - d j / s j)^2 / 2) := by
  classical
  intro n x t hx0 hxn hxnn
  let s : ℕ → ℝ := fun j => x (j + 1) + x j
  let d : ℕ → ℝ := fun j => x (j + 1) - x j
  let A : ℕ → ℝ := fun j => x (j + 1) * (t j - t (j + 1) - ((t j)^2 + (t (j+1))^2) / 2)
  let B : ℕ → ℝ := fun j => s j * (t j - d j / s j)^2 / 2
  let X : ℕ → ℝ := fun j => s j * (t j)^2 / 2
  let Y : ℕ → ℝ := fun j => t j * d j
  let G : ℕ → ℝ := fun j => x j * (t j + (t j)^2 / 2)
  change (∑ j ∈ Finset.range (n+1), (d j)^2 / (2 * s j)) =
      (∑ j ∈ Finset.range n, A j) + ∑ j ∈ Finset.range (n+1), B j
  have hBterm : ∀ j ∈ Finset.range (n+1), B j = X j - Y j + (d j)^2 / (2 * s j) := by
    intro j hj
    have hjle : j ≤ n := by
      rw [Finset.mem_range] at hj; omega
    have hxj : 0 ≤ x j := hxnn j (by omega)
    have hxj1 : 0 ≤ x (j+1) := hxnn (j+1) (by omega)
    change s j * (t j - d j / s j)^2 / 2 = X j - Y j + (d j)^2 / (2*s j)
    by_cases hs : s j = 0
    · have hs' : x (j+1) + x j = 0 := hs
      have hxjeq : x j = 0 := by nlinarith
      have hxj1eq : x (j+1) = 0 := by nlinarith
      simp [s, d, X, Y, hs', hxjeq, hxj1eq]
    · have hs' : x (j+1) + x j ≠ 0 := hs
      simp only [s, d, X, Y]
      field_simp [hs']
      ring
  have hpoint : ∀ j < n, A j + X j - Y j = G j - G (j+1) := by
    intro j hj
    simp only [A, X, Y, G, s, d]
    ring
  have hlast : X n - Y n = G n - G (n+1) := by
    simp only [X, Y, G, s, d]
    rw [hxn]
    ring
  have hAXY : (∑ j ∈ Finset.range n, A j) + (∑ j ∈ Finset.range (n+1), X j) = (∑ j ∈ Finset.range (n+1), Y j) := by
    have hsum : (∑ j ∈ Finset.range n, (A j + X j - Y j)) + (X n - Y n) = 0 := by
      rw [show (∑ j ∈ Finset.range n, (A j + X j - Y j)) = ∑ j ∈ Finset.range n, (G j - G (j+1)) by
        apply Finset.sum_congr rfl
        intro j hj
        exact hpoint j (Finset.mem_range.mp hj)]
      rw [Finset.sum_range_sub']
      rw [hlast]
      have hG0 : G 0 = 0 := by simp [G, hx0]
      have hGn1 : G (n+1) = 0 := by simp [G, hxn]
      rw [hG0, hGn1]
      ring
    have hsplit : (∑ j ∈ Finset.range n, (A j + X j - Y j)) =
        (∑ j ∈ Finset.range n, A j) + (∑ j ∈ Finset.range n, X j) - (∑ j ∈ Finset.range n, Y j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsplit] at hsum
    rw [Finset.sum_range_succ (fun j => X j) n, Finset.sum_range_succ (fun j => Y j) n]
    linarith
  have hBsum : ∑ j ∈ Finset.range (n+1), B j =
      ∑ j ∈ Finset.range (n+1), (X j - Y j + (d j)^2 / (2 * s j)) := by
    apply Finset.sum_congr rfl
    exact hBterm
  rw [hBsum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith
