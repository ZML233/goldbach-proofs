import Mathlib

theorem Conjectures.Goldbach.Hpz58sSpread : (by
  classical
  exact
    ∀ (n : ℕ) (x : ℕ → ℝ) (c : ℝ),
      x 0 = 0 → x (n+1) = 0 → (∀ j ≤ n+1, 0 ≤ x j) →
      (∑ j ∈ Finset.range n, x (j+1)) = 1 →
      let H := 1 + 4 * ∑ j ∈ Finset.range n, x (j+1) * ((j : ℝ) - c)^2
      let s := fun j : ℕ => x (j+1) + x j
      let d := fun j : ℕ => x (j+1) - x j
      let v := ∑ j ∈ Finset.range (n+1), (d j)^2 / (2*s j)
      1 ≤ H*v ∧ (H*v = 1 ↔ ∀ j ≤ n, H * d j = (2*c + 1 - 2*(j : ℝ)) * s j)) := by
  classical
  intro n x c h0 hn hx hm H s d v
  let a (j : ℕ) := 2*c + 1 - 2*(j : ℝ)
  have pos : 0 < H := by
    have h : 0 ≤ ∑ j ∈ Finset.range n, x (j+1) * ((j : ℝ) - c)^2 := by
      refine Finset.sum_nonneg fun j hj => mul_nonneg (hx _ ?_) (sq_nonneg _)
      have := Finset.mem_range.mp hj
      omega
    unfold H
    linarith
  have hs (j : ℕ) (hj : j ≤ n) : 0 ≤ s j := by
    have h1 := hx j (by omega)
    have h2 := hx (j+1) (by omega)
    unfold s
    positivity
  have zero (j : ℕ) (hj : j ≤ n) (hz : s j = 0) : d j = 0 := by
    unfold s at hz
    unfold d
    linarith [hx j (by omega), hx (j+1) (by omega)]
  -- Shift the second endpoint of each edge to group the interior weights.
  have shift (u w : ℕ → ℝ) :
      (∑ j ∈ Finset.range (n+1), (x (j+1)*u j + x j*w j)) =
        ∑ j ∈ Finset.range n, x (j+1)*(u j+w (j+1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_range_succ,
      Finset.sum_range_succ' (fun j => x j * w j)]
    simp only [hn, h0, zero_mul, add_zero, mul_add, Finset.sum_add_distrib]
  let E j := (H*d j - a j*s j)^2 / (2*s j)
  let u j := (a j)^2/2 - H*a j
  let w j := (a j)^2/2 + H*a j
  have edge (j : ℕ) (hj : j ≤ n) :
      E j = H^2 * ((d j)^2 / (2*s j)) + (x (j+1)*u j + x j*w j) := by
    by_cases hz : s j = 0
    · have hd := zero j hj hz
      unfold s at hz
      unfold d at hd
      have h1 : x (j+1) = 0 := by linarith
      have h2 : x j = 0 := by linarith
      simp [E, s, d, h1, h2]
    · unfold E u w
      field_simp
      unfold s d
      ring
  have middle (j : ℕ) :
      x (j+1)*(u j + w (j+1)) =
        (1-2*H)*x (j+1) + 4*(x (j+1)*((j : ℝ)-c)^2) := by
    unfold u w a
    push_cast
    ring
  have identity : (∑ j ∈ Finset.range (n+1), E j) = H*(H*v-1) := by
    rw [Finset.sum_congr rfl (fun j hj => edge j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))),
      Finset.sum_add_distrib, ← Finset.mul_sum, shift]
    simp only [middle, Finset.sum_add_distrib, ← Finset.mul_sum, hm]
    unfold v H
    ring
  have nonneg (j : ℕ) (hj : j ∈ Finset.range (n+1)) : 0 ≤ E j :=
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hs j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
  constructor
  · have h := Finset.sum_nonneg nonneg
    rw [identity] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h pos)
  · rw [← sub_eq_zero, ← mul_eq_zero_iff_left pos.ne', ← identity,
        Finset.sum_eq_zero_iff_of_nonneg nonneg]
    constructor
    · intro h j hj
      have he := h j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      by_cases hz : s j = 0
      · rw [zero j hj hz, hz, mul_zero, mul_zero]
      · change H*d j = a j*s j
        unfold E at he
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp he).resolve_right
          (mul_ne_zero (by norm_num) hz)))
    · intro h j hj
      have he : H*d j = a j*s j := h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      simp [E, he]
