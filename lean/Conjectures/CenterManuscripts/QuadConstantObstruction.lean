import Mathlib

theorem Conjectures.CenterManuscripts.QuadConstantObstruction : (by
  classical
  exact ∀ (A B : Fin 4 → ℤ) (b : ℤ), (∀ i, A i ≠ 0) → (∀ i j, i ≠ j → (A i*B j-A j*B i)^2=4*A i*A j*b) → b=0) := by
  intro A B b hA h
  have h01 := h 0 1 (by decide)
  have h23 := h 2 3 (by decide)
  have h02 := h 0 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide)
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = (A 0 * B 1 - A 1 * B 0) * (A 2 * B 3 - A 3 * B 2) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℤ, y = (A 0 * B 2 - A 2 * B 0) * (A 1 * B 3 - A 3 * B 1) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = (A 0 * B 3 - A 3 * B 0) * (A 1 * B 2 - A 2 * B 1) := ⟨_, rfl⟩
  have h1 : x - y + z = 0 := by rw [hx, hy, hz]; ring
  have hQx : x ^ 2 = 16 * (A 0 * A 1 * A 2 * A 3) * b ^ 2 := by rw [hx, mul_pow, h01, h23]; ring
  have hQy : y ^ 2 = 16 * (A 0 * A 1 * A 2 * A 3) * b ^ 2 := by rw [hy, mul_pow, h02, h13]; ring
  have hQz : z ^ 2 = 16 * (A 0 * A 1 * A 2 * A 3) * b ^ 2 := by rw [hz, mul_pow, h03, h12]; ring
  have h2 : x ^ 2 = y ^ 2 := by rw [hQx, hQy]
  have h3 : y ^ 2 = z ^ 2 := by rw [hQy, hQz]
  have hzz : z = y - x := by linarith
  rw [hzz] at h3
  have hxm : x * (x - 2 * y) = 0 := by linear_combination -h3
  have hyy : y * y = 0 := by
    rcases mul_eq_zero.mp hxm with h' | h'
    · rw [h'] at h2; linarith
    · have hx2 : x = 2 * y := by linarith
      rw [hx2] at h2; linarith
  have hy0 : y = 0 := mul_self_eq_zero.mp hyy
  rw [hy0] at hQy
  have hprod : A 0 * A 1 * A 2 * A 3 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hA 0) (hA 1)) (hA 2)) (hA 3)
  have hb2 : 16 * (A 0 * A 1 * A 2 * A 3) * b ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hb2 with h4 | h4
  · rcases mul_eq_zero.mp h4 with h5 | h5
    · norm_num at h5
    · exact absurd h5 hprod
  · exact mul_self_eq_zero.mp (by rw [← pow_two]; exact h4)
