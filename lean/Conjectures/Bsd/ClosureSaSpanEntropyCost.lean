import Mathlib

theorem Conjectures.Bsd.ClosureSaSpanEntropyCost : (by classical exact ∀ (g : ℕ) {e E a B : ℝ}, (0 ≤ e) → (0 < E) → (0 ≤ a) → (0 ≤ B) → ∃ C : ℝ, 0 ≤ C ∧ ∀ {d L m rank P cost : ℝ}, 1 ≤ d → d ≤ L → L ≤ a * d → d ^ g ≤ E * rank → rank ≤ E * d ^ g → P * (m / L) ^ (g + 1) ≤ 2 → P ≤ L → cost ≤ L → B * d + (m * e * (2 * (m * e) ^ g) / rank + 1) * P + Real.log rank + 2 * cost ≤ C * L) := by
  intro g e E a B he hE ha hB
  let T := 4*e^(g+1)*a^g*E
  refine ⟨B + (T + 1) + (E + (g:ℝ)) + 2, by dsimp [T]; positivity, ?_⟩
  intro d L m r P cost hd hL hu hr hh hp hP hc
  have dp : 0 < d := by linarith
  have lp : 0 < L := by linarith
  have rp : 0 < r := by
    by_contra! h
    have := hr.trans (mul_nonpos_of_nonneg_of_nonpos hE.le h)
    exact (not_lt.mpr this) (by positivity)
  have bound : (m * e * (2 * (m * e)^g) / r + 1) * P ≤ (T + 1) * L := by
    rw [add_mul,add_mul,one_mul,one_mul]
    refine add_le_add ?_ hP
    rw [div_mul_eq_mul_div,div_le_iff₀ rp]
    calc
      _ = 2*e^(g+1) * ((P * (m / L) ^ (g+1)) * L^(g+1)) := by
        rw [div_pow,mul_assoc P,div_mul_cancel₀ _ (by positivity),mul_pow,pow_succ,pow_succ]
        ring
      _ ≤ 2*e^(g+1)*(2 * L^(g+1)) := by gcongr
      _ = 4*e^(g+1)*L*L^g := by rw [pow_succ L]; ring
      _ ≤ 4*e^(g+1)*L*(a*d)^g := by gcongr
      _ = 4*e^(g+1)*L*a^g*d^g := by rw [mul_pow]; ring
      _ ≤ 4*e^(g+1)*L*a^g*(E*r) := by gcongr
      _ = T * L * r := by dsimp [T]; ring
  have logle : Real.log r ≤ (E + g) * L := by
    calc
      _ ≤ Real.log (E * d^g) := Real.log_le_log rp hh
      _ = Real.log E + g * Real.log d := by
        rw [Real.log_mul hE.ne' (by positivity),Real.log_pow]
      _ ≤ E * L + g * L := by
        apply add_le_add
        · exact (Real.log_le_self hE.le).trans (le_mul_of_one_le_right hE.le (hd.trans hL))
        · exact mul_le_mul_of_nonneg_left ((Real.log_le_self dp.le).trans hL) (by positivity)
      _ = _ := by ring
  linarith only [mul_le_mul_of_nonneg_left hL hB,bound,logle,hc]
