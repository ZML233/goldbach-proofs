import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
theorem Conjectures.Bsd.ClosureWeierstrassScaleOfInvariant : (by classical exact ∀ {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {p q r s : K} (hpq : p ^ 3 - 27 * q ^ 2 ≠ 0) (hrs : r ^ 3 - 27 * s ^ 2 ≠ 0) (h : 1728 * p ^ 3 / (p ^ 3 - 27 * q ^ 2) = 1728 * r ^ 3 / (r ^ 3 - 27 * s ^ 2)), ∃ t : K, t ≠ 0 ∧ r = p / t ^ 4 ∧ s = q / t ^ 6) := by
  classical
  intro K _ _ _ p q r s hpq hrs h
  have H : p ^ 3 * s ^ 2 = r ^ 3 * q ^ 2 := by
    have h0 := (div_eq_div_iff hpq hrs).mp h
    apply mul_left_cancel₀ (show (46656 : K) ≠ 0 by norm_num)
    linear_combination -h0
  have root (x : K) (hx : x ≠ 0) (n : ℕ) (hn : 0 < n) :
      ∃ t : K, t ≠ 0 ∧ t ^ n = x := by
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq x hn
    exact ⟨t, fun hz => hx (by rw [← ht, hz, zero_pow hn.ne']), ht⟩
  by_cases hp : p = 0
  · have hq : q ≠ 0 := fun hz => hpq (by simp [hp,hz])
    have hr : r = 0 := by simpa [hp,hq] using H.symm
    have hs : s ≠ 0 := fun hz => hrs (by simp [hr,hz])
    obtain ⟨t,ht,ht6⟩ := root (q / s) (div_ne_zero hq hs) 6 (by decide)
    refine ⟨t,ht,by simp [hp,hr],?_⟩
    rw [ht6]
    field_simp
  have hr : r ≠ 0 := by
    intro hz
    have hs : s = 0 := by simpa [hp,hz] using H
    exact hrs (by simp [hz,hs])
  by_cases hq : q = 0
  · have hs : s = 0 := by simpa [hp,hq] using H
    obtain ⟨t,ht,ht4⟩ := root (p / r) (div_ne_zero hp hr) 4 (by decide)
    refine ⟨t,ht,?_,by simp [hq,hs]⟩
    rw [ht4]
    field_simp
  have hs : s ≠ 0 := by
    intro hz
    simp [hz,hr,hq] at H
  obtain ⟨t,ht,ht2⟩ := root (q*r/(s*p)) (div_ne_zero (mul_ne_zero hq hr) (mul_ne_zero hs hp)) 2 (by decide)
  have ht4 : t^4 = p / r := by
    rw [show t^4 = (t^2)^2 by ring,ht2]
    field_simp
    linear_combination -H
  refine ⟨t,ht,?_,?_⟩
  · rw [ht4]
    field_simp
  · rw [show t^6 = t^4 * t^2 by ring, ht4, ht2]
    field_simp
