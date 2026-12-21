import Mathlib

theorem Conjectures.Goldbach.RoughShortestPairVolume : (by
  classical
  exact ∀ v : ℝ, 0 ≤ v →
    let b : ℝ → ℝ := fun x => min (1-x) (max (3*v-3*x/2) 0)
    3 * (∫ x in (0:ℝ)..1, b x * (2-2*x-b x)) =
      1 - 3 * (max (1-2*v) 0)^3 + 2 * (max (1-3*v) 0)^3) := by
  intro v hv b
  let f := fun x => b x * (2-2*x-b x)
  let A := fun x : ℝ => -((1-x)^3)/3
  let B := fun x : ℝ => A x - (1-3*v+x/2)^3 * 2 / 3
  have hi (l r : ℝ) : IntervalIntegrable f MeasureTheory.volume l r := by
    apply Continuous.intervalIntegrable
    unfold f b
    fun_prop
  have full (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (hrv : r ≤ 6*v-2) :
      (∫ x in (0:ℝ)..r, f x) = A r - A 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hi _ _)
    intro x hx
    rw [Set.uIcc_of_le hr] at hx
    have h := hx.2
    have hb : b x = 1-x := min_eq_left (le_max_of_le_left (by linarith))
    dsimp only [f]
    rw [hb]
    unfold A
    convert ((((hasDerivAt_id' x).const_sub 1).pow 3).neg.div_const 3) using 1 <;> norm_num <;> ring
  have mid (l : ℝ) (hl : l ≤ 2*v) (hlv : 6*v-2 ≤ l) :
      (∫ x in l..2*v, f x) = B (2*v) - B l := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hi _ _)
    intro x hx
    rw [Set.uIcc_of_le hl] at hx
    obtain ⟨h1,h2⟩ := hx
    have hb : b x = 3*v-3*x/2 := by
      unfold b
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    dsimp only [f]
    rw [hb]
    unfold B A
    convert (((((hasDerivAt_id' x).const_sub 1).pow 3).neg.div_const 3).sub
      ((((((hasDerivAt_id' x).div_const 2).const_add (1-3*v)).pow 3).mul_const 2).div_const 3)) using 1 <;> norm_num <;> ring
  change 3 * (∫ x in (0:ℝ)..1, f x) = _
  by_cases h : 1 ≤ 2*v
  · rw [full 1 (by norm_num) le_rfl (by linarith), max_eq_right (by linarith : 1-2*v ≤ 0),
      max_eq_right (by linarith : 1-3*v ≤ 0)]
    unfold A
    ring
  have hz : (∫ x in 2*v..1, f x) = 0 := by
    calc
      _ = ∫ _x in 2*v..(1:ℝ), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by linarith : 2*v ≤ 1)] at hx
        obtain ⟨h1,h2⟩ := hx
        have hb : b x = 0 := by
          unfold b
          rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        simp [f,hb]
      _ = _ := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (2*v)) (hi _ 1), hz,
      max_eq_left (by linarith : 0 ≤ 1-2*v)]
  by_cases h' : 3*v ≤ 1
  · rw [mid 0 (by linarith) (by linarith), max_eq_left (by linarith : 0 ≤ 1-3*v)]
    unfold B A
    ring
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (6*v-2)) (hi _ (2*v)),
        full _ (by linarith) (by linarith) le_rfl, mid _ (by linarith) le_rfl,
        max_eq_right (by linarith : 1-3*v ≤ 0)]
    unfold B A
    ring
