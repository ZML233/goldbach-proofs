import Mathlib

theorem Conjectures.Goldbach.Hpz49mExtremal : (by
  classical
  exact
    ∀ (n : ℕ) (m d : ℚ), 0 < m →
      let I := Finset.range (n+1)
      let valid := fun p : ℕ → ℚ =>
        (∀ k ∈ I, 0 ≤ p k) ∧ (∑ k ∈ I, p k) = 1 ∧
        (∑ k ∈ I, (k:ℚ) * p k) = m ∧ (∑ k ∈ I, (k:ℚ)^2 * p k) = d
      (∃ p, valid p) →
      ∃ a : ℕ, 1 ≤ a ∧ a ≤ n ∧ ∃ p, valid p ∧
        (∀ k ∈ I, 0 < k → p k ≠ 0 → k = a ∨ k = a+1) ∧
        ∀ u, valid u → 1 - p 0 ≤ 1 - u 0) := by
  classical
  intro n m d hm I valid hex
  obtain ⟨v,hv⟩ := hex
  obtain ⟨hv0,hvS,hv1,hv2⟩ := hv
  have hmd : m ≤ d := by
    rw [← hv1, ← hv2]
    apply Finset.sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_right _ (hv0 k hk)
    exact_mod_cast (show k ≤ k ^ 2 by nlinarith)
  have hdn : d ≤ n * m := by
    rw [← hv1, ← hv2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hv0 k hk)
    exact_mod_cast (show k^2 ≤ n*k by nlinarith)
  let a := ⌊d / m⌋₊
  have ha : 1 ≤ a := Nat.le_floor (by simpa using (le_div_iff₀ hm).mpr (by simpa using hmd))
  have hal : (a:ℚ) * m ≤ d := (le_div_iff₀ hm).mp (Nat.floor_le (div_nonneg (hm.le.trans hmd) hm.le))
  have hau : d < ((a:ℚ)+1) * m := (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one _)
  have han : a ≤ n := by exact_mod_cast (le_of_mul_le_mul_right (hal.trans hdn) hm)
  have ha0 : (0:ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  let B : ℚ := (((a:ℚ)+1)*m-d)/a
  let C : ℚ := (d-(a:ℚ)*m)/(a+1:ℚ)
  have hb : 0 ≤ B := div_nonneg (sub_nonneg.mpr hau.le) ha0.le
  have hc : 0 ≤ C := div_nonneg (sub_nonneg.mpr hal) (by positivity)
  have eb : (a:ℚ)*B = ((a:ℚ)+1)*m-d := by unfold B; field_simp
  have ec : ((a:ℚ)+1)*C = d-(a:ℚ)*m := by unfold C; field_simp
  have bound (u : ℕ → ℚ) (hu : valid u) : B + C ≤ 1 - u 0 := by
    obtain ⟨hu0,huS,hu1,hu2⟩ := hu
    let D : ℚ := a * ((a:ℚ)+1)
    have hD : 0 < D := by unfold D; positivity
    apply le_of_mul_le_mul_left _ hD
    calc
      D * (B+C) = (2*(a:ℚ)+1)*m-d := by
        unfold D
        linear_combination ((a:ℚ)+1)*eb + (a:ℚ)*ec
      _ = ∑ k ∈ I, ((2*(a:ℚ)+1)*((k:ℚ)*u k) - (k:ℚ)^2*u k) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hu1, hu2]
      _ ≤ ∑ k ∈ I, D * (u k - if k = 0 then u 0 else 0) := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases h : k = 0
        · subst k; simp
        rw [ite_eq_right h, sub_zero]
        have hp : 0 ≤ ((k:ℚ)-a)*((k:ℚ)-(a+1:ℚ)) := by
          rcases le_or_gt k a with hka|hka
          · have ht : (k:ℚ) ≤ a := by exact_mod_cast hka
            exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          · have ht : (a:ℚ)+1 ≤ k := by exact_mod_cast hka
            exact mul_nonneg (by linarith) (by linarith)
        unfold D
        nlinarith only [mul_nonneg hp (hu0 k hk)]
      _ = D * (1-u 0) := by
        have hi : 0 ∈ I := Finset.mem_range.mpr (Nat.succ_pos _)
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, huS]
        simp [hi]
  have hzero : 0 ≤ 1 - (B+C) := by linarith [bound v ⟨hv0,hvS,hv1,hv2⟩, hv0 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  let p := fun k : ℕ => (if k = 0 then 1-(B+C) else 0) +
    (if k = a then B else 0) + (if k = a+1 then C else 0)
  have hsum (g : ℕ → ℚ) : (∑ k ∈ I, g k * p k) =
      g 0 * (1-(B+C)) + g a * B + g (a+1) * C := by
    have hi : 0 ∈ I := Finset.mem_range.mpr (Nat.succ_pos _)
    have hai : a ∈ I := Finset.mem_range.mpr (by omega)
    simp only [p, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', hi, hai, ite_true]
    by_cases hh : a+1 ∈ I
    · simp [hh]
    · have e : a = n := by simp [I] at hh; omega
      have cz : C = 0 := by unfold C; rw [show d = (a:ℚ)*m from le_antisymm (e.symm ▸ hdn) hal]; simp
      simp [cz]
  refine ⟨a,ha,han,p,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro k _
    unfold p
    split_ifs <;> linarith
  · simpa using (hsum (fun _ => 1)).trans (by ring : _ = (1:ℚ))
  · rw [hsum (fun k => (k:ℚ))]
    push_cast
    linarith
  · rw [hsum (fun k => (k:ℚ)^2)]
    push_cast
    linear_combination (a:ℚ)*eb + ((a:ℚ)+1)*ec
  · intro k _ hk hpk
    by_contra! h
    exact hpk (by simp [p,hk.ne',h.1,h.2])
  · intro u hu
    have ep : p 0 = 1-(B+C) := by simp [p,show 0 ≠ a by omega]
    rw [ep]
    linarith [bound u hu]
