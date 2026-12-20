import Mathlib

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz29mTiltChoose : (by
  classical
  exact
    ∀ (I J : Finset ℕ) (B : ℕ → Finset ℕ) (w c a : ℕ → ℚ) (d : ℚ),
      (∀ i ∈ I, 0 ≤ w i) → (∀ j ∈ J, B j ⊆ I ∧ 0 ≤ a j) → 0 < d →
      (∀ i ∈ I, (∑ j ∈ J.filter (fun j => i ∈ B j), a j) = d) →
      let mass := fun X : Finset ℕ => ∑ i ∈ X, w i
      let cost := fun X : Finset ℕ => ∑ i ∈ X, w i * c i
      0 < mass I →
      ∃ j ∈ J, 0 < a j ∧ 0 < mass (B j) ∧ cost (B j) * mass I ≤ cost I * mass (B j)) := by
  classical
  intro I J B w c a d hw hB hd hdeg
  dsimp only
  intro hmass
  have hM : ∑ j ∈ J, a j * (∑ i ∈ B j, w i) = d * (∑ i ∈ I, w i) := by
    have h1 : ∀ j ∈ J, a j * (∑ i ∈ B j, w i) =
        ∑ i ∈ I, if i ∈ B j then a j * w i else 0 := by
      intro j hj
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun hi => ⟨(hB j hj).1 hi, hi⟩, fun h => h.2⟩
    calc ∑ j ∈ J, a j * (∑ i ∈ B j, w i)
        = ∑ j ∈ J, ∑ i ∈ I, (if i ∈ B j then a j * w i else 0) :=
          Finset.sum_congr rfl h1
      _ = ∑ i ∈ I, ∑ j ∈ J, (if i ∈ B j then a j * w i else 0) := Finset.sum_comm
      _ = ∑ i ∈ I, w i * (∑ j ∈ J.filter (fun j => i ∈ B j), a j) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum, ← Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j hj
          ring
      _ = ∑ i ∈ I, w i * d := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hdeg i hi]
      _ = d * (∑ i ∈ I, w i) := by
          rw [← Finset.sum_mul, mul_comm]
  have hC : ∑ j ∈ J, a j * (∑ i ∈ B j, w i * c i) = d * (∑ i ∈ I, w i * c i) := by
    have h1 : ∀ j ∈ J, a j * (∑ i ∈ B j, w i * c i) =
        ∑ i ∈ I, if i ∈ B j then a j * (w i * c i) else 0 := by
      intro j hj
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun hi => ⟨(hB j hj).1 hi, hi⟩, fun h => h.2⟩
    calc ∑ j ∈ J, a j * (∑ i ∈ B j, w i * c i)
        = ∑ j ∈ J, ∑ i ∈ I, (if i ∈ B j then a j * (w i * c i) else 0) :=
          Finset.sum_congr rfl h1
      _ = ∑ i ∈ I, ∑ j ∈ J, (if i ∈ B j then a j * (w i * c i) else 0) := Finset.sum_comm
      _ = ∑ i ∈ I, (w i * c i) * (∑ j ∈ J.filter (fun j => i ∈ B j), a j) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum, ← Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j hj
          ring
      _ = ∑ i ∈ I, (w i * c i) * d := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hdeg i hi]
      _ = d * (∑ i ∈ I, w i * c i) := by
          rw [← Finset.sum_mul, mul_comm]
  have hne : ∃ j ∈ J, 0 < a j ∧ 0 < (∑ i ∈ B j, w i) := by
    have hpos : 0 < ∑ j ∈ J, a j * (∑ i ∈ B j, w i) := by
      rw [hM]
      exact mul_pos hd hmass
    by_contra hcon
    have hle : ∀ j ∈ J, a j * (∑ i ∈ B j, w i) ≤ 0 := by
      intro j hj
      have ha := (hB j hj).2
      have hm : 0 ≤ ∑ i ∈ B j, w i :=
        Finset.sum_nonneg (fun i hi => hw i ((hB j hj).1 hi))
      by_cases h1 : 0 < a j
      · have h2 : ¬ 0 < (∑ i ∈ B j, w i) := by
          intro h2
          exact hcon ⟨j, hj, h1, h2⟩
        have h3 : (∑ i ∈ B j, w i) ≤ 0 := le_of_not_gt h2
        nlinarith
      · have h3 : a j ≤ 0 := le_of_not_gt h1
        nlinarith
    have hsum : ∑ j ∈ J, a j * (∑ i ∈ B j, w i) ≤ ∑ j ∈ J, (0 : ℚ) :=
      Finset.sum_le_sum hle
    simp at hsum
    linarith
  have key : ∃ j ∈ J, 0 < a j ∧ 0 < (∑ i ∈ B j, w i) ∧
      (∑ i ∈ B j, w i * c i) * (∑ i ∈ I, w i) ≤
        (∑ i ∈ I, w i * c i) * (∑ i ∈ B j, w i) := by
    by_contra hno
    have hgt : ∀ j ∈ J, 0 < a j → 0 < (∑ i ∈ B j, w i) →
        (∑ i ∈ I, w i * c i) * (∑ i ∈ B j, w i) <
          (∑ i ∈ B j, w i * c i) * (∑ i ∈ I, w i) := by
      intro j hj haj hmj
      have hnot : ¬ ((∑ i ∈ B j, w i * c i) * (∑ i ∈ I, w i) ≤
          (∑ i ∈ I, w i * c i) * (∑ i ∈ B j, w i)) := by
        intro hle
        exact hno ⟨j, hj, haj, hmj, hle⟩
      exact lt_of_not_ge hnot
    have hle_all : ∀ j ∈ J, a j * ((∑ i ∈ I, w i * c i) * (∑ i ∈ B j, w i)) ≤
        a j * ((∑ i ∈ B j, w i * c i) * (∑ i ∈ I, w i)) := by
      intro j hj
      by_cases haj : 0 < a j
      · by_cases hmj : 0 < (∑ i ∈ B j, w i)
        · exact mul_le_mul_of_nonneg_left (le_of_lt (hgt j hj haj hmj)) (le_of_lt haj)
        · have hm0 : (∑ i ∈ B j, w i) = 0 :=
            le_antisymm (le_of_not_gt hmj)
              (Finset.sum_nonneg (fun i hi => hw i ((hB j hj).1 hi)))
          have hcost0 : ∑ i ∈ B j, w i * c i = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            have hwi0 : w i = 0 := by
              have hnn : ∀ i ∈ B j, 0 ≤ w i := fun i hi => hw i ((hB j hj).1 hi)
              exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hm0 i hi
            rw [hwi0, zero_mul]
          rw [hm0, hcost0]
          simp
      · have ha0 : a j = 0 := le_antisymm (le_of_not_gt haj) (hB j hj).2
        rw [ha0]
        simp
    have hstrict : ∃ j ∈ J, a j * ((∑ i ∈ I, w i * c i) * (∑ i ∈ B j, w i)) <
        a j * ((∑ i ∈ B j, w i * c i) * (∑ i ∈ I, w i)) := by
      obtain ⟨j0, hj0, ha0, hm0⟩ := hne
      exact ⟨j0, hj0, mul_lt_mul_of_pos_left (hgt j0 hj0 ha0 hm0) ha0⟩
    have hsumlt := Finset.sum_lt_sum hle_all hstrict
    have hL : ∑ j ∈ J, a j * ((∑ i ∈ I, w i * c i) * (∑ i ∈ B j, w i))
        = (∑ i ∈ I, w i * c i) * (d * (∑ i ∈ I, w i)) := by
      calc ∑ j ∈ J, a j * ((∑ i ∈ I, w i * c i) * (∑ i ∈ B j, w i))
          = (∑ i ∈ I, w i * c i) * ∑ j ∈ J, a j * (∑ i ∈ B j, w i) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            ring
        _ = (∑ i ∈ I, w i * c i) * (d * (∑ i ∈ I, w i)) := by rw [hM]
    have hR : ∑ j ∈ J, a j * ((∑ i ∈ B j, w i * c i) * (∑ i ∈ I, w i))
        = (∑ i ∈ I, w i) * (d * (∑ i ∈ I, w i * c i)) := by
      calc ∑ j ∈ J, a j * ((∑ i ∈ B j, w i * c i) * (∑ i ∈ I, w i))
          = (∑ i ∈ I, w i) * ∑ j ∈ J, a j * (∑ i ∈ B j, w i * c i) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            ring
        _ = (∑ i ∈ I, w i) * (d * (∑ i ∈ I, w i * c i)) := by rw [hC]
    rw [hL, hR] at hsumlt
    have heq : (∑ i ∈ I, w i * c i) * (d * (∑ i ∈ I, w i))
        = (∑ i ∈ I, w i) * (d * (∑ i ∈ I, w i * c i)) := by ring
    linarith [hsumlt, heq]
  exact key
