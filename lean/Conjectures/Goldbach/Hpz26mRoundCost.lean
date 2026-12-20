import Mathlib
open Finset
set_option maxHeartbeats 1800000 in
theorem Conjectures.Goldbach.Hpz26mRoundCost : (by
  classical
  exact
    ∀ (n : ℕ) (H : Fin n → Fin n → ℚ),
      (∀ i j, H i j = H j i) →
      let q := fun x : Fin n → ℚ => ∑ i, ∑ j, x i * H i j * x j
      ∀ (x : Fin n → ℚ) (S : Finset (Fin n)),
      let f := fun i => x i - (⌊x i⌋ : ℤ)
      ∃ y : Fin n → ℚ,
        (∀ i ∈ S, ∃ z : ℤ, y i = z ∧ |y i - x i| < 1) ∧
        (∀ i, i ∉ S → y i = x i) ∧
        q y ≤ q x + ∑ i ∈ S, H i i * f i * (1 - f i)) := by
  classical
  intro n H _ q x S f
  induction S using Finset.induction_on with
  | empty => exact ⟨x,by simp,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨y,hy,hout,hcost⟩ := ih
    let a := (⌊x i⌋ : ℚ)
    let A := fun j => if j = i then a else y j
    let B := fun j => if j = i then a+1 else y j
    have yi := hout i hi
    have fi : f i = x i - a := rfl
    have h0 : 0 ≤ f i := sub_nonneg.mpr (Int.floor_le _)
    have h1 : f i < 1 := by rw [fi]; unfold a; linarith [Int.lt_floor_add_one (x i)]
    have avg : (1-f i)*q A + f i*q B = q y + H i i*f i*(1-f i) := by
      let g := fun j k => if j = i then (if k = i then H i i*f i*(1-f i) else 0) else 0
      have eq : (∑ j, ∑ k, g j k) = H i i*f i*(1-f i) := by simp [g]
      rw [← eq]
      unfold q
      rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      by_cases hj : j = i <;> by_cases hk : k = i <;>
        simp [A,B,g,hj,hk,yi,fi] <;> ring
    have low : q A ≤ q y + H i i*f i*(1-f i) ∨
        (0 < f i ∧ q B ≤ q y + H i i*f i*(1-f i)) := by
      by_cases z : f i = 0
      · left
        simp [z] at avg ⊢
        exact avg.le
      have pos := lt_of_le_of_ne h0 (Ne.symm z)
      by_cases hl : q A ≤ q y + H i i*f i*(1-f i)
      · exact Or.inl hl
      refine Or.inr ⟨pos,le_of_not_gt fun hb => ?_⟩
      have u := mul_lt_mul_of_pos_left (lt_of_not_ge hl) (sub_pos.mpr h1)
      have v := mul_lt_mul_of_pos_left hb pos
      linarith only [u,v,avg]
    have combine (z : Fin n → ℚ) (hz : ∃ m : ℤ, z i = m ∧ |z i - x i| < 1)
        (same : ∀ j, j ≠ i → z j = y j)
        (cost : q z ≤ q y + H i i*f i*(1-f i)) :
        (∀ j ∈ insert i S, ∃ m : ℤ, z j = m ∧ |z j - x j| < 1) ∧
        (∀ j, j ∉ insert i S → z j = x j) ∧
        q z ≤ q x + ∑ j ∈ insert i S, H j j * f j * (1 - f j) := by
      refine ⟨?_,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact hz
        · rw [same j (by rintro rfl; contradiction)]
          exact hy j hj
      · intro j hj
        simp only [mem_insert,not_or] at hj
        exact (same j hj.1).trans (hout j hj.2)
      · rw [sum_insert hi]
        linarith
    rcases low with h|⟨hp,h⟩
    · refine ⟨A,combine A ⟨⌊x i⌋,by simp [A,a],?_⟩ (fun j hj => by simp [A,hj]) h⟩
      simp only [A,if_true]
      rw [abs_lt]
      constructor <;> linarith
    · refine ⟨B,combine B ⟨⌊x i⌋+1,by simp [B,a],?_⟩ (fun j hj => by simp [B,hj]) h⟩
      simp only [B,if_true]
      rw [abs_lt]
      constructor <;> linarith
