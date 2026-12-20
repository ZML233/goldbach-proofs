import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz55sAnchor : (by
  classical
  exact
    ∀ (I J : Finset ℕ) (p q : ℕ → ℝ) (f : ℕ → ℕ → ℤ),
      (∀ i ∈ I, 0 ≤ p i ∧ ∀ j ∈ J, f i j ^ 2 = 1) → (∀ j ∈ J, 0 ≤ q j) →
      (∑ i ∈ I, p i) = 1 → (∑ j ∈ J, q j) = 1 →
      ∃ h ∈ I, ∃ k ∈ J, 0 < p h * q k ∧
        (∑ i ∈ I, ∑ j ∈ J, if f i j ≠ f i k * f h j * f h k then p i * q j else 0) ≤
          ∑ i ∈ I, ∑ a ∈ I, ∑ j ∈ J, ∑ b ∈ J,
            if f i j * f i b * f a j * f a b = -1 then p i * p a * q j * q b else 0) := by
  classical
  intro I J p q f hpf hq hp1 hq1
  have hsign : ∀ a b c d : ℤ, a ^ 2 = 1 → b ^ 2 = 1 → c ^ 2 = 1 → d ^ 2 = 1 →
      (a ≠ b * c * d ↔ a * b * c * d = -1) := by
    intro a b c d ha hb hc hd
    rcases sq_eq_one_iff.mp ha with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hb with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hc with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hd with rfl | rfl <;>
    decide
  set R : ℝ := ∑ i ∈ I, ∑ a ∈ I, ∑ j ∈ J, ∑ b ∈ J,
    if f i j * f i b * f a j * f a b = -1 then p i * p a * q j * q b else 0
  have hsum_pq : ∑ h ∈ I, ∑ k ∈ J, p h * q k = 1 := by
    calc
      ∑ h ∈ I, ∑ k ∈ J, p h * q k
          = ∑ h ∈ I, p h * (∑ k ∈ J, q k) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [← Finset.mul_sum]
      _ = (∑ h ∈ I, p h) * (∑ k ∈ J, q k) := by
            rw [← Finset.sum_mul]
      _ = 1 := by rw [hp1, hq1, mul_one]
  have havg : ∑ h ∈ I, ∑ k ∈ J, (p h * q k) *
      (∑ i ∈ I, ∑ j ∈ J, if f i j ≠ f i k * f h j * f h k then p i * q j else 0) = R := by
    calc
      ∑ h ∈ I, ∑ k ∈ J, (p h * q k) *
          (∑ i ∈ I, ∑ j ∈ J, if f i j ≠ f i k * f h j * f h k then p i * q j else 0)
          = ∑ h ∈ I, ∑ k ∈ J, ∑ i ∈ I, ∑ j ∈ J,
              if f i j * f i k * f h j * f h k = -1 then p i * p h * q j * q k else 0 := by
            refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have heq := hsign (f i j) (f i k) (f h j) (f h k)
              ((hpf i hi).2 j hj) ((hpf i hi).2 k hk) ((hpf h hh).2 j hj) ((hpf h hh).2 k hk)
            by_cases hne : f i j ≠ f i k * f h j * f h k
            · have hm1 : f i j * f i k * f h j * f h k = -1 := heq.mp hne
              rw [if_pos hne, if_pos hm1]
              ring
            · have hm1 : f i j * f i k * f h j * f h k ≠ -1 := mt heq.mpr hne
              rw [if_neg hne, if_neg hm1, mul_zero]
      _ = ∑ h ∈ I, ∑ i ∈ I, ∑ k ∈ J, ∑ j ∈ J,
            if f i j * f i k * f h j * f h k = -1 then p i * p h * q j * q k else 0 := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ i ∈ I, ∑ h ∈ I, ∑ k ∈ J, ∑ j ∈ J,
            if f i j * f i k * f h j * f h k = -1 then p i * p h * q j * q k else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ i ∈ I, ∑ h ∈ I, ∑ j ∈ J, ∑ k ∈ J,
            if f i j * f i k * f h j * f h k = -1 then p i * p h * q j * q k else 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.sum_comm]
      _ = R := rfl
  have hex_h : ∃ h₀ ∈ I, 0 < p h₀ := by
    by_contra h
    have hzero : ∀ i ∈ I, p i = 0 := by
      intro i hi
      have hle : ¬ 0 < p i := fun hpos => h ⟨i, hi, hpos⟩
      linarith [(hpf i hi).1]
    have hsum0 : ∑ i ∈ I, p i = 0 := Finset.sum_eq_zero hzero
    linarith [hp1, hsum0]
  have hex_k : ∃ k₀ ∈ J, 0 < q k₀ := by
    by_contra h
    have hzero : ∀ j ∈ J, q j = 0 := by
      intro j hj
      have hle : ¬ 0 < q j := fun hpos => h ⟨j, hj, hpos⟩
      linarith [hq j hj]
    have hsum0 : ∑ j ∈ J, q j = 0 := Finset.sum_eq_zero hzero
    linarith [hq1, hsum0]
  by_contra hno
  have hgt : ∀ h ∈ I, ∀ k ∈ J, 0 < p h * q k →
      R < ∑ i ∈ I, ∑ j ∈ J, if f i j ≠ f i k * f h j * f h k then p i * q j else 0 := by
    intro h hh k hk hpos
    by_contra hle
    exact hno ⟨h, hh, k, hk, hpos, not_lt.mp hle⟩
  have hle_term : ∀ h ∈ I, ∀ k ∈ J,
      (p h * q k) * R ≤
        (p h * q k) * (∑ i ∈ I, ∑ j ∈ J, if f i j ≠ f i k * f h j * f h k then p i * q j else 0) := by
    intro h hh k hk
    have hnn : 0 ≤ p h * q k := mul_nonneg (hpf h hh).1 (hq k hk)
    rcases hnn.eq_or_lt with hzero | hpos
    · rw [← hzero, zero_mul, zero_mul]
    · exact le_of_lt (mul_lt_mul_of_pos_left (hgt h hh k hk hpos) hpos)
  rcases hex_h with ⟨h₀, hh₀, hp₀⟩
  rcases hex_k with ⟨k₀, hk₀, hq₀⟩
  have hlt_inner : ∑ k ∈ J, (p h₀ * q k) * R <
      ∑ k ∈ J, (p h₀ * q k) *
        (∑ i ∈ I, ∑ j ∈ J, if f i j ≠ f i k * f h₀ j * f h₀ k then p i * q j else 0) := by
    refine Finset.sum_lt_sum (fun k hk => hle_term h₀ hh₀ k hk) ?_
    refine ⟨k₀, hk₀, ?_⟩
    have hpos := mul_pos hp₀ hq₀
    exact mul_lt_mul_of_pos_left (hgt h₀ hh₀ k₀ hk₀ hpos) hpos
  have hlt_outer : ∑ h ∈ I, ∑ k ∈ J, (p h * q k) * R <
      ∑ h ∈ I, ∑ k ∈ J, (p h * q k) *
        (∑ i ∈ I, ∑ j ∈ J, if f i j ≠ f i k * f h j * f h k then p i * q j else 0) := by
    refine Finset.sum_lt_sum (fun h hh => Finset.sum_le_sum fun k hk => hle_term h hh k hk) ?_
    exact ⟨h₀, hh₀, hlt_inner⟩
  have hlhs : ∑ h ∈ I, ∑ k ∈ J, (p h * q k) * R = R := by
    calc
      ∑ h ∈ I, ∑ k ∈ J, (p h * q k) * R
          = ∑ h ∈ I, (∑ k ∈ J, p h * q k) * R := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [← Finset.sum_mul]
      _ = (∑ h ∈ I, ∑ k ∈ J, p h * q k) * R := by
            rw [← Finset.sum_mul]
      _ = R := by rw [hsum_pq, one_mul]
  rw [hlhs, havg] at hlt_outer
  exact lt_irrefl R hlt_outer
