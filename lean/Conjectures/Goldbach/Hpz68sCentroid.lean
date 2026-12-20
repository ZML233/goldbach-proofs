import Mathlib
import ResearchSupport.Defs

theorem Conjectures.Goldbach.Hpz68sCentroid : by
  classical
  exact
    ∀ (h : ℕ) (t d : ℤ) (x y : ℕ → ℝ) (P : ℤ → ℝ),
      let I := Finset.range (h+1)
      (∀ u : ℤ, P u ≤ P (u+1)+1) → (∀ i ∈ I, 0 ≤ x i ∧ 0 ≤ y i) →
      (∑ i ∈ I, x i) = (∑ i ∈ I, y i) →
      let m := ∑ i ∈ I, x i
      let C := ∑ i ∈ I, (i : ℝ)*(x i-y i)
      let L := fun u : ℤ => ∑ i ∈ I, (x i*P (u-i) - y i*P (u-d-i))
      m*(P t-P (t+h-d)-h)+C ≤ L (t+h) ∧ L t ≤ m*(P t-P (t-h-d)+h)+C := by
  classical
  intro h t d x y P
  dsimp only
  intro hP hxy hsum
  let I := Finset.range (h+1)
  let m := ∑ i ∈ I, x i
  let C := ∑ i ∈ I, (i : ℝ)*(x i-y i)
  change (∑ i ∈ I, x i) = (∑ i ∈ I, y i) at hsum
  change ∀ i ∈ I, 0 ≤ x i ∧ 0 ≤ y i at hxy
  have hstep (u : ℤ) (k : ℕ) : P u ≤ P (u+(k:ℤ))+(k:ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hP (u+(k:ℤ))
      rw [Nat.cast_succ, Nat.cast_succ]
      have ha : u+((k:ℤ)+1) = u+(k:ℤ)+1 := by ring
      rw [ha]
      linarith
  have hlow (i : ℕ) (hi : i ∈ I) :
      x i*(P t-(h:ℝ)) - y i*P (t+h-d) + (i:ℝ)*(x i-y i) ≤
        x i*P (t+h-i) - y i*P (t+h-d-i) := by
    have hih : i ≤ h := by
      have := Finset.mem_range.mp hi
      omega
    have h1 := hstep t (h-i)
    rw [Nat.cast_sub hih, Nat.cast_sub hih] at h1
    have harg : t + ((h:ℤ)-(i:ℤ)) = t+h-i := by ring
    rw [harg] at h1
    have h2 := hstep (t+h-d-i) i
    have harg2 : t+h-d-i+(i:ℤ) = t+h-d := by ring
    rw [harg2] at h2
    have hx := mul_le_mul_of_nonneg_left
      (show P t - ((h:ℝ)-(i:ℝ)) ≤ P (t+h-i) by linarith) (hxy i hi).1
    have hy := mul_le_mul_of_nonneg_left h2 (hxy i hi).2
    nlinarith only [hx,hy]
  have hupp (i : ℕ) (hi : i ∈ I) :
      x i*P (t-i) - y i*P (t-d-i) ≤
        x i*P t - y i*(P (t-h-d)-(h:ℝ)) + (i:ℝ)*(x i-y i) := by
    have hih : i ≤ h := by
      have := Finset.mem_range.mp hi
      omega
    have h1 := hstep (t-i) i
    have harg : t-i+(i:ℤ) = t := by ring
    rw [harg] at h1
    have h2 := hstep (t-h-d) (h-i)
    rw [Nat.cast_sub hih, Nat.cast_sub hih] at h2
    have harg2 : t-h-d+((h:ℤ)-(i:ℤ)) = t-d-i := by ring
    rw [harg2] at h2
    have hx := mul_le_mul_of_nonneg_left h1 (hxy i hi).1
    have hy := mul_le_mul_of_nonneg_left
      (show P (t-h-d) - ((h:ℝ)-(i:ℝ)) ≤ P (t-d-i) by linarith) (hxy i hi).2
    nlinarith only [hx,hy]
  have hLsum : (∑ i ∈ I,
      (x i*(P t-(h:ℝ)) - y i*P (t+h-d) + (i:ℝ)*(x i-y i))) =
        m*(P t-P (t+h-d)-h)+C := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change m*(P t-(h:ℝ)) - (∑ i ∈ I, y i)*P (t+h-d) + C = _
    rw [← hsum]
    change m*(P t-(h:ℝ)) - m*P (t+h-d)+C = _
    ring
  have hUsum : (∑ i ∈ I,
      (x i*P t - y i*(P (t-h-d)-(h:ℝ)) + (i:ℝ)*(x i-y i))) =
        m*(P t-P (t-h-d)+h)+C := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change m*P t - (∑ i ∈ I, y i)*(P (t-h-d)-(h:ℝ)) + C = _
    rw [← hsum]
    change m*P t-m*(P (t-h-d)-(h:ℝ))+C = _
    ring
  change m*(P t-P (t+h-d)-h)+C ≤
      (∑ i ∈ I, (x i*P (t+h-i)-y i*P (t+h-d-i))) ∧
    (∑ i ∈ I, (x i*P (t-i)-y i*P (t-d-i))) ≤ m*(P t-P (t-h-d)+h)+C
  constructor
  · rw [← hLsum]
    exact Finset.sum_le_sum hlow
  · rw [← hUsum]
    exact Finset.sum_le_sum hupp
