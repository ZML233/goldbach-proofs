import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz35mBalance : (by
  classical
  exact
    ∀ (I H : Finset ℕ) (X Y : ℕ → Finset ℕ) (w : ℕ → ℚ) (a b : ℚ),
      I.Nonempty → (∀ i ∈ I, X i ⊆ H ∧ Y i ⊆ H) →
      (∀ q ∈ H, (I.filter fun i => q ∈ X i).card = (I.filter fun i => q ∈ Y i).card) →
      (∀ i ∈ I, a ≤ ∑ q ∈ X i, w q) →
      (∀ i ∈ I, b ≤ ∑ q ∈ Y i, (1-w q)) →
      (a+b)*(I.card : ℚ) ≤ ∑ i ∈ I, ((Y i).card : ℚ)) := by
  intro I H X Y w a b _ hs hc hX hY
  have count (Z : ℕ → Finset ℕ) (hz : ∀ i ∈ I, Z i ⊆ H) :
      (∑ i ∈ I, ∑ q ∈ Z i, w q) =
        ∑ q ∈ H, ((I.filter fun i => q ∈ Z i).card : ℚ) * w q := by
    calc
      _ = ∑ i ∈ I, ∑ q ∈ H, if q ∈ Z i then w q else 0 := by
        refine sum_congr rfl fun i hi => ?_
        rw [← sum_filter]
        have he : (H.filter fun q => q ∈ Z i) = Z i := by
          ext q
          exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hz i hi h,h⟩⟩
        rw [he]
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun q _ => by rw [← sum_filter,sum_const,nsmul_eq_mul]
  have he : (∑ i ∈ I, ∑ q ∈ X i, w q) = ∑ i ∈ I, ∑ q ∈ Y i, w q := by
    rw [count X (fun i hi => (hs i hi).1),count Y (fun i hi => (hs i hi).2)]
    exact sum_congr rfl fun q hq => by rw [hc q hq]
  have h₁ := sum_le_sum hX
  have h₂ := sum_le_sum hY
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h₁ h₂
  linarith
