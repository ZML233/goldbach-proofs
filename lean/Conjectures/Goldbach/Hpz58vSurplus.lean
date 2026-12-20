import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz58vSurplus : (by
  classical
  exact
    ∀ (X T : Finset ℕ) (A : ℕ → Finset ℕ) (d z e : ℕ → ℚ) (D l h : ℚ),
      (∀ t ∈ T, A t ⊆ X) → 0 ≤ D → l ≤ h → (∑ t ∈ T, d t) = 0 →
      (∀ t ∈ T, d t ≤ D) →
      (∀ i ∈ X, |z i - (∑ t ∈ T.filter (fun t => i ∈ A t), d t)| ≤ e i) →
      (∀ t ∈ T, l ≤ (∑ i ∈ A t, z i) ∧ (∑ i ∈ A t, z i) ≤ h) →
      (∑ i ∈ X, (z i)^2) ≤ (∑ i ∈ X, e i * |z i|) +
        (h-l)*D*((T.filter (fun t => 0 < d t)).card : ℚ)) := by
  classical
  intro X T A d z e D l h hsub hD hlh hd htop he hbox
  let f (i : ℕ) := ∑ t ∈ T.filter (fun t => i ∈ A t), d t
  let s (t : ℕ) := ∑ i ∈ A t, z i
  have step (i : ℕ) (hi : i ∈ X) :
      (z i)^2 ≤ e i * |z i| + f i * z i := by
    have h1 : (z i - f i) * z i ≤ e i * |z i| := calc
      _ ≤ |(z i - f i) * z i| := le_abs_self _
      _ = |z i - f i| * |z i| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (he i hi) (abs_nonneg _)
    linarith only [h1]
  have exch : (∑ i ∈ X, f i * z i) = ∑ t ∈ T, d t * s t := by
    unfold f s
    simp_rw [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro t ht
    have eq : X.filter (fun i => i ∈ A t) = A t := by
      ext i
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hi => hsub t ht hi)
    rw [← Finset.sum_filter, eq, Finset.mul_sum]
  have single (t : ℕ) (ht : t ∈ T) :
      d t * s t ≤ d t * l + (if 0 < d t then (h-l)*D else 0) := by
    obtain ⟨low, high⟩ : l ≤ s t ∧ s t ≤ h := hbox t ht
    split_ifs with hp
    · nlinarith only [mul_le_mul_of_nonneg_left high hp.le,
        mul_le_mul_of_nonneg_left (htop t ht) (sub_nonneg.mpr hlh)]
    · rw [add_zero]
      exact mul_le_mul_of_nonpos_left low (le_of_not_gt hp)
  calc
    _ ≤ ∑ i ∈ X, (e i * |z i| + f i * z i) := Finset.sum_le_sum step
    _ = (∑ i ∈ X, e i * |z i|) + ∑ t ∈ T, d t * s t := by
      rw [Finset.sum_add_distrib, exch]
    _ ≤ (∑ i ∈ X, e i * |z i|) +
        ∑ t ∈ T, (d t * l + (if 0 < d t then (h-l)*D else 0)) :=
      by exact add_le_add_right (Finset.sum_le_sum single) _
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hd, zero_mul, zero_add,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm _ ((h-l)*D)]
