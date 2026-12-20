import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz40mPair : (by
  classical
  exact
    ∀ (T I : Finset ℕ) (r : ℕ → ℕ) (w : ℕ → ℚ) (f : ℕ → ℕ → ℚ),
      let d := fun i => ∑ t ∈ T, w t * (f i t)^2
      let K := fun x y => ∑ i ∈ I, f i x * f i y / d i
      (∀ t ∈ T, 0 ≤ w t ∧ (r t = 0 → 1 ≤ w t)) →
      (∀ i ∈ I, 0 < d i) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (∑ t ∈ T, w t * f i t * f j t) = 0) →
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → r x = 0 → r y = 0 →
        (K x y)^2 ≤ (1 - K x x) * (1 - K y y)) := by
  classical
  intro T I r w f d K hw hd ho x hx y hy hxy hr hs
  have sym : K y x = K x y := sum_congr rfl (fun i _ => by rw [mul_comm])
  have test (a b : ℚ) :
      (a*K x x+b*K x y)^2+(a*K x y+b*K y y)^2 ≤
        a*(a*K x x+b*K x y)+b*(a*K x y+b*K y y) := by
    let c := fun i => (a*f i x+b*f i y)/d i
    let F := fun t => ∑ i ∈ I, c i*f i t
    have hF (t) : F t = a*K x t+b*K y t := by
      unfold K F
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by unfold c;ring)
    have hx' : F x = a*K x x+b*K x y := by rw [hF,sym]
    rw [← hx',← hF y]
    have he (i) (hi : i ∈ I) : ∑ t ∈ T, w t*f i t*F t = a*f i x+b*f i y := by
      unfold F
      simp only [mul_sum]
      rw [sum_comm,sum_eq_single_of_mem i hi]
      · calc
          _ = ∑ t ∈ T, c i*(w t*(f i t)^2) := sum_congr rfl (fun _ _ => by ring)
          _ = c i*d i := by rw [← mul_sum]
          _ = _ := div_mul_cancel₀ _ (hd _ hi).ne'
      intro j hj hn
      calc
        _ = ∑ t ∈ T, c j*(w t*f i t*f j t) := sum_congr rfl (fun _ _ => by ring)
        _ = 0 := by rw [← mul_sum,ho i hi j hj (Ne.symm hn),mul_zero]
    have hl : F x^2 + F y^2 ≤ ∑ t ∈ T, w t * (F t)^2 := by
      have sub : ({x,y} : Finset ℕ) ⊆ T := insert_subset hx (singleton_subset_iff.mpr hy)
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
        (fun t ht _ => mul_nonneg (hw t ht).1 (sq_nonneg (F t))))
      rw [sum_pair hxy]
      exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) ((hw _ hx).2 hr))
        (le_mul_of_one_le_left (sq_nonneg _) ((hw _ hy).2 hs))
    apply hl.trans_eq
    calc
      _ = ∑ t ∈ T, F t*(w t*F t) := sum_congr rfl (fun _ _ => by ring)
      _ = ∑ t ∈ T, ∑ i ∈ I, c i*(w t*f i t*F t) := by
        apply sum_congr rfl
        intro t _
        conv_lhs => lhs; unfold F
        rw [sum_mul]
        exact sum_congr rfl (fun _ _ => by ring)
      _ = _ := by
        rw [sum_comm]
        unfold F
        rw [mul_sum,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        rw [← mul_sum,he i hi]
        ring
  have h := test 1 0
  simp only [one_mul,zero_mul,add_zero] at h
  by_cases ha : K x x = 1
  · rw [ha] at h ⊢
    nlinarith
  have hv : 0 < 1 - K x x := sub_pos.mpr (lt_of_le_of_ne (by nlinarith [sq_nonneg (K x y), sq_nonneg (K x x-1)]) ha)
  have q (a b : ℚ) : a*(a*K x x+b*K x y)+b*(a*K x y+b*K y y) ≤ a^2+b^2 := by
    nlinarith only [test a b,sq_nonneg (a-(a*K x x+b*K x y)),
      sq_nonneg (b-(a*K x y+b*K y y))]
  apply le_of_mul_le_mul_left _ hv
  linarith only [q (K x y) (1-K x x)]
