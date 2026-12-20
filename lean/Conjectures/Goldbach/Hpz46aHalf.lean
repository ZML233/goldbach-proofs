import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Goldbach.Hpz46aHalf : (by
  classical
  exact
    ∀ (T : Finset ℕ) (a b w x : ℕ → ℕ) (n : ℕ),
      0 < n → x 0 = 0 → (∀ v, x v ≤ 2*n) →
      let E := fun (m : ℕ) (z : ℕ → ℕ) =>
        ∑ i ∈ T, (w i : ℤ) * |(m : ℤ) - (z (a i) : ℤ) - (z (b i) : ℤ)|
      ∃ y : ℕ → ℕ, y 0 = 0 ∧ (∀ v, y v ≤ 2) ∧ (n : ℤ) * E 2 y ≤ E (2*n) x) := by
  classical
  intro T a b w x n hn hx h E
  let r := fun t z : ℕ => (if t < z then (1 : ℤ) else 0) +
    (if 2*n-t ≤ z then (1 : ℤ) else 0)
  have mir (x y : ℕ) (hx : x ≤ 2*n) (hy : y ≤ 2*n) :
      (∑ t ∈ Finset.range n, |2 - r t x - r t y|) =
        |2 * (n : ℤ) - (x : ℤ) - (y : ℤ)| := by
    have tot (z : ℕ) (hz : z ≤ 2*n) : ∑ t ∈ Finset.range n, r t z = (z : ℤ) := by
      have e : (Finset.range n).filter (fun t => t < z) = Finset.range (min n z) := by
        ext; simp only [Finset.mem_filter,Finset.mem_range]; omega
      have f : (Finset.range n).filter (fun t => 2*n-t ≤ z) = Finset.Ico (2*n-z) n := by
        ext; simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]; omega
      simp only [r,Finset.sum_add_distrib,Finset.sum_boole,e,f,Finset.card_range,Nat.card_Ico]
      omega
    have a : (∑ t ∈ Finset.range n, (2 - r t x - r t y)) = 2 * (n : ℤ) - x - y := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, tot x hx,tot y hy,
        Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
    rw [← a]
    by_cases h : x+y ≤ 2*n
    · have b (t) (ht : t ∈ Finset.range n) : 0 ≤ 2 - r t x - r t y := by
        rw [Finset.mem_range] at ht
        unfold r
        split_ifs <;> omega
      rw [abs_of_nonneg (Finset.sum_nonneg b)]
      exact Finset.sum_congr rfl fun i hi => abs_of_nonneg (b i hi)
    · have b (t) (ht : t ∈ Finset.range n) : 2 - r t x - r t y ≤ 0 := by
        rw [Finset.mem_range] at ht
        unfold r
        split_ifs <;> omega
      rw [abs_of_nonpos (Finset.sum_nonpos b), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => abs_of_nonpos (b i hi)
  let y := fun t v => (r t (x v)).toNat
  have cast (t v) : (y t v : ℤ) = r t (x v) := by
    unfold y r
    split_ifs <;> omega
  have e : ∑ t ∈ Finset.range n, E 2 (y t) = E (2*n) x := by
    unfold E
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [cast,← Finset.mul_sum, Nat.cast_mul, Nat.cast_ofNat, mir _ _ (h _) (h _)]
  obtain ⟨t,ht,hm⟩ := (Finset.range n).exists_min_image (fun t => E 2 (y t))
    ⟨0,Finset.mem_range.mpr hn⟩
  refine ⟨y t,?_,?_,?_⟩
  · have := Finset.mem_range.mp ht
    unfold y r
    rw [hx]
    split_ifs <;> omega
  · intro v
    unfold y r
    split_ifs <;> omega
  · rw [← e]
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.range n) (f := fun _ => E 2 (y t)) (g := fun i => E 2 (y i)) hm)
