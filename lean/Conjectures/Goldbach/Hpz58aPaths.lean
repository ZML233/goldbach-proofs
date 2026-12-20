import Mathlib

theorem Conjectures.Goldbach.Hpz58aPaths : (by
  classical
  exact
    ∀ (n : ℕ) [NeZero n] (r L : ℕ) (f : ZMod n → ℤ),
      0 < L → ((L*r : ℕ) : ZMod n) = 0 →
      (∑ x : ZMod n, ∑ j ∈ Finset.range L, |f x - f (x - ((j*r : ℕ) : ZMod n))|) ≤
        ((L^2 / 4 : ℕ) : ℤ) * (∑ x : ZMod n, |f x - f (x - (r : ZMod n))|)) := by
  classical
  intro n inst r L f _hL hret
  let D (a : ZMod n) := ∑ x : ZMod n, |f x - f (x - a)|
  have reverse (a : ZMod n) : D (-a) = D a := by
    unfold D
    rw [← (Equiv.subRight a).sum_comp (fun x => |f x - f (x - -a)|)]
    refine Finset.sum_congr rfl fun x _ => ?_
    change |f (x - a) - f (x - a - -a)| = _
    rw [sub_neg_eq_add, sub_add_cancel, abs_sub_comm]
  have triangle (a b : ZMod n) : D (a+b) ≤ D a + D b := by
    unfold D
    rw [← (Equiv.subRight a).sum_comp (fun x => |f x - f (x - b)|),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← sub_sub]
    exact abs_sub_le _ (f (x-a)) _
  have walk (j : ℕ) : D ↑(j*r) ≤ (j : ℤ) * D r := by
    induction j with
    | zero => simp [D]
    | succ j ih =>
      rw [Nat.succ_mul, Nat.cast_add, Nat.cast_succ, add_mul, one_mul]
      exact (triangle _ _).trans (add_le_add_left ih _)
  have short (j : ℕ) (hj : j < L) :
      D ↑(j*r) ≤ (min j (L-j) : ℕ) * D r := by
    rcases le_total j (L-j) with h | h
    · rw [min_eq_left h]
      exact walk j
    · have e : (((L-j)*r : ℕ) : ZMod n) = -↑(j*r : ℕ) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← Nat.cast_add, ← Nat.add_mul, Nat.sub_add_cancel hj.le, hret]
      rw [min_eq_right h, ← reverse, ← e]
      exact walk (L-j)
  -- Increasing the length by two adds one to each inner distance.
  have count (m : ℕ) : (∑ j ∈ Finset.range m, min j (m-j)) = m^2 / 4 := by
    induction m using Nat.twoStepInduction with
    | zero => simp
    | one => norm_num
    | more m ih _ =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have e : (∑ j ∈ Finset.range m, min (j+1) (m+2-(j+1))) =
          ∑ j ∈ Finset.range m, (min j (m-j) + 1) := by
        apply Finset.sum_congr rfl
        intro j hj
        have := Finset.mem_range.mp hj
        omega
      rw [e, Finset.sum_add_distrib, ih, Finset.sum_const, smul_eq_mul,
        Finset.card_range, mul_one, show (m+2)^2 = m^2 + 4*m + 4 by ring]
      omega
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j ∈ Finset.range L, ((min j (L-j) : ℕ) : ℤ) * D r :=
      Finset.sum_le_sum fun j hj => short j (Finset.mem_range.mp hj)
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, count]
