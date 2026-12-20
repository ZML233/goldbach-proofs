import Mathlib

theorem Conjectures.Goldbach.Hpz55aNull : (by
  classical
  exact
    ∀ (Q : ℕ) (D T : Finset ℕ) (c w : ℕ → ℚ),
      0 < Q → (∀ d ∈ D, 0 < d ∧ d ∣ Q ∧ 0 < c d) →
      let Y := fun d r : ℕ => ∑ t ∈ T, w t * ((d:ℚ) - 1 - 2 * ((r+t) % d : ℕ))
      let M := fun d i : ℕ => ∑ t ∈ T.filter (fun t => t % d = i), w t
      ((∀ r < Q, (∑ d ∈ D, c d * Y d r) = 0) ↔
        (∀ d ∈ D, ∀ i < d, ∀ j < d, M d i = M d j))) := by
  classical
  intro Q D T c w hQ hD Y M
  let W := ∑ t ∈ T, w t
  let U := fun (d i : ℕ) => (d:ℚ) * M d i - W
  have fm (d : ℕ) (hd : 0 < d) (f : ℕ → ℚ) :
      (∑ t ∈ T, w t * f (t % d)) = ∑ i ∈ Finset.range d, M d i * f i := by
    have hm (t : ℕ) (_ : t ∈ T) : t % d ∈ Finset.range d :=
      Finset.mem_range.mpr (Nat.mod_lt t hd)
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t => t % d) hm]
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp [M]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
  have sm (d : ℕ) (hd : 0 < d) : (∑ i ∈ Finset.range d, M d i) = W := by
    simpa [W] using (fm d hd (fun _ => 1)).symm
  constructor
  · intro h
    have he (r : ℕ) : (∑ d ∈ D, c d * Y d r) = 0 := by
      rw [← h (r % Q) (Nat.mod_lt r hQ)]
      refine Finset.sum_congr rfl ?_
      intro d hd
      congr 1
      dsimp [Y]
      apply Finset.sum_congr rfl
      intro t _
      have l : (r % Q + t) % d = (r+t) % d :=
        ((Nat.mod_modEq r Q).of_dvd (hD d hd).2.1).add_right t
      rw [l]
    have total (t : ℕ) : (∑ d ∈ D, c d * U d (t % d)) = 0 := by
      let r := Q - 1 - (t % Q)
      have ht : (r+1+t) ≡ 0 [MOD Q] := by
        have lt := Nat.mod_lt t hQ
        have eq : r + 1 + t % Q = Q := by dsimp [r]; omega
        apply ((Nat.mod_modEq t Q).symm.add_left (r+1)).trans
        rw [eq, Nat.modEq_zero_iff_dvd]
      have diff (d : ℕ) (hd : d ∈ D) :
          Y d (r+1) - Y d r = 2 * U d (t % d) := by
        have pd := (hD d hd).1
        have hh := ht.of_dvd (hD d hd).2.1
        dsimp [Y, U, W, M]
        rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro s _
        have spec : s % d = t % d ↔ (r+1+s) % d = 0 := by
          have h0 : (r+1+t) % d = 0 := by
            simpa [Nat.ModEq] using hh
          rw [← h0]
          exact ⟨fun hst => Nat.ModEq.add_left (r+1) (show s ≡ t [MOD d] from hst),
            fun hst => Nat.ModEq.add_left_cancel' (r+1) (show r+1+s ≡ r+1+t [MOD d] from hst)⟩
        have lr := Nat.mod_lt (r+s) pd
        have hs : (r+1+s) % d = ((r+s) % d + 1) % d := by
          rw [Nat.mod_add_mod, show r+1+s = r+s+1 by omega]
        simp only [spec, hs]
        by_cases hwrap : (r+s) % d + 1 = d
        · rw [hwrap, Nat.mod_self, if_pos rfl]
          have hc : (↑((r+s) % d) : ℚ) + 1 = d := by exact_mod_cast hwrap
          rw [← hc]
          push_cast
          ring
        · rw [Nat.mod_eq_of_lt (show (r+s) % d + 1 < d by omega), if_neg (by omega)]
          push_cast
          ring
      apply mul_left_cancel₀ (show (2:ℚ) ≠ 0 by norm_num)
      calc
        _ = (∑ d ∈ D, c d * Y d (r+1)) - ∑ d ∈ D, c d * Y d r := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl ?_
          intro d hd
          rw [← mul_sub, diff d hd]
          ring
        _ = _ := by rw [he, he]; ring
    let V := fun d => ∑ t ∈ T, w t * U d (t % d)
    have eq (d : ℕ) (hd : d ∈ D) :
        (d:ℚ) * V d = ∑ i ∈ Finset.range d, (U d i)^2 := by
      have pd := (hD d hd).1
      have hu : (∑ i ∈ Finset.range d, U d i) = 0 := by
        dsimp [U]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sm d pd, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, sub_self]
      dsimp only [V]
      rw [fm d pd (U d), ← add_zero (∑ i ∈ Finset.range d, (U d i)^2),
        ← mul_zero W, ← hu, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      dsimp [U]
      ring
    have sum0 : (∑ d ∈ D, c d * V d) = 0 := by
      calc
        _ = ∑ t ∈ T, w t * ∑ d ∈ D, c d * U d (t % d) := by
          dsimp only [V]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun d _ => ?_
          ring
        _ = 0 := by simp [total]
    have pv (d : ℕ) (hd : d ∈ D) : 0 ≤ c d * V d := by
      apply mul_nonneg (hD d hd).2.2.le
      have pd : (0:ℚ) < d := by exact_mod_cast (hD d hd).1
      apply nonneg_of_mul_nonneg_right _ pd
      rw [eq d hd]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    intro d hd i hi j hj
    have v0 := (Finset.sum_eq_zero_iff_of_nonneg pv).mp sum0 d hd
    have z := (mul_eq_zero.mp v0).resolve_left (hD d hd).2.2.ne'
    have s0 := (eq d hd).symm
    rw [z, mul_zero] at s0
    have h0 (a : ℕ) (ha : a < d) : (d:ℚ) * M d a = W := by
      have t := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (U d i))).mp s0 a
        (Finset.mem_range.mpr ha)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp t)
    have pd : (0:ℚ) < d := by exact_mod_cast (hD d hd).1
    exact mul_left_cancel₀ pd.ne' ((h0 i hi).trans (h0 j hj).symm)
  · intro h r _
    refine Finset.sum_eq_zero ?_
    intro d hd
    have pd := (hD d hd).1
    let X := fun i : ℕ => (d:ℚ)-1-2*(i % d : ℕ)
    have xs : (∑ i ∈ Finset.range d, X i) = 0 := by
      have aux (n : ℕ) (hn : n ≤ d) : (∑ i ∈ Finset.range n, X i) = n*((d:ℚ)-n) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih (by omega)]
          dsimp [X]
          rw [Nat.mod_eq_of_lt (show n < d by omega)]
          push_cast
          ring
      rw [aux d le_rfl, sub_self, mul_zero]
    have shift (l : ℕ) : (∑ i ∈ Finset.range d, X (l+i)) = 0 := by
      induction l with
      | zero => simpa using xs
      | succ l ih =>
        have rot := (Finset.sum_range_succ' (fun i => X (l+i)) d).symm.trans
          (Finset.sum_range_succ (fun i => X (l+i)) d)
        have xd : X (l+d) = X l := by simp [X]
        simp only [Nat.add_zero, xd, ih] at rot
        rw [← add_right_cancel rot]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [show l.succ+i=l+(i+1) by omega]
    have y0 : Y d r = 0 := by
      calc
        _ = ∑ t ∈ T, w t * X (r+t % d) := by
          simp only [X, Y, Nat.add_mod_mod]
        _ = ∑ i ∈ Finset.range d, M d i * X (r+i) := fm d pd (fun i => X (r+i))
        _ = ∑ i ∈ Finset.range d, M d 0 * X (r+i) := by
          exact Finset.sum_congr rfl fun i hi => by rw [h d hd i (Finset.mem_range.mp hi) 0 pd]
        _ = 0 := by rw [← Finset.mul_sum, shift, mul_zero]
    rw [y0, mul_zero]
