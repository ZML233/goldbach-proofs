import Mathlib

theorem Conjectures.Goldbach.Hpq18aNoiseThreshold : (by
  classical
  exact
    ∀ (N : ℕ) (M : ℚ) (b : ℕ → ℚ), 0 < N → 0 < M →
      let S := Finset.Icc 1 N
      (∀ k ∈ S, 0 ≤ b k) →
      let ok := fun (c : ℕ → ℚ) (e : ℚ) =>
        ∀ i ∈ S, |1 + ∑ k ∈ S, c k * Nat.choose i k| ≤ e
      let cost := fun (c : ℕ → ℚ) (e : ℚ) => M*e + ∑ k ∈ S, b k * |c k|
      let a := fun k : ℕ => (-1 : ℚ)^k
      ok a 0 ∧ ((∀ c e, ok c e → cost a 0 ≤ cost c e) ↔
        ((∑ k ∈ S, b k * ((2 : ℚ)^k - 1)) ≤ M))) := by
  classical
  intro N M b hN hM S hb ok cost a
  let B (u : ℕ → ℚ) (i : ℕ) : ℚ := ∑ j ∈ Finset.range (i+1), u j * Nat.choose i j
  let J (n : ℕ) := Finset.Icc 1 n
  have hJ (n : ℕ) : J n = (Finset.range (n+1)).erase 0 := by
    ext z
    simp only [J, Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  have alt (n : ℕ) : B a n = (if n = 0 then 1 else 0) := by
    have h := congrArg (fun z : ℤ => (z : ℚ)) (Int.alternating_sum_range_choose (n := n))
    simpa [B, a] using h
  have absA (n : ℕ) : |a n| = 1 := by simp [a, abs_pow]
  have sqA (n : ℕ) : a n * a n = 1 := by
    simp [a, ← mul_pow]
  have trunc (u : ℕ → ℚ) {i k : ℕ} (h : i ≤ k) :
      B u i = ∑ j ∈ Finset.range (k+1), u j * Nat.choose i j := by
    apply Finset.sum_subset
    · intro z hz
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hz; omega)
    · intro z _ hz
      have hh : i < z := by simp only [Finset.mem_range, not_lt] at hz; omega
      rw [Nat.choose_eq_zero_of_lt hh]
      simp
  have kernel (k s : ℕ) (hs : s ≤ k) :
      (∑ j ∈ Finset.range (k+1), a j * (Nat.choose k j : ℚ) * Nat.choose j s) =
        if k=s then a k else 0 := by
    have hlen : k+1 = s+(k-s+1) := by omega
    rw [hlen, Finset.sum_range_add]
    have hfirst : (∑ j ∈ Finset.range s, a j * (Nat.choose k j : ℚ) * Nat.choose j s) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
      simp
    rw [hfirst, zero_add]
    have hsecond : (∑ j ∈ Finset.range (k-s+1),
        a (s+j) * (Nat.choose k (s+j) : ℚ) * Nat.choose (s+j) s) =
          (a s * Nat.choose k s) * B a (k-s) := by
      unfold B
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hq : (Nat.choose k (s+j) : ℚ) * Nat.choose (s+j) s =
          (Nat.choose k s : ℚ) * Nat.choose (k-s) j := by
        exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
          (Nat.choose_mul (n := k) (s := s) (k := s+j) (Nat.le_add_right s j)))
      calc
        _ = (a s*a j) * ((Nat.choose k (s+j) : ℚ) * Nat.choose (s+j) s) := by
          rw [show a (s+j) = a s*a j by simp [a, pow_add]]
          ring
        _ = _ := by rw [hq]; ring
    rw [hsecond, alt]
    by_cases h : k=s
    · subst s
      simp
    · have hn : k-s ≠ 0 := by omega
      simp [h, hn]
  have recover (u : ℕ → ℚ) (k : ℕ) :
      (∑ j ∈ Finset.range (k+1), a j * (Nat.choose k j : ℚ) * B u j) = a k * u k := by
    calc
      _ = ∑ j ∈ Finset.range (k+1), ∑ s ∈ Finset.range (k+1),
          u s * (a j * (Nat.choose k j : ℚ) * Nat.choose j s) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [trunc u (by have := Finset.mem_range.mp hj; omega : j ≤ k), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = ∑ s ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
          u s * (a j * (Nat.choose k j : ℚ) * Nat.choose j s) := Finset.sum_comm
      _ = ∑ s ∈ Finset.range (k+1), if s=k then u k*a k else 0 := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [← Finset.mul_sum, kernel k s (by have := Finset.mem_range.mp hs; omega)]
        by_cases h : s=k
        · subst s
          simp
        · simp [h, Ne.symm h]
      _ = _ := by simp [mul_comm]
  let node (c : ℕ → ℚ) (i : ℕ) := 1 + ∑ k ∈ S, c k * Nat.choose i k
  let extC (c : ℕ → ℚ) (k : ℕ) := if k=0 then 1 else c k
  have eval (c : ℕ → ℚ) (i : ℕ) (hi : i ≤ N) : B (extC c) i = node c i := by
    rw [trunc _ hi]
    have h0 : 0 ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0]
    have hz : extC c 0 * (Nat.choose i 0 : ℚ) = 1 := by simp [extC]
    rw [hz, ← hJ]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have h1 := (Finset.mem_Icc.mp hj).1
    simp [extC, show j ≠ 0 by omega]
  have exactNode (i : ℕ) (hi : i ∈ S) : node a i = 0 := by
    obtain ⟨hi₁,hiN⟩ := Finset.mem_Icc.mp hi
    have hext : extC a = a := by
      funext j
      by_cases hj : j=0
      · simp [hj, extC, a]
      · simp [extC,hj]
    rw [← eval a i hiN, hext, alt]
    simp [show i ≠ 0 by omega]
  have allChoose (k : ℕ) :
      (∑ j ∈ J k, (Nat.choose k j : ℚ)) = (2 : ℚ)^k - 1 := by
    have h := congrArg (fun z : ℕ => (z : ℚ)) (Nat.sum_range_choose k)
    have h' : (∑ j ∈ Finset.range (k+1), (Nat.choose k j : ℚ)) = (2 : ℚ)^k := by
      simpa using h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < k+1))] at h'
    rw [← hJ] at h'
    simp at h'
    linarith only [h']
  have amplify (c : ℕ → ℚ) (e : ℚ) (hok : ok c e) (k : ℕ) (hk : k ∈ S) :
      |c k-a k| ≤ ((2 : ℚ)^k-1)*e := by
    obtain ⟨hk₁,hkN⟩ := Finset.mem_Icc.mp hk
    have hk₀ : k≠0 := by omega
    have hre := recover (extC c) k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < k+1)), ← hJ] at hre
    have hrow :
        (∑ j ∈ J k, a j * (Nat.choose k j : ℚ) * B (extC c) j) =
          ∑ j ∈ J k, a j * (Nat.choose k j : ℚ) * node c j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [eval c j ((Finset.mem_Icc.mp hj).2.trans hkN)]
    rw [hrow] at hre
    have hsum :
        (∑ j ∈ J k, a j * (Nat.choose k j : ℚ) * node c j) = a k*c k-1 := by
      have hre' : 1 + (∑ j ∈ J k, a j * (Nat.choose k j : ℚ) * node c j) = a k*c k := by
        simpa [B, extC, a, hk₀] using hre
      linarith only [hre']
    calc
      _ = |a k*(c k-a k)| := by rw [abs_mul,absA,one_mul]
      _ = |∑ j ∈ J k, a j * (Nat.choose k j : ℚ) * node c j| := by
        rw [hsum,mul_sub,sqA]
      _ ≤ ∑ j ∈ J k, |a j * (Nat.choose k j : ℚ) * node c j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ J k, (Nat.choose k j : ℚ)*e := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hj₁,hjk⟩ := Finset.mem_Icc.mp hj
        have hjS : j ∈ S := Finset.mem_Icc.mpr ⟨hj₁,hjk.trans hkN⟩
        have hh : |node c j| ≤ e := hok j hjS
        rw [abs_mul, abs_mul, absA, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul,allChoose]
  let Q : ℚ := ∑ k ∈ S, b k
  let W : ℚ := ∑ k ∈ S, b k*((2 : ℚ)^k-1)
  have base : cost a 0 = Q := by simp [cost,absA,Q]
  constructor
  · intro i hi
    change |node a i| ≤ 0
    rw [exactNode i hi,abs_zero]
  change (∀ c e, ok c e → cost a 0 ≤ cost c e) ↔ W ≤ M
  constructor
  · intro h
    let e : ℚ := ((2 : ℚ)^N)⁻¹
    have he : 0 < e := by dsimp [e]; positivity
    let cc (k : ℕ) := a k - e*(a k*(2 : ℚ)^k-a k)
    have hcc0 : cc 0 = 1 := by simp [cc,a]
    have extCC : extC cc = cc := by
      funext k
      by_cases h : k=0
      · simp [extC,h,hcc0]
      · simp [extC,h]
    have hScaled (i : ℕ) : B (fun k => a k*(2 : ℚ)^k) i = a i := by
      have hh := add_pow (-2 : ℚ) 1 i
      simp only [show (-2 : ℚ)+1 = -1 by norm_num, one_pow, mul_one] at hh
      rw [show a i = (-1 : ℚ)^i by rfl,hh]
      apply Finset.sum_congr rfl
      intro k _
      change (a k*(2 : ℚ)^k) * Nat.choose i k = _
      rw [show a k*(2 : ℚ)^k = (-2 : ℚ)^k by simp [a, ← mul_pow]]
    have hBcc (i : ℕ) : B cc i = B a i - e*(B (fun k => a k*(2 : ℚ)^k) i - B a i) := by
      simp only [B, cc, sub_mul, mul_assoc, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hok : ok cc e := by
      intro i hi
      obtain ⟨hi₁,hiN⟩ := Finset.mem_Icc.mp hi
      change |node cc i| ≤ e
      rw [← eval cc i hiN,extCC,hBcc,alt,hScaled]
      simp [show i ≠ 0 by omega, abs_mul, absA, abs_of_nonneg he.le]
    have absCC (k : ℕ) (hk : k ∈ S) : |cc k| = 1 - ((2 : ℚ)^k-1)*e := by
      have hkN := (Finset.mem_Icc.mp hk).2
      have hp : (2 : ℚ)^k ≤ (2 : ℚ)^N := pow_le_pow_right₀ (by norm_num) hkN
      have hpN : (2 : ℚ)^N ≠ 0 := by positivity
      have hh : ((2 : ℚ)^k-1)*e ≤ 1 := calc
        _ ≤ (2 : ℚ)^N * e := mul_le_mul_of_nonneg_right (by linarith only [hp]) he.le
        _ = _ := mul_inv_cancel₀ hpN
      rw [show cc k = a k * (1-((2 : ℚ)^k-1)*e) by simp only [cc]; ring,
        abs_mul, absA, one_mul, abs_of_nonneg (sub_nonneg.mpr hh)]
    have costCC : cost cc e = M*e + Q - W*e := by
      change M*e + (∑ k ∈ S, b k * |cc k|) = _
      have hh : (∑ k ∈ S, b k * |cc k|) =
          ∑ k ∈ S, (b k - (b k*((2 : ℚ)^k-1))*e) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [absCC k hk]
        ring
      rw [hh,Finset.sum_sub_distrib,← Finset.sum_mul]
      change M*e + (Q-W*e) = _
      ring
    have hh := h cc e hok
    rw [base,costCC] at hh
    by_contra! hbnd
    have := mul_pos (sub_pos.mpr hbnd) he
    nlinarith
  · intro h c e hoc
    have h1S : 1 ∈ S := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
    have he : 0 ≤ e := (abs_nonneg _).trans (hoc 1 h1S)
    have hweighted : Q ≤ (∑ k ∈ S, b k * |c k|) + W*e := by
      calc
        _ ≤ ∑ k ∈ S, b k * (|c k|+((2 : ℚ)^k-1)*e) := by
          apply Finset.sum_le_sum
          intro k hk
          have h0 : |a k| ≤ |c k|+|c k-a k| := by
            have hh := abs_sub (c k) (c k-a k)
            have hr : c k-(c k-a k) = a k := by ring
            rw [hr] at hh
            exact hh
          have hbound := amplify c e hoc k hk
          rw [absA] at h0
          calc
            b k = b k*1 := (mul_one _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h0,hbound]) (hb k hk)
        _ = _ := by
          simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, W]
    have hWe := mul_le_mul_of_nonneg_right h he
    rw [base]
    change Q ≤ M*e + ∑ k ∈ S, b k * |c k|
    linarith only [hweighted,hWe]
