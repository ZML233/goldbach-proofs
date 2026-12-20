import Mathlib.Tactic

theorem Conjectures.Goldbach.Hpz69mPlateau : (by
  classical
  exact
    ∀ J : ℕ, 0 < J →
      let c := fun i : ℕ => (Nat.choose (2*i) i : ℝ) / 4^i
      let b := fun i : ℕ => if i < J then c i else 0
      let a := fun k : ℕ => ∑ i ∈ Finset.range (k+1), b i * b (k-i)
      (∀ k < J, a k = 1) ∧ a J = 1-2*c J ∧ a (2*J-1) = 0 ∧
        ∀ k : ℕ, J-1 ≤ k → k < 2*J-1 → a (k+1) < a k) := by
  classical
  intro J hJ
  let c : ℕ → ℝ := fun i => (Nat.choose (2*i) i : ℝ) / 4^i
  let b : ℕ → ℝ := fun i => if i < J then c i else 0
  let a : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k+1), b i * b (k-i)
  change (∀ k < J, a k = 1) ∧ a J = 1 - 2*c J ∧ a (2*J-1) = 0 ∧
    ∀ k : ℕ, J-1 ≤ k → k < 2*J-1 → a (k+1) < a k
  have hc0 : c 0 = 1 := by
    dsimp only [c]
    norm_num
  have hc_pos : ∀ i : ℕ, 0 < c i := by
    intro i
    dsimp only [c]
    apply div_pos
    · exact_mod_cast Nat.choose_pos (by omega : i ≤ 2*i)
    · positivity
  have hc_rec : ∀ i : ℕ, 2 * ((i : ℝ) + 1) * c (i+1) = (2*(i:ℝ)+1) * c i := by
    intro i
    have h := Nat.succ_mul_centralBinom_succ i
    have h' : ((i+1 : ℕ) : ℝ) * (Nat.centralBinom (i+1) : ℝ) =
        2 * ((2*i+1 : ℕ) : ℝ) * (Nat.centralBinom i : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    have hc_eq : ∀ j : ℕ, c j = (Nat.centralBinom j : ℝ) / 4^j := by
      intro j
      rfl
    rw [hc_eq (i+1), hc_eq i]
    have hpow : (4:ℝ)^(i+1) = 4 * 4^i := by rw [pow_succ]; ring
    rw [hpow]
    field_simp [pow_ne_zero]
    nlinarith [h']
  have hc_lt : ∀ i : ℕ, c (i+1) < c i := by
    intro i
    have hrec := hc_rec i
    have hpos := hc_pos i
    have hCpos : (0 : ℝ) < 2 * ((i:ℝ)+1) := by positivity
    have hdiv : c (i+1) = ((2*(i:ℝ)+1) / (2*((i:ℝ)+1))) * c i := by
      have hCne : 2 * ((i:ℝ)+1) ≠ 0 := by positivity
      field_simp [hCne]
      linarith [hrec]
    rw [hdiv]
    have hratio : (2*(i:ℝ)+1)/(2*((i:ℝ)+1)) < 1 := by
      rw [div_lt_one hCpos]
      linarith
    calc
      ((2*(i:ℝ)+1)/(2*((i:ℝ)+1))) * c i < 1 * c i :=
        mul_lt_mul_of_pos_right hratio hpos
      _ = c i := by ring
  let S : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k+1), c i * c (k-i)
  have hS0 : S 0 = 1 := by
    dsimp only [S]
    norm_num [hc0]
  have hS_symm : ∀ k : ℕ, (k:ℝ) * S k =
      2 * ∑ i ∈ Finset.range (k+1), (i:ℝ) * c i * c (k-i) := by
    intro k
    dsimp only [S]
    conv_lhs => rw [Finset.mul_sum]
    have hsplit : (∑ i ∈ Finset.range (k+1), (k:ℝ) * (c i * c (k-i))) =
        ∑ i ∈ Finset.range (k+1),
          ((i:ℝ) * c i * c (k-i) + ((k:ℝ) - (i:ℝ)) * c i * c (k-i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hk : (k:ℝ) = (i:ℝ) + ((k-i : ℕ):ℝ) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hik]
      rw [hk]
      ring
    have hrefl : (∑ i ∈ Finset.range (k+1), ((k:ℝ) - (i:ℝ)) * c i * c (k-i)) =
        ∑ i ∈ Finset.range (k+1), (i:ℝ) * c i * c (k-i) := by
      let f : ℕ → ℝ := fun i => ((k:ℝ) - (i:ℝ)) * c i * c (k-i)
      have h := Finset.sum_range_reflect f (k+1)
      have hleft : (∑ j ∈ Finset.range (k+1), f (k+1-1-j)) =
          ∑ j ∈ Finset.range (k+1), (j:ℝ) * c j * c (k-j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : k + 1 - 1 - j = k - j := by omega
        have h2 : k - (k - j) = j := by omega
        have h3 : (k:ℝ) - ((k-j : ℕ):ℝ) = (j:ℝ) := by
          rw [Nat.cast_sub hjk]
          ring
        dsimp only [f]
        rw [h1, h2, h3]
        ring
      calc
        (∑ i ∈ Finset.range (k+1), f i) = ∑ j ∈ Finset.range (k+1), f (k+1-1-j) := h.symm
        _ = ∑ j ∈ Finset.range (k+1), (j:ℝ) * c j * c (k-j) := hleft
    rw [hsplit, Finset.sum_add_distrib, hrefl]
    ring
  have hS_step : ∀ m : ℕ, ((m:ℝ)+1) * S (m+1) = ((m:ℝ)+1) * S m := by
    intro m
    have hsym := hS_symm (m+1)
    push_cast at hsym ⊢
    rw [hsym]
    have hsum0 : (∑ i ∈ Finset.range (m+2), (i:ℝ) * c i * c (m+1-i)) =
        ∑ i ∈ Finset.range (m+1), ((i:ℝ)+1) * c (i+1) * c (m-i) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : m + 1 - (i+1) = m - i := by omega
      rw [hsub]
      push_cast
      ring
    rw [hsum0]
    have hsum1 : (2 : ℝ) * (∑ i ∈ Finset.range (m+1),
        ((i:ℝ)+1) * c (i+1) * c (m-i)) =
        ∑ i ∈ Finset.range (m+1), (2*(i:ℝ)+1) * c i * c (m-i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hrec := hc_rec i
      calc
        2 * (((i:ℝ)+1) * c (i+1) * c (m-i))
            = (2 * ((i:ℝ)+1) * c (i+1)) * c (m-i) := by ring
        _ = ((2*(i:ℝ)+1) * c i) * c (m-i) := by rw [hrec]
        _ = (2*(i:ℝ)+1) * c i * c (m-i) := by ring
    rw [hsum1]
    have hsum2 : (∑ i ∈ Finset.range (m+1), (2*(i:ℝ)+1) * c i * c (m-i)) =
        2 * (∑ i ∈ Finset.range (m+1), (i:ℝ) * c i * c (m-i)) + S m := by
      have hsplit : (∑ i ∈ Finset.range (m+1), (2*(i:ℝ)+1) * c i * c (m-i)) =
          ∑ i ∈ Finset.range (m+1),
            (2 * ((i:ℝ) * c i * c (m-i)) + c i * c (m-i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [hsplit, Finset.sum_add_distrib]
      have htwo : (∑ i ∈ Finset.range (m+1), 2 * ((i:ℝ) * c i * c (m-i))) =
          2 * (∑ i ∈ Finset.range (m+1), (i:ℝ) * c i * c (m-i)) := by
        rw [Finset.mul_sum]
      rw [htwo]
    rw [hsum2]
    have hs := hS_symm m
    rw [← hs]
    ring
  have hconv : ∀ k : ℕ, S k = 1 := by
    intro k
    induction k with
    | zero => exact hS0
    | succ k ih =>
        have hstep := hS_step k
        have hk : ((k:ℝ)+1) ≠ 0 := by positivity
        have hs : S (k+1) = S k := mul_left_cancel₀ hk hstep
        rw [hs, ih]
  have hS_succ : ∀ m : ℕ, S (m+1) =
      (∑ i ∈ Finset.range m, c (i+1) * c (m-i)) + 2*c (m+1) := by
    intro m
    dsimp only [S]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hsub1 : m + 1 - (m + 1) = 0 := by omega
    have hsub2 : m + 1 - 0 = m + 1 := by omega
    rw [hsub1, hsub2, hc0, mul_one, one_mul]
    have hsum_eq : (∑ x ∈ Finset.range m,
        c (x+1) * c (m + 1 - (x+1))) =
        ∑ x ∈ Finset.range m, c (x+1) * c (m-x) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hsub : m + 1 - (x + 1) = m - x := by omega
      rw [hsub]
    rw [hsum_eq]
    ring
  have ha_lt : ∀ k : ℕ, k < J → a k = 1 := by
    intro k hk
    have hsum : (∑ i ∈ Finset.range (k+1), b i * b (k-i)) =
        ∑ i ∈ Finset.range (k+1), c i * c (k-i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hiJ : i < J := lt_of_le_of_lt hik hk
      have hkij : k - i < J := lt_of_le_of_lt (Nat.sub_le k i) hk
      have hbi : b i = c i := by
        dsimp only [b]
        simp [hiJ]
      have hbki : b (k-i) = c (k-i) := by
        dsimp only [b]
        simp [hkij]
      rw [hbi, hbki]
    have ha : a k = S k := by
      dsimp only [a, S]
      exact hsum
    rw [ha, hconv k]
  have hbJ : b J = 0 := by
    dsimp only [b]
    simp
  have ha_mid : a J = ∑ i ∈ Finset.range (J-1), c (i+1) * c (J-1-i) := by
    dsimp only [a]
    rw [Finset.sum_range_succ', Nat.sub_zero, hbJ, mul_zero, add_zero]
    have hJeq : J = (J-1)+1 := by omega
    conv_lhs => rw [hJeq]
    rw [Finset.sum_range_succ]
    have hlast : b ((J-1)+1) * b ((J-1)+1 - ((J-1)+1)) = 0 := by
      have h1 : (J-1)+1 = J := by omega
      simp [h1, hbJ]
    rw [hlast, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_lt : i < J-1 := Finset.mem_range.mp hi
    have hsub : J - 1 + 1 - (i + 1) = J - 1 - i := by omega
    rw [hsub]
    have hiJ : i+1 < J := by omega
    have hkij : J - 1 - i < J := by omega
    have hbi : b (i+1) = c (i+1) := by
      dsimp only [b]
      simp [hiJ]
    have hbki : b (J-1-i) = c (J-1-i) := by
      dsimp only [b]
      simp [hkij]
    rw [hbi, hbki]
  have haJ : a J = 1 - 2*c J := by
    have hSJ : S J = (∑ i ∈ Finset.range (J-1), c (i+1) * c (J-1-i)) + 2*c J := by
      have hJeq : (J-1)+1 = J := by omega
      simpa only [hJeq] using hS_succ (J-1)
    have hSval : (1 : ℝ) = (∑ i ∈ Finset.range (J-1), c (i+1) * c (J-1-i)) + 2*c J := by
      rw [← hconv J]
      exact hSJ
    rw [ha_mid]
    linarith
  have ha_last : a (2*J-1) = 0 := by
    dsimp only [a]
    apply Finset.sum_eq_zero
    intro i hi
    have hile : i ≤ 2*J-1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hiJ : i < J
    · have hnot : ¬ (2*J-1-i < J) := by omega
      have hbzero : b (2*J-1-i) = 0 := by
        dsimp only [b]
        simp [hnot]
      simp [hbzero]
    · have hbzero : b i = 0 := by
        dsimp only [b]
        simp [hiJ]
      simp [hbzero]
  have ha_formula : ∀ m : ℕ, m ≤ J →
      a (2*J-1-m) = ∑ r ∈ Finset.range m, c (J-1-r) * c (J-m+r) := by
    intro m hm
    have hup : (2*J-1-m)+1 = 2*J-m := by omega
    have hsplit : 2*J-m = (J-m) + (m + (J-m)) := by omega
    dsimp only [a]
    rw [hup]
    conv_lhs =>
      rw [hsplit]
      rw [Finset.sum_range_add]
      rw [Finset.sum_range_add]
    have hA : (∑ x ∈ Finset.range (J-m), b x * b (2*J-1-m-x)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hxlt : x < J-m := Finset.mem_range.mp hx
      have hnot : ¬ (2*J-1-m-x < J) := by omega
      have hbz : b (2*J-1-m-x) = 0 := by
        dsimp only [b]
        simp [hnot]
      simp [hbz]
    have hB : (∑ x ∈ Finset.range m,
        b ((J-m)+x) * b (2*J-1-m-((J-m)+x))) =
        ∑ r ∈ Finset.range m, c (J-1-r) * c (J-m+r) := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrlt : r < m := Finset.mem_range.mp hr
      have hidx1 : (J-m)+r < J := by omega
      have hidx2 : 2*J-1-m-((J-m)+r) = J-1-r := by omega
      have hidx2lt : J-1-r < J := by omega
      have hb1 : b ((J-m)+r) = c ((J-m)+r) := by
        dsimp only [b]
        simp [hidx1]
      have hb2 : b (2*J-1-m-((J-m)+r)) = c (J-1-r) := by
        rw [hidx2]
        dsimp only [b]
        simp [hidx2lt]
      rw [hb1, hb2]
      ring
    have hC : (∑ x ∈ Finset.range (J-m),
        b ((J-m)+(m+x)) * b (2*J-1-m-((J-m)+(m+x)))) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hnot : ¬ ((J-m)+(m+x) < J) := by omega
      have hbz : b ((J-m)+(m+x)) = 0 := by
        dsimp only [b]
        simp [hnot]
      simp [hbz]
    rw [hA, hB, hC, zero_add, add_zero]
  let A : ℕ → ℝ := fun m => ∑ r ∈ Finset.range m, c (J-1-r) * c (J-m+r)
  have ha_formula' : ∀ m : ℕ, m ≤ J → a (2*J-1-m) = A m := by
    intro m hm
    dsimp only [A]
    exact ha_formula m hm
  have hA_lt : ∀ m : ℕ, 1 ≤ m → m ≤ J → A (m-1) < A m := by
    intro m hm1 hmJ
    let S1 : ℝ := ∑ r ∈ Finset.range (m-1), c (J-1-r) * c (J-m+r)
    have hA_split : A m = S1 + c (J-m) * c (J-1) := by
      dsimp only [A, S1]
      have hrange : Finset.range m = Finset.range ((m-1)+1) := by
        congr 1
        omega
      rw [hrange, Finset.sum_range_succ]
      have h1 : J-1-(m-1) = J-m := by omega
      have h2 : J-m+(m-1) = J-1 := by omega
      rw [h1, h2]
    have hA_le : A (m-1) ≤ S1 := by
      dsimp only [A, S1]
      apply Finset.sum_le_sum
      intro r hr
      have hrlt : r < m-1 := Finset.mem_range.mp hr
      have hpos : 0 < c (J-1-r) := hc_pos (J-1-r)
      have hlt : c (J-m+r+1) < c (J-m+r) := hc_lt (J-m+r)
      have hsub : J-(m-1)+r = J-m+r+1 := by omega
      rw [hsub]
      exact mul_le_mul_of_nonneg_left hlt.le (le_of_lt hpos)
    have hlast_pos : 0 < c (J-m) * c (J-1) := by
      exact mul_pos (hc_pos (J-m)) (hc_pos (J-1))
    calc
      A (m-1) ≤ S1 := hA_le
      _ < S1 + c (J-m) * c (J-1) := by linarith
      _ = A m := by rw [hA_split]
  have hdown : ∀ k : ℕ, J-1 ≤ k → k < 2*J-1 → a (k+1) < a k := by
    intro k hk1 hk2
    let m : ℕ := 2*J-1-k
    have hm1 : 1 ≤ m := by dsimp only [m]; omega
    have hmJ : m ≤ J := by dsimp only [m]; omega
    have hk_eq : k = 2*J-1 - m := by dsimp only [m]; omega
    have hk1_eq : k+1 = 2*J-1 - (m-1) := by dsimp only [m]; omega
    have hak : a k = A m := by
      rw [hk_eq]
      exact ha_formula' m hmJ
    have hak1 : a (k+1) = A (m-1) := by
      rw [hk1_eq]
      exact ha_formula' (m-1) (by omega)
    rw [hak1, hak]
    exact hA_lt m hm1 hmJ
  exact ⟨ha_lt, haJ, ha_last, hdown⟩
