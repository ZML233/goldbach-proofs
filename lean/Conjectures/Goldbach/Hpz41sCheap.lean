import Mathlib

theorem Conjectures.Goldbach.Hpz41sCheap : (by
  classical
  exact
    ∀ (I : Finset ℕ) (X D : ℕ → ℕ) (b : ℕ),
      (∀ i ∈ I, X i ≤ D i) →
      let n := I.card
      let M := ∑ i ∈ I, X i
      let Q := ∑ i ∈ I, (X i)^2
      let V := n*Q-M^2
      n*b < M →
      (I.filter (fun i => D i ≤ b)).card * (V + (M-n*b)^2) ≤ n*V) := by
  classical
  intro I X D b hXD
  let n : ℕ := I.card
  let M : ℕ := ∑ i ∈ I, X i
  let Q : ℕ := ∑ i ∈ I, (X i)^2
  let V : ℕ := n*Q - M^2
  change n*b < M →
    (I.filter (fun i => D i ≤ b)).card * (V + (M-n*b)^2) ≤ n*V
  intro hMb
  let C : Finset ℕ := I.filter (fun i => D i ≤ b)
  let R : Finset ℕ := I.filter (fun i => ¬ D i ≤ b)
  let y : ℕ → ℤ := fun i => (X i : ℤ) - (b : ℤ)
  let A : ℤ := ∑ i ∈ I, (y i)^2
  let S : ℤ := (M : ℤ) - (n : ℤ)*(b : ℤ)
  have hMcast : (M : ℤ) = ∑ i ∈ I, (X i : ℤ) := by
    dsimp only [M]
    push_cast
    rfl
  have hQcast : (Q : ℤ) = ∑ i ∈ I, (X i : ℤ)^2 := by
    dsimp only [Q]
    push_cast
    rfl
  have hncast : (n : ℤ) = (I.card : ℤ) := rfl
  have hCS := sq_sum_le_card_mul_sum_sq (s := I) (f := fun i => (X i : ℤ))
  have hCS' : (M : ℤ)^2 ≤ (n : ℤ)*(Q : ℤ) := by
    simpa only [hMcast, hQcast, hncast] using hCS
  have hle_nat : M^2 ≤ n*Q := by exact_mod_cast hCS'
  have hVcast : (V : ℤ) = (n : ℤ)*(Q : ℤ) - (M : ℤ)^2 := by
    dsimp only [V]
    rw [Nat.cast_sub hle_nat]
    push_cast
    ring
  have hAexp : A = (Q : ℤ) - 2*(b : ℤ)*(M : ℤ) + (n : ℤ)*(b : ℤ)^2 := by
    dsimp only [A, y]
    calc
      (∑ i ∈ I, ((X i : ℤ) - (b : ℤ))^2) =
          ∑ i ∈ I, ((X i : ℤ)^2 - 2*(b : ℤ)*(X i : ℤ) + (b : ℤ)^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (Q : ℤ) - 2*(b : ℤ)*(M : ℤ) + (n : ℤ)*(b : ℤ)^2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        rw [hQcast, hMcast, hncast]
  have hAeq : (n : ℤ)*A = (V : ℤ) + S^2 := by
    rw [hVcast, hAexp]
    dsimp only [S]
    ring
  have hScast : S = ((M - n*b : ℕ) : ℤ) := by
    dsimp only [S]
    rw [Nat.cast_sub (le_of_lt hMb)]
    push_cast
    ring
  have hSpos : 0 < S := by
    have hpos_nat : 0 < M - n*b := Nat.sub_pos_of_lt hMb
    have hpos_int : (0 : ℤ) < ((M - n*b : ℕ) : ℤ) := by exact_mod_cast hpos_nat
    rw [hScast]
    exact hpos_int
  have hnpos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    have hI0 : I = ∅ := Finset.card_eq_zero.mp (by dsimp only [n] at hn0; exact hn0)
    have hM0 : M = 0 := by dsimp only [M]; rw [hI0]; simp
    omega
  have hnposz : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hnpos
  have hsumI_y : (∑ i ∈ I, y i) = S := by
    dsimp only [y, S]
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ i ∈ I, (X i : ℤ)) = (M : ℤ) := hMcast.symm
    have h2 : (∑ i ∈ I, (b : ℤ)) = (n : ℤ)*(b : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2]
  have hCsum_nonpos : (∑ i ∈ C, y i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
    have hiD : D i ≤ b := (Finset.mem_filter.mp hi).2
    have hiX : X i ≤ b := (hXD i hiI).trans hiD
    have hcast : (X i : ℤ) ≤ (b : ℤ) := by exact_mod_cast hiX
    dsimp only [y]
    omega
  have hsplit_card : n = C.card + R.card := by
    have h := Finset.card_filter_add_card_filter_not (s := I) (p := fun i => D i ≤ b)
    dsimp only [n, C, R]
    omega
  have hRcard : (R.card : ℤ) = (n : ℤ) - (C.card : ℤ) := by
    have hcast : (n : ℤ) = (C.card : ℤ) + (R.card : ℤ) := by exact_mod_cast hsplit_card
    omega
  have hC_R_union : C ∪ R = I := by
    ext i
    simp only [Finset.mem_union, C, R, Finset.mem_filter]
    by_cases h : D i ≤ b <;> simp [h]
  have hdisjCR : Disjoint C R := by
    rw [Finset.disjoint_left]
    intro i hC hR
    have hC2 := (Finset.mem_filter.mp hC).2
    have hR2 := (Finset.mem_filter.mp hR).2
    omega
  have hTR_sum : (∑ i ∈ C, y i) + (∑ i ∈ R, y i) = S := by
    rw [← Finset.sum_union hdisjCR, hC_R_union]
    exact hsumI_y
  let T : ℤ := ∑ i ∈ R, y i
  have hTgeS : S ≤ T := by
    dsimp only [T]
    omega
  have hARle : (∑ i ∈ R, (y i)^2) ≤ A := by
    dsimp only [R, A]
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : ¬ D i ≤ b
    · simp [h]
    · simp [h]
      exact sq_nonneg (y i)
  have hCS_R := sq_sum_le_card_mul_sum_sq (s := R) (f := y)
  have hT2 : T^2 ≤ (R.card : ℤ) * (∑ i ∈ R, (y i)^2) := by
    simpa only [T] using hCS_R
  have hmulAR : (R.card : ℤ) * (∑ i ∈ R, (y i)^2) ≤ (R.card : ℤ) * A := by
    apply mul_le_mul_of_nonneg_left hARle
    positivity
  have hS2_le_T2 : S^2 ≤ T^2 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hTgeS) (add_nonneg (le_of_lt hSpos) (le_of_lt (hSpos.trans_le hTgeS)))
    nlinarith
  have hbound : S^2 ≤ ((n : ℤ) - (C.card : ℤ))*A := by
    rw [← hRcard]
    exact hS2_le_T2.trans (hT2.trans hmulAR)
  have hresult_int : (C.card : ℤ)*((V : ℤ) + S^2) ≤ (n : ℤ)*(V : ℤ) := by
    have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt hnposz)
    nlinarith [hAeq, hmul, hnposz]
  have hgoal_int : ((C.card * (V + (M - n*b)^2) : ℕ) : ℤ) ≤ ((n*V : ℕ) : ℤ) := by
    push_cast
    rw [← hScast]
    exact hresult_int
  exact_mod_cast hgoal_int

