import Mathlib

theorem Conjectures.Bsd.ClosureSupRcClicks : (
by classical exact ∀ {I K : Type*} [Field K] [NumberField K] [Fintype I] {x : K} (a : IsIntegral ℤ x) (ne : x ≠ 0) {r : ℕ} (dyad : ∃ b : ℕ, r = 2 ^ b) (j : ℕ) {k : ℕ} (h : Module.finrank ℚ K * Real.log (max 1 (⨆ σ : K →+* ℂ, ‖σ x‖)) ≤ k * Real.log r), ∃ y z : K, IsIntegral ℤ y ∧ IsIntegral ℤ z ∧ (r : K) ^ k = x * y + (r : K) ^ j * z
) := by
  intro I K _ _ _ x a ne r dyad j k h
  classical
  obtain ⟨b, rfl⟩ := dyad
  set t : NumberField.RingOfIntegers K := ⟨x, a⟩ with ht
  have htx : (algebraMap (NumberField.RingOfIntegers K) K t) = x := rfl
  have ht0 : t ≠ 0 := by
    intro h0
    apply ne
    rw [← htx, h0, map_zero]
  set n : ℕ := Ideal.absNorm (Ideal.span ({t} : Set (NumberField.RingOfIntegers K))) with hn
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1
    (Ideal.absNorm_mem (Ideal.span ({t} : Set (NumberField.RingOfIntegers K))))
  have hnK : (n : K) = x * (algebraMap (NumberField.RingOfIntegers K) K u) := by
    have h1 := congrArg (algebraMap (NumberField.RingOfIntegers K) K) hu
    rw [map_mul, map_natCast, htx] at h1
    rw [← h1]
    ring
  have hu_int : IsIntegral ℤ (algebraMap (NumberField.RingOfIntegers K) K u) :=
    NumberField.RingOfIntegers.isIntegral_coe u
  have hn0 : n ≠ 0 := by
    rw [hn, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact ht0
  -- the norm bound n ≤ r^k
  have hnR : (n : ℝ) = ‖Algebra.norm ℚ x‖ := by
    have hc := Algebra.coe_norm_int t
    have htx' : ((t : K)) = x := rfl
    rw [htx'] at hc
    rw [hn, Ideal.absNorm_span_singleton, ← hc, ← Rat.norm_cast_real, Real.norm_eq_abs,
      Nat.cast_natAbs]
    simp [Int.cast_abs]
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨σ0, -, hσ0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun φ : K →+* ℂ => ‖φ x‖₊)
  have hhouse : NumberField.house x = ‖σ0 x‖ := by
    rw [NumberField.house_eq_sup', hσ0]
    rfl
  set M := max 1 (⨆ σ : K →+* ℂ, ‖σ x‖) with hM
  have hHM : NumberField.house x ≤ M := by
    rw [hhouse]
    exact (le_ciSup (Finite.bddAbove_range (fun σ : K →+* ℂ => ‖σ x‖)) σ0).trans (le_max_right _ _)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hnorm : ‖Algebra.norm ℚ x‖ ≤ NumberField.house x ^ Module.finrank ℚ K := by
    have h2 := NumberField.norm_norm_le_norm_mul_house_pow x σ0
    have h3 := NumberField.norm_embedding_le_house x σ0
    have h4 : ‖σ0 x‖ * NumberField.house x ^ (Module.finrank ℚ K - 1) ≤
        NumberField.house x * NumberField.house x ^ (Module.finrank ℚ K - 1) :=
      mul_le_mul_of_nonneg_right h3 (pow_nonneg (NumberField.house_nonneg x) _)
    have h5 : NumberField.house x * NumberField.house x ^ (Module.finrank ℚ K - 1) =
        NumberField.house x ^ Module.finrank ℚ K := by
      rw [← pow_succ']
      congr 1
      omega
    linarith
  have hMpow : M ^ Module.finrank ℚ K ≤ (((2 ^ b : ℕ) : ℝ)) ^ k := by
    have hpos1 : 0 < M ^ Module.finrank ℚ K := pow_pos (by linarith) _
    have hpos2 : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) ^ k := pow_pos (by positivity) _
    rw [← Real.log_le_log_iff hpos1 hpos2, Real.log_pow, Real.log_pow]
    exact h
  have hnle : (n : ℝ) ≤ (((2 ^ b) ^ k : ℕ) : ℝ) := by
    rw [hnR]
    push_cast
    have h6 := pow_le_pow_left₀ (NumberField.house_nonneg x) hHM (Module.finrank ℚ K)
    push_cast at hMpow
    linarith
  have hnle' : n ≤ (2 ^ b) ^ k := by exact_mod_cast hnle
  -- the gcd divides r^k
  set m : ℕ := (2 ^ b) ^ j with hm
  set g : ℕ := Nat.gcd n m with hg
  have hgdvd : g ∣ (2 ^ b) ^ k := by
    have hgm : g ∣ 2 ^ (b * j) := by
      rw [pow_mul] at *
      exact Nat.gcd_dvd_right n m
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hgm
    have hgn : g ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.gcd_dvd_left n m)
    have hik : 2 ^ i ≤ 2 ^ (b * k) := by
      rw [← hi, pow_mul]
      exact hgn.trans hnle'
    have hik' : i ≤ b * k := (Nat.pow_le_pow_iff_right (by norm_num)).1 hik
    rw [hi, ← pow_mul]
    exact pow_dvd_pow 2 hik'
  obtain ⟨v, hv⟩ := hgdvd
  have hbez : (g : ℤ) = (n : ℤ) * Nat.gcdA n m + (m : ℤ) * Nat.gcdB n m := Nat.gcd_eq_gcd_ab n m
  have hint : ∀ z : ℤ, IsIntegral ℤ (z : K) := fun z => by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K z))
  refine ⟨(algebraMap (NumberField.RingOfIntegers K) K u) * ((Nat.gcdA n m : ℤ) : K) * ((v : ℤ) : K),
    ((Nat.gcdB n m : ℤ) : K) * ((v : ℤ) : K), ?_, ?_, ?_⟩
  · exact (hu_int.mul (hint _)).mul (hint _)
  · exact (hint _).mul (hint _)
  · have hgK : ((g : ℤ) : K) = ((n : ℤ) : K) * ((Nat.gcdA n m : ℤ) : K) +
        ((m : ℤ) : K) * ((Nat.gcdB n m : ℤ) : K) := by
      rw [hbez]
      push_cast
      ring
    have hrk : ((2 ^ b : ℕ) : K) ^ k = ((g : ℤ) : K) * ((v : ℤ) : K) := by
      have h7 : (((2 ^ b) ^ k : ℕ) : K) = ((g * v : ℕ) : K) := by rw [hv]
      push_cast at h7 ⊢
      exact h7
    have hmK : ((m : ℤ) : K) = ((2 ^ b : ℕ) : K) ^ j := by
      rw [hm]
      push_cast
      ring
    rw [hrk, hgK, hmK]
    have hnK' : ((n : ℤ) : K) = x * (algebraMap (NumberField.RingOfIntegers K) K u) := by
      push_cast
      exact hnK
    rw [hnK']
    ring
