import Mathlib

private lemma squarefree_part_of_nat (n : ℕ) (hn : 0 < n) :
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ Squarefree m ∧ n = k ^ 2 * m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsf : Squarefree n
    · exact ⟨n, 1, hn, Nat.one_pos, hsf, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push_neg at hsf
      obtain ⟨p, hp, hdiv⟩ := hsf
      obtain ⟨q, hq⟩ := hdiv
      have hp2 : 1 < p * p := by
        have := hp.two_le
        nlinarith
      have hq_pos : 0 < q := by
        by_contra h0
        have : q = 0 := by omega
        subst this
        omega
      have hq_lt : q < n := by nlinarith
      obtain ⟨m, k, hm, hk, hmsf, hqe⟩ := ih q hq_lt hq_pos
      refine ⟨m, p * k, hm, Nat.mul_pos hp.pos hk, hmsf, ?_⟩
      calc n = p * p * q := hq
        _ = p * p * (k ^ 2 * m) := by rw [hqe]
        _ = (p * k) ^ 2 * m := by ring

private lemma sq_mod_eight (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  have hsq : x ^ 2 % 8 = ((x % 8) ^ 2) % 8 := by
    rw [sq, sq, Int.mul_emod]
  rw [hsq]
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private lemma sq_mod_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hsq : x ^ 2 % 4 = ((x % 4) ^ 2) % 4 := by
    rw [sq, sq, Int.mul_emod]
  rw [hsq]
  rcases h with h | h | h | h <;> rw [h] <;> decide

theorem Conjectures.CenterManuscripts.AckTunnellConclusion : (by
  classical
  exact let T := fun (n a b : ℕ) => {p : ℤ × ℤ × ℤ | p.1^2 + (a:ℤ)*p.2.1^2 + (b:ℤ)*p.2.2^2 = (n:ℤ)}.ncard; let C := fun n : ℕ => ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a^2 + b^2 = c^2 ∧ a*b = 2*n; (∀ n : ℕ, 0 < n → Squarefree n → (if Odd n then T n 2 8 = 2*T n 2 32 else T (n/2) 4 8 = 2*T (n/2) 4 32) → C n) → ∀ n : ℕ, n % 8 ∈ ({5,6,7} : Finset ℕ) → C n) := by
  classical
  intro T C hT n hn8
  have hn_pos : 0 < n := by
    have : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by simpa using hn8
    omega
  obtain ⟨m, k, hm_pos, hk_pos, hmsf, hnk⟩ := squarefree_part_of_nat n hn_pos
  have hn_cases : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by simpa using hn8
  have hk_odd : k % 2 = 1 := by
    by_contra h
    have hk2 : k % 2 = 0 := by omega
    have h4 : 4 ∣ k ^ 2 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
      exact ⟨j ^ 2, by ring⟩
    have h4n : 4 ∣ n := by
      rw [hnk]
      exact dvd_mul_of_dvd_left h4 m
    omega
  have hk2_mod8 : k ^ 2 % 8 = 1 := by
    have h : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by omega
    have hsq : k ^ 2 % 8 = ((k % 8) ^ 2) % 8 := by
      rw [sq, sq, Nat.mul_mod]
    rw [hsq]
    rcases h with h | h | h | h <;> rw [h] <;> decide
  have hm8 : m % 8 = n % 8 := by
    have h1 : n % 8 = (k ^ 2 % 8 * (m % 8)) % 8 := by
      rw [hnk, Nat.mul_mod]
    rw [hk2_mod8, one_mul, Nat.mod_mod] at h1
    exact h1.symm
  have hCm : ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (m : ℚ) := by
    apply hT m hm_pos hmsf
    split_ifs with hodd
    · have hm57 : m % 8 = 5 ∨ m % 8 = 7 := by
        obtain ⟨j, hj⟩ := hodd
        omega
      have hempty : ∀ b : ℕ, b % 8 = 0 →
          {p : ℤ × ℤ × ℤ | p.1 ^ 2 + (2 : ℤ) * p.2.1 ^ 2 + (b : ℤ) * p.2.2 ^ 2 = (m : ℤ)} = ∅ := by
        intro b hb
        ext ⟨x, y, z⟩
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro heq
        have hx := sq_mod_eight x
        have hy := sq_mod_eight y
        have hmod : (x ^ 2 + (2 : ℤ) * y ^ 2 + (b : ℤ) * z ^ 2) % 8 = (m : ℤ) % 8 := by
          rw [heq]
        have hb0 : (b : ℤ) % 8 = 0 := by exact_mod_cast hb
        have h1 : (x ^ 2 + 2 * y ^ 2 + (b : ℤ) * z ^ 2) % 8 =
            (x ^ 2 % 8 + 2 * (y ^ 2 % 8)) % 8 := by
          have := Int.add_emod (x ^ 2 + 2 * y ^ 2) ((b : ℤ) * z ^ 2) 8
          have hb2 : ((b : ℤ) * z ^ 2) % 8 = 0 := by
            rw [Int.mul_emod, hb0, zero_mul, Int.zero_emod]
          rw [this, hb2, add_zero, Int.emod_emod, Int.add_emod, Int.mul_emod (2 : ℤ)]
          simp
        rw [h1] at hmod
        have hm57' : (m : ℤ) % 8 = 5 ∨ (m : ℤ) % 8 = 7 := by exact_mod_cast hm57
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> omega
      have h8 := hempty 8 (by decide)
      have h32 := hempty 32 (by decide)
      dsimp only [T]
      simp only [Nat.cast_ofNat] at h8 h32 ⊢
      rw [h8, h32]
      simp
    · have hm6 : m % 8 = 6 := by
        have : m % 2 = 0 := by
          by_contra h
          exact hodd ⟨m / 2, by omega⟩
        omega
      have hm2_mod4 : (m / 2 : ℕ) % 4 = 3 := by omega
      have hempty : ∀ b : ℕ, b % 4 = 0 →
          {p : ℤ × ℤ × ℤ | p.1 ^ 2 + (4 : ℤ) * p.2.1 ^ 2 + (b : ℤ) * p.2.2 ^ 2 = ((m / 2 : ℕ) : ℤ)} = ∅ := by
        intro b hb
        ext ⟨x, y, z⟩
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro heq
        have hx := sq_mod_four x
        have hmod : (x ^ 2 + 4 * y ^ 2 + (b : ℤ) * z ^ 2) % 4 = ((m / 2 : ℕ) : ℤ) % 4 := by
          rw [heq]
        have hb0 : (b : ℤ) % 4 = 0 := by exact_mod_cast hb
        have h1 : (x ^ 2 + 4 * y ^ 2 + (b : ℤ) * z ^ 2) % 4 = x ^ 2 % 4 := by
          have hb2 : ((b : ℤ) * z ^ 2) % 4 = 0 := by
            rw [Int.mul_emod, hb0, zero_mul, Int.zero_emod]
          rw [Int.add_emod, hb2, add_zero, Int.emod_emod, Int.add_emod]
          simp
        rw [h1] at hmod
        have hm3' : ((m / 2 : ℕ) : ℤ) % 4 = 3 := by exact_mod_cast hm2_mod4
        rcases hx with hx | hx <;> omega
      have h8 := hempty 8 (by decide)
      have h32 := hempty 32 (by decide)
      dsimp only [T]
      simp only [Nat.cast_ofNat] at h8 h32 ⊢
      rw [h8, h32]
      simp
  obtain ⟨a, b, c, ha, hb, hc, hpyth, hab⟩ := hCm
  have hk_q : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk_pos
  refine ⟨(k : ℚ) * a, (k : ℚ) * b, (k : ℚ) * c,
    mul_pos hk_q ha, mul_pos hk_q hb, mul_pos hk_q hc, ?_, ?_⟩
  · calc ((k : ℚ) * a) ^ 2 + ((k : ℚ) * b) ^ 2
        = (k : ℚ) ^ 2 * (a ^ 2 + b ^ 2) := by ring
      _ = (k : ℚ) ^ 2 * c ^ 2 := by rw [hpyth]
      _ = ((k : ℚ) * c) ^ 2 := by ring
  · have hnk_q : (n : ℚ) = (k : ℚ) ^ 2 * (m : ℚ) := by exact_mod_cast hnk
    calc ((k : ℚ) * a) * ((k : ℚ) * b)
        = (k : ℚ) ^ 2 * (a * b) := by ring
      _ = (k : ℚ) ^ 2 * (2 * (m : ℚ)) := by rw [hab]
      _ = 2 * ((k : ℚ) ^ 2 * (m : ℚ)) := by ring
      _ = 2 * (n : ℚ) := by rw [← hnk_q]
