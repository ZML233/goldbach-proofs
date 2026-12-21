import Mathlib

theorem Conjectures.Goldbach.RoughCentralTripleReflection : (by
  classical
  exact ∀ (N : ℕ) (d : ℕ → ℕ),
    (∀ n : ℕ, 2 ≤ n → n < N → d n ∣ n) →
    let A := (Finset.Ico 2 N).filter (fun n =>
      N < 3*n ∧ 3*n < 2*N ∧ N < n.minFac^5 ∧
      (N-n).Prime ∧ ArithmeticFunction.cardFactors n = 3 ∧
      Squarefree n ∧ (d n).Coprime N)
    let C := (Finset.range N).filter (fun p =>
      p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
      1 < N-p ∧ N < (N-p).minFac^5)
    A.card = (C.filter (fun p =>
      Squarefree (N-p) ∧ ArithmeticFunction.cardFactors (N-p) = 3)).card) := by
  classical
  intro N d hd A C
  apply Finset.card_bij' (fun n _ => N - n) (fun p _ => N - p)
  · intro n hn
    simp only [A, C, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
    obtain ⟨⟨h2, hlt⟩, h1, h3, h4, h5, h6, h7, h8⟩ := hn
    have e : N - (N - n) = n := by omega
    rw [e]
    exact ⟨⟨by omega, h5, by omega, by omega, by omega, h4⟩, h7, h6⟩
  · intro p hp
    simp only [A, C, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hp ⊢
    obtain ⟨⟨hlt, hpp, h1, h3, h4, h5⟩, h6, h7⟩ := hp
    have hp2 := hpp.two_le
    have e : N - (N - p) = p := by omega
    rw [e]
    refine ⟨⟨by omega, by omega⟩, by omega, by omega, h5, hpp, h7, h6, ?_⟩
    have hdn := hd (N - p) (by omega) (by omega)
    have hpc : Nat.Coprime p N := by
      rw [Nat.Prime.coprime_iff_not_dvd hpp]
      rintro ⟨k, hk⟩
      have hk3 : k < 3 := by
        by_contra hh
        push_neg at hh
        have := Nat.mul_le_mul_left p hh
        omega
      have hk1 : 1 < k := by
        by_contra hh
        push_neg at hh
        have := Nat.mul_le_mul_left p hh
        omega
      have hk2 : k = 2 := by omega
      subst hk2
      have hnp : N - p = p := by omega
      rw [hnp, ArithmeticFunction.cardFactors_apply_prime hpp] at h7
      omega
    have hc : Nat.Coprime (N - p) N := by
      have g1 : Nat.gcd (N - p) N ∣ N - p := Nat.gcd_dvd_left _ _
      have g2 : Nat.gcd (N - p) N ∣ N := Nat.gcd_dvd_right _ _
      have g3 : Nat.gcd (N - p) N ∣ p := by
        have := Nat.dvd_sub g2 g1
        rwa [e] at this
      have g4 := Nat.dvd_gcd g3 g2
      rw [hpc] at g4
      exact Nat.eq_one_of_dvd_one g4
    exact Nat.Coprime.coprime_dvd_left hdn hc
  · intro n hn
    simp only [A, Finset.mem_filter, Finset.mem_Ico] at hn
    omega
  · intro p hp
    simp only [C, Finset.mem_filter, Finset.mem_range] at hp
    omega
