import Mathlib

theorem Conjectures.CenterManuscripts.SmithConcreteExamples : (by
  classical
  exact let S := fun n : ℕ => (Nat.digits 10 n).sum; let H := fun n : ℕ => 1<n ∧ ¬n.Prime ∧ (n.primeFactorsList.map S).sum=S n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n; H 6864400 ∧ IsSquare (6864400 : ℕ) ∧ H 27542700 ∧ ¬ IsSquare (27542700 : ℕ)) := by
  have h1 : Nat.primeFactorsList 6864400 = [2,2,2,2,5,5,131,131] := by norm_num
  have h2 : Nat.primeFactorsList 27542700 = [2,2,3,3,3,5,5,101,101] := by norm_num
  have d1 : Nat.digits 10 6864400 = [0,0,4,4,6,8,6] := by decide
  have d2 : Nat.digits 10 27542700 = [0,0,7,2,4,5,7,2] := by decide
  dsimp only
  refine ⟨⟨by norm_num, ?_, ?_, ?_⟩, ⟨2620, by norm_num⟩, ⟨by norm_num, ?_, ?_, ?_⟩, ?_⟩
  · intro hp
    have h2d : (2:ℕ) ∣ 6864400 := by norm_num
    rcases (Nat.dvd_prime hp).mp h2d with h1' | h1'
    · omega
    · omega
  · rw [h1]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, d1]; norm_num
  · intro p hp hpd
    have hm : p ∈ Nat.primeFactorsList 6864400 := (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hp, hpd⟩
    rw [h1] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro hp
    have h2d : (2:ℕ) ∣ 27542700 := by norm_num
    rcases (Nat.dvd_prime hp).mp h2d with h1' | h1'
    · omega
    · omega
  · rw [h2]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, d2]; norm_num
  · intro p hp hpd
    have hm : p ∈ Nat.primeFactorsList 27542700 := (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hp, hpd⟩
    rw [h2] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rintro ⟨r, hr⟩
    by_cases hr0 : r ≤ 5248
    · nlinarith [hr]
    · nlinarith [hr]
