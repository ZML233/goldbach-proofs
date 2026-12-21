import Mathlib

theorem Conjectures.Goldbach.RoughPowerBinDeficit : (by
  classical
  exact ∀ (b k z : ℕ) (U : ℝ) (i : Fin k → ℕ) (p : Fin k → ℝ),
    1 ≤ b → 1 ≤ k → 1 ≤ z → 1 < U →
    (∀ j, z ≤ i j ∧ U ^ (i j) ≤ p j ∧ p j < U ^ (i j + 1)) →
    U ^ (b - 1) ≤ (∏ j, p j) → (∏ j, p j) < U ^ b →
    let s := ∑ j, i j
    k * z < b ∧ s < b ∧ b ≤ s + k ∧
      (∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧ s + d = b) ∧
      (∀ (j : Fin k) (a t : ℕ), 1 ≤ t → a * t = b →
        (p j ^ t < U ^ b ↔ i j < a))) := by
  classical
  intro b k z U i p hb hk hz hU h hlo hhi
  intro s
  have hU0 : (0 : ℝ) < U := by linarith
  have hU1 : (1 : ℝ) ≤ U := le_of_lt hU
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hpos : ∀ j, 0 < p j := fun j => lt_of_lt_of_le (pow_pos hU0 _) (h j).2.1
  have h1 : U ^ s ≤ ∏ j, p j := by
    have e : U ^ s = ∏ j, U ^ (i j) := (Finset.prod_pow_eq_pow_sum Finset.univ i U).symm
    rw [e]
    exact Finset.prod_le_prod₀ (fun j _ => le_of_lt (pow_pos hU0 _)) (fun j _ => (h j).2.1)
  have h2 : (∏ j, p j) < U ^ (s + k) := by
    have e : U ^ (s + k) = ∏ j, U ^ (i j + 1) := by
      rw [Finset.prod_pow_eq_pow_sum Finset.univ (fun j => i j + 1) U]
      congr 1
      rw [Finset.sum_add_distrib]
      simp [s]
    rw [e]
    exact Finset.prod_lt_prod_of_nonempty₀ (fun j _ => hpos j) (fun j _ => (h j).2.2) hne
  have hsb : s < b := (pow_lt_pow_iff_right₀ hU).1 (lt_of_le_of_lt h1 hhi)
  have hbs' : b - 1 < s + k := (pow_lt_pow_iff_right₀ hU).1 (lt_of_le_of_lt hlo h2)
  have hbs : b ≤ s + k := by omega
  have hkz : k * z ≤ s := by
    have e : k * z = ∑ _j : Fin k, z := by simp
    rw [e]
    exact Finset.sum_le_sum (fun j _ => (h j).1)
  refine ⟨by omega, hsb, hbs, ⟨b - s, by omega, by omega, by omega⟩, ?_⟩
  intro j a t ht hat
  have hbt : U ^ b = (U ^ a) ^ t := by rw [← pow_mul, hat]
  rw [hbt]
  constructor
  · intro hlt
    by_contra hcon
    have hai : a ≤ i j := by omega
    have h3 : U ^ a ≤ p j := le_trans (pow_le_pow_right₀ hU1 hai) (h j).2.1
    have h4 : (U ^ a) ^ t ≤ p j ^ t := pow_le_pow_left₀ (le_of_lt (pow_pos hU0 _)) h3 t
    linarith
  · intro hia
    have h3 : p j < U ^ a := lt_of_lt_of_le (h j).2.2 (pow_le_pow_right₀ hU1 (by omega))
    exact pow_lt_pow_left₀ h3 (le_of_lt (hpos j)) (by omega)
