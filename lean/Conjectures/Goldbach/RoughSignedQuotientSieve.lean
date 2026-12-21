import Mathlib


theorem Conjectures.Goldbach.RoughSignedQuotientSieve : (by
  classical
  exact ∀ (N Q : ℕ) (A D : Finset ℕ) (X c : ℝ) (w : ℕ → ℝ)
      (ρ σ : ℕ → Prop),
    0 < Q →
    (∀ p ∈ A, p < N) →
    (∀ d ∈ D, 0 < d ∧ Nat.Coprime Q d) →
    (∀ m : ℕ, 0 < m →
      (ρ m → σ m) ∧
      (0 < c → (∑ d ∈ D.filter (fun d => d ∣ m), w d) ≤ (if ρ m then (1 : ℝ) else 0)) ∧
      (c < 0 → (if σ m then (1 : ℝ) else 0) ≤ ∑ d ∈ D.filter (fun d => d ∣ m), w d)) →
    let E := fun h : ℕ =>
      ((A.filter (fun p => Nat.ModEq h p N)).card : ℝ) - X / (Nat.totient h : ℝ)
    c * (∑ d ∈ D, w d * (X / ((Nat.totient Q : ℝ) * (Nat.totient d : ℝ)) + E (Q * d))) ≤
      c * ((A.filter (fun p => Q ∣ N - p ∧ ρ ((N - p) / Q))).card : ℝ)) := by
  classical
  intro N Q A D X c w ρ σ hQ hA hD hs E
  have key (P : ℕ → Prop) [DecidablePred P] :
      ((A.filter P).card : ℝ) = ∑ p ∈ A, if P p then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  have mass (d : ℕ) (hd : d ∈ D) :
      w d * (X / ((Nat.totient Q : ℝ) * (Nat.totient d : ℝ)) + E (Q*d)) =
      ∑ p ∈ A, if Nat.ModEq (Q*d) p N then w d else 0 := by
    dsimp only [E]
    rw [Nat.totient_mul (hD d hd).2, Nat.cast_mul, add_sub_cancel, key, Finset.mul_sum]
    simp
  rw [Finset.sum_congr rfl mass, Finset.sum_comm, key, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro p hp
  have hlt := hA p hp
  by_cases hq : Q ∣ N-p
  · have hc (d : ℕ) : Nat.ModEq (Q*d) p N ↔ d ∣ (N-p)/Q := by
      rw [Nat.modEq_iff_dvd' hlt.le]
      simpa only [Nat.mul_div_cancel' hq] using
        (Nat.mul_dvd_mul_iff_left hQ : Q*d ∣ Q*((N-p)/Q) ↔ d ∣ (N-p)/Q)
    have hm : 0 < (N-p)/Q := Nat.div_pos (Nat.le_of_dvd (by omega) hq) hQ
    obtain ⟨hrs,hu,hl⟩ := hs _ hm
    simp only [hc, hq, true_and, ← Finset.sum_filter]
    rcases lt_trichotomy c 0 with h|h|h
    · refine mul_le_mul_of_nonpos_left (le_trans ?_ (hl h)) h.le
      split_ifs <;> norm_num <;> tauto
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hu h) h.le
  · have hn (d : ℕ) : ¬ Nat.ModEq (Q*d) p N := by
      rw [Nat.modEq_iff_dvd' hlt.le]
      exact fun h => hq (dvd_trans (dvd_mul_right Q d) h)
    simp [hn,hq]
