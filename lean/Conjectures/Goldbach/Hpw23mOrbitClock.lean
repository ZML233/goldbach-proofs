import Mathlib

theorem Conjectures.Goldbach.Hpw23mOrbitClock : (by
  classical
  exact
    ∀ (n m : ℕ) (A : Fin n → Fin m → Fin n → ℚ),
      0 < m → (∀ i a j, 0 ≤ A i a j) →
      ∀ z : ℕ → Fin n → ℚ, (∀ i, z 0 i = 1) →
      (∀ t i, (∀ a, (∑ j, A i a j * z t j) ≤ z (t+1) i) ∧
        ∃ a, (∑ j, A i a j * z t j) = z (t+1) i) →
      ∀ (w : Fin n → ℚ) (K δ : ℚ), 0 < δ → δ ≤ 1 →
      (∀ i, 1 ≤ w i ∧ w i ≤ K) →
      (∀ i a, (∑ j, A i a j * w j) ≤ (1 - δ) * w i) →
      ∀ N : ℕ, K - 1 < (N : ℚ) * δ → ∀ i, z N i < 1) := by
  classical
  intro n m A _ hA z hz hmax w K δ hδ hδ₁ hw hContr N hN i
  have hInd (t : ℕ) (i : Fin n) : (1+(t : ℚ)*δ)*z t i ≤ w i := by
    induction t generalizing i with
    | zero =>
      simpa [hz i] using (hw i).1
    | succ t ih =>
      let p : ℚ := 1+(t : ℚ)*δ
      let q : ℚ := 1+((t+1 : ℕ) : ℚ)*δ
      have hp : 0 < p := by dsimp [p]; positivity
      have hq : 0 ≤ q := by dsimp [q]; positivity
      obtain ⟨a,ha⟩ := (hmax t i).2
      have hd : p*z (t+1) i ≤ (1-δ)*w i := by
        calc
          _ = ∑ j, A i a j*(p*z t j) := by
            rw [← ha, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ ≤ ∑ j, A i a j*w j :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih j) (hA i a j))
          _ ≤ _ := hContr i a
      have hqδ : q*(1-δ) ≤ p := by
        dsimp [q,p]
        push_cast
        have hsq := mul_nonneg (show 0 ≤ (t : ℚ)+1 by positivity) (sq_nonneg δ)
        nlinarith only [hsq]
      change q*z (t+1) i ≤ w i
      apply le_of_mul_le_mul_left _ hp
      calc
        p*(q*z (t+1) i) = q*(p*z (t+1) i) := by ring
        _ ≤ q*((1-δ)*w i) := mul_le_mul_of_nonneg_left hd hq
        _ = (q*(1-δ))*w i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hqδ (by linarith only [(hw i).1])
  by_contra! h
  have h0 : 0 ≤ 1+(N : ℚ)*δ := by positivity
  have hh : 1+(N : ℚ)*δ ≤ (1+(N : ℚ)*δ)*z N i := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h h0
  have hFinal := hh.trans ((hInd N i).trans (hw i).2)
  linarith only [hFinal,hN]
