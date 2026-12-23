import Mathlib

theorem Conjectures.AiFoundations.HowardStochasticGain : (by
  classical
  exact
    ∀ n : ℕ,
    ∀ p : Fin n → Bool → Fin n → ℝ, (∀ i a j, 0 ≤ p i a j) →
    (∀ i a, (∑ j, p i a j) = 1) →
    ∀ r : Fin n → Bool → ℝ, ∀ d : ℝ, 0 < d → d < 1 →
    ∀ P : ℕ → Fin n → Bool, ∀ V : ℕ → Fin n → ℝ,
    let B := fun (t : ℕ) i a => r i a + d * ∑ j, p i a j * V t j
    (∀ t i, V t i = B t i (P t i)) →
    (∀ t i, P (t+1) i = if B t i (!(P t i)) > V t i then !(P t i) else P t i) →
    ∀ t i, V t i ≤ V (t+1) i ∧ (P (t+1) i ≠ P t i → V t i < V (t+1) i)) := by
  intro n p hp hs r d hd hd1 P V B hv hP t i
  have win (k : Fin n) :
      V t k ≤ B t k (P (t+1) k) ∧
        (P (t+1) k ≠ P t k → V t k < B t k (P (t+1) k)) := by
    rw [hP t k]
    split
    · next h => exact ⟨h.le,fun _ => h⟩
    · exact ⟨(hv t k).le,fun h => (h rfl).elim⟩
  let W j := V (t+1) j - V t j
  have lower (k : Fin n) (m : ℝ) (hm : ∀ j, m ≤ W j) :
      B t k (P (t+1) k) + d*m ≤ V (t+1) k := by
    let a := P (t+1) k
    have e := Finset.sum_le_sum (s:=Finset.univ)
      (fun j _ => mul_le_mul_of_nonneg_left (hm j) (hp k a j))
    simp only [W,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul] at e
    rw [hv (t+1) k]
    change r k a + d * (∑ j, p k a j * V t j) + d*m ≤
      r k a + d * (∑ j, p k a j * V (t+1) j)
    linarith [mul_le_mul_of_nonneg_left e hd.le]
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ W ⟨i,Finset.mem_univ i⟩
  have le (j) := hk j (Finset.mem_univ j)
  have h0 : 0 ≤ W k := by
    have h1 := lower k (W k) le
    have h2 := (win k).1
    have h3 : d*W k ≤ W k := by unfold W at *; linarith
    nlinarith
  have h := lower i 0 (fun j => h0.trans (le j))
  rw [mul_zero,add_zero] at h
  exact ⟨(win i).1.trans h,fun ne => ((win i).2 ne).trans_le h⟩
