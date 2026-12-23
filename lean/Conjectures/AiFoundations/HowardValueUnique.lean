import Mathlib

theorem Conjectures.AiFoundations.HowardValueUnique : (by
  classical
  exact
    ∀ n : ℕ, ∀ f : Fin n → Bool → Fin n, ∀ r : Fin n → Bool → ℚ,
    ∀ d : ℚ, 0 < d → d < 1 →
    let B := fun (v : Fin n → ℚ) i a => r i a + d * v (f i a)
    let E := fun (p : Fin n → Bool) (v : Fin n → ℚ) => ∀ i, v i = B v i (p i)
    let H := fun (p : Fin n → Bool) (v : Fin n → ℚ) i =>
      if B v i (!(p i)) > v i then !(p i) else p i
    ∀ p v w, E p v → E p w → v = w) := by
  intro n f r d hd hu B E H p v w hv hw
  have ord : ∀ (p : Fin n → Bool) (v w : Fin n → ℚ),
      E p w → (∀ i, v i ≤ B v i (p i)) → ∀ i, v i ≤ w i := by
    intro p v w hw hv i
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun k => v k - w k) ⟨i, Finset.mem_univ i⟩
    have h1 : v i - w i ≤ v j - w j := hj i (Finset.mem_univ i)
    have h2 : v (f j (p j)) - w (f j (p j)) ≤ v j - w j := hj _ (Finset.mem_univ _)
    have h3 := hv j
    have h4 := hw j
    dsimp [B] at h3 h4
    by_contra! h
    have hp : 0 < v j - w j := by linarith
    linarith [mul_le_mul_of_nonneg_left h2 hd.le, mul_pos (sub_pos.mpr hu) hp]
  funext i
  exact le_antisymm (ord p v w hw (fun j => (hv j).le) i)
    (ord p w v hv (fun j => (hw j).le) i)
