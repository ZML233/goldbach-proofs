import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

theorem Conjectures.Goldbach.Hpz38mRun : (by
  classical
  exact
    ∀ (P Q : Finset ℤ) (a : ℤ) (n k z : ℕ), 0 < k →
      let hit := fun i : ℕ => ∃ p ∈ P, ∃ q ∈ Q, p+q = a+2*(i : ℤ)
      let blank := (Finset.range n).filter (fun i => i+k ≤ n ∧ ∀ j < k, ¬ hit (i+j))
      blank.card ≤ z → ∀ i : ℕ, i+(k+z) ≤ n → ∃ j < k+z, hit (i+j)) := by
  classical
  intro P Q a n k z hk hit blank hcard i hi
  by_contra hno
  have hall : ∀ j < k + z, ¬ hit (i + j) := fun j hj h => hno ⟨j, hj, h⟩
  let S : Finset ℕ := (Finset.range (z + 1)).image (fun t => i + t)
  have hsub : S ⊆ blank := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    have ht' : t < z + 1 := Finset.mem_range.mp ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
    intro j hj
    have hadd : i + t + j = i + (t + j) := by omega
    rw [hadd]
    exact hall (t + j) (by omega)
  have hScard : S.card = z + 1 := by
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => by omega), Finset.card_range]
  have hle : S.card ≤ blank.card := Finset.card_le_card hsub
  omega
