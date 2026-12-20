import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem Conjectures.Goldbach.Hpz47aPins : (by
  classical
  exact
    ∀ (n : ℕ) (S : Finset (Fin n)) (p : Fin n → Fin n), S.card + 2 ≤ n →
      (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => ∀ i ∈ S, σ i = p i), (Equiv.Perm.sign σ : ℤ)) = 0) := by
  classical
  intro n S p hcard
  have hcompl : 1 < Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcompl
  rw [Finset.mem_compl] at ha hb
  let τ : Equiv.Perm (Fin n) := Equiv.swap a b
  have hτ2 : τ * τ = 1 := Equiv.swap_mul_self a b
  set T := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => ∀ i ∈ S, σ i = p i)
  have hmem : ∀ σ ∈ T, σ * τ ∈ T := by
    intro σ hσ
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro i hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    have hib : i ≠ b := fun h => hb (h ▸ hi)
    simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib, hσ i hi]
  have hsum : ∑ σ ∈ T, (Equiv.Perm.sign (σ * τ) : ℤ) = ∑ σ ∈ T, (Equiv.Perm.sign σ : ℤ) := by
    refine Finset.sum_bij (fun σ _ => σ * τ) hmem ?_ ?_ ?_
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      refine ⟨σ * τ, hmem σ hσ, ?_⟩
      rw [mul_assoc, hτ2, mul_one]
    · intro σ _
      rfl
  have hneg : ∑ σ ∈ T, (Equiv.Perm.sign (σ * τ) : ℤ) = - ∑ σ ∈ T, (Equiv.Perm.sign σ : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, Equiv.Perm.sign_swap hab]
    simp
  omega
