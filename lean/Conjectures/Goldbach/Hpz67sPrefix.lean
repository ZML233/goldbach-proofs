import Mathlib
open Finset


theorem Conjectures.Goldbach.Hpz67sPrefix : (by
  classical
  exact
    ∀ (n : ℕ) (f : Finset (Fin n) → ℝ),
      let P := fun (e : Equiv.Perm (Fin n)) (k : ℕ) =>
        (Finset.univ.filter (fun i : Fin n => i.val < k)).image e
      (∑ e : Equiv.Perm (Fin n), ∑ k ∈ Finset.range (n+1),
        (Nat.choose n k : ℝ) * f (P e k)) =
        (Nat.factorial n : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, f S) := by
  classical
  intro n f P
  rw [sum_comm, sum_powerset, card_univ, Fintype.card_fin, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  let I := univ.filter (fun i : Fin n => i.val < k)
  let A := powersetCard k (univ : Finset (Fin n))
  have hI : I.card = k := by
    rcases (show k ≤ n by simpa using mem_range.mp hk) with h
    by_cases hkn : k < n
    · have e : I = Iio (⟨k,hkn⟩ : Fin n) := by ext i; simp [I, Fin.lt_def]
      rw [e, Fin.card_Iio]
    · have e : I = univ := by
        ext i
        simp only [I, mem_filter, mem_univ, true_and, iff_true]
        omega
      rw [e, card_univ, Fintype.card_fin]
      omega
  have inv (S : Finset (Fin n)) (hs : S ∈ A) :
      ∑ e : Equiv.Perm (Fin n), f (P e k) = ∑ e : Equiv.Perm (Fin n), f (S.image e) := by
    let b : ↥I ≃ ↥S := Fintype.equivOfCardEq (by simp [hI, (mem_powersetCard.mp hs).2])
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : ↥I => i.val)
      (fun i => (b i).val) Subtype.val_injective (Subtype.val_injective.comp b.injective)
    have e : I.image σ = S := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact (hσ ⟨i,hi⟩).symm ▸ (b ⟨i,hi⟩).property
      rw [card_image_of_injective _ σ.injective, hI, (mem_powersetCard.mp hs).2]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
    rw [← e, image_image]
    rfl
  have perm (e : Equiv.Perm (Fin n)) : ∑ S ∈ A, f (S.image e) = ∑ S ∈ A, f S := by
    refine sum_nbij' (fun S => S.image e) (fun S => S.image e.symm) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro S h
      exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_image_of_injective _ e.injective, (mem_powersetCard.mp h).2]⟩
    · intro S h
      exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_image_of_injective _ e.symm.injective, (mem_powersetCard.mp h).2]⟩
    · intro S _
      simp [image_image]
    · intro S _
      simp [image_image]
  rw [← mul_sum, show n.choose k = A.card by simp [A], ← nsmul_eq_mul, ← sum_const]
  rw [sum_congr (s₁ := A) rfl inv, sum_comm]
  simp only [perm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rfl


