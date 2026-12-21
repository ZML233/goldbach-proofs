import Mathlib

open Polynomial Finset

theorem Conjectures.TwinPrimes.OddspecResidueDescent : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
      Odd (Fintype.card F) → ψ ≠ 1 →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let resChar : Polynomial F → Polynomial F → ℂ := fun c A =>
        ψ ((A %ₘ c).coeff (c.natDegree - 1))
      ∀ B c A : Polynomial F, B.Monic → c.Monic →
        resChar (B*c) (B*A) = resChar c A) := by
  intro F _ _ ψ _ _ _q _mkV _mkM resChar B c A hB hc
  unfold resChar
  have hm := hB.mul hc
  have he : (B*c) ∣ B*A-B*(A %ₘ c) := by
    refine ⟨A /ₘ c,?_⟩
    rw [modByMonic_eq_sub_mul_div,← mul_sub,sub_sub_cancel,mul_assoc]
  rw [modByMonic_eq_of_dvd_sub hm he]
  by_cases h : c=1
  · simp [h]
  have hn := natDegree_modByMonic_lt A hc h
  have ht : (B*(A %ₘ c)).natDegree < (B*c).natDegree := by
    rw [hB.natDegree_mul hc]
    exact (natDegree_mul_le).trans_lt (by omega)
  rw [(modByMonic_eq_self_iff hm).mpr (degree_lt_degree ht),hB.natDegree_mul hc,
    show B.natDegree + c.natDegree - 1 = B.natDegree + (c.natDegree - 1) by omega,
    coeff_mul_add_eq_of_natDegree_le le_rfl (by omega),hB.coeff_natDegree,one_mul]
