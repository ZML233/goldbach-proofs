import Mathlib

open Polynomial Finset

theorem Conjectures.TwinPrimes.OddspecPrefixPhase : (by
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
      let dig := fun (k : ℕ) (c a : Polynomial F) (t : Fin k) =>
        ((Polynomial.X ^ (t : ℕ) * a) %ₘ c).coeff (c.natDegree-1)
      ∀ (k : ℕ) (m : Fin k → F) (c a : Polynomial F), c.Monic →
        resChar c (mkV k m * a) = ψ (∑ t, m t * dig k c a t)) := by
  intro F _ _ ψ _ _ _q mkV _mkM resChar dig k m c a _hc
  unfold resChar mkV dig
  rw [sum_mul,← modByMonicHom_apply,map_sum,finsetSum_coeff]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [mul_assoc,← smul_eq_C_mul,map_smul,smul_eq_C_mul,coeff_C_mul,modByMonicHom_apply]
