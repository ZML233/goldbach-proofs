import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound
import Mathlib

theorem Conjectures.TwinPrimes.Fqkl3Kl2WeilBoundAllFq : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ) (t : F),
    ψ ≠ 1 → t ≠ 0 →
    ‖∑ u : Fˣ, ψ ((u : F) + t * ((u⁻¹ : Fˣ) : F))‖ ≤
      2 * Real.sqrt (Fintype.card F : ℝ)) := by
  classical
  intro F _ _ ψ t hψ ht
  have h := Dwork.deligne_hyperKloosterman_bound_proof hψ (n := 2) (by decide) (Units.mk0 t ht)
  rw [AddChar.hyperKloostermanSum_succ ψ 1] at h
  simp_rw [AddChar.hyperKloostermanSum_one, ← ψ.map_add_eq_mul, Units.val_mul,
    Units.val_mk0, add_comm (_ * _) _] at h
  rw [Real.sqrt_eq_rpow]
  convert h using 1
  norm_num
