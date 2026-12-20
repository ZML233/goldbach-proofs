import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwBinData
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwMapTree

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedGapBarrettDivision : (∀ (d y : Nat), 0 < d → y * d < (2 : Nat)^304 → (y * ((2 : Nat)^304 / d + 1)) >>> 304 = y / d) := by
  intro d y hd
  generalize (304 : Nat) = k
  intro hy
  rw [Nat.shiftRight_eq_div_pow]
  suffices ∀ m : Nat, y * d < m → y * (m / d + 1) / m = y / d from this ((2 : Nat)^k) hy
  intro m hm
  refine Nat.div_eq_of_lt_le ?_ ?_
  · calc
      y / d * m ≤ y / d * (d * (m / d + 1)) :=
        Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ m hd).le
      _ = y / d * d * (m / d + 1) := (Nat.mul_assoc _ _ _).symm
      _ ≤ y * (m / d + 1) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self y d)
  · apply Nat.lt_of_mul_lt_mul_right (a := d)
    calc
      y * (m / d + 1) * d = y * (m / d * d) + y * d := by
        rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_add]
      _ ≤ y * m + y * d := Nat.add_le_add_right (Nat.mul_le_mul_left y (Nat.div_mul_le_self m d)) _
      _ < y * m + m := Nat.add_lt_add_left hm _
      _ = (y+1) * m := (Nat.succ_mul y m).symm
      _ ≤ (d * (y / d + 1)) * m := Nat.mul_le_mul_right m (Nat.lt_mul_div_succ y hd)
      _ = (y / d + 1) * m * d := by ac_rfl
