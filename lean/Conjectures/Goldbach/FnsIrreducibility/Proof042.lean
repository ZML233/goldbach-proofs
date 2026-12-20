import Conjectures.Goldbach.FnsIrreducibility.Proof034

/- Perfect13 -/
section
namespace FNSBridge.P13
open Mazur9
theorem base {a b c : ℤ} (h : Survivor 13 a b c) : (30:ℤ) ∣ c := by
  have h5 := h.2.2.2.1 5 (by decide) (by decide)
  change (6*5:ℤ) ∣ c
  exact IsCoprime.mul_dvd (Int.isCoprime_iff_nat_coprime.mpr (by decide)) h.1 h5

theorem base_nat {a b c : ℤ} (h : Survivor 13 a b c) : 30 ∣ c.natAbs := by
  exact Int.natAbs_dvd_natAbs.mpr (base h)

theorem nontrivial {a b c : ℤ} (h : Survivor 13 a b c) (hc : c ≠ 0) : 2 ≤ |c| := by
  rw [← Int.natCast_natAbs]
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (base_nat h)
  omega

end FNSBridge.P13
end
