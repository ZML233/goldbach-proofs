import Conjectures.Goldbach.FnsIrreducibility.Proof034
import Conjectures.Goldbach.FnsIrreducibility.Proof038

/- Range17 -/
section
namespace FNSBridge.P17
open Mazur9 CubeprimeHeight.Binary17

variable {a b c : ℤ}

theorem base (h : Survivor 17 a b c) : (3570:ℤ) ∣ c := by
  have h5 := h.2.2.2.1 5 (by decide) (by decide)
  have h7 := h.2.2.2.1 7 (by decide) (by decide)
  have h17 := h.2.1.resolve_left (by decide)
  norm_num at h5 h7 h17
  change (6*5*7*17:ℤ) ∣ c
  apply IsCoprime.mul_dvd (Int.isCoprime_iff_nat_coprime.mpr (by decide)) _ h17
  apply IsCoprime.mul_dvd (Int.isCoprime_iff_nat_coprime.mpr (by decide)) _ h7
  exact IsCoprime.mul_dvd (Int.isCoprime_iff_nat_coprime.mpr (by decide)) h.1 h5

theorem quotient (h0 : a*b*c ≠ 0) (cop : a.natAbs.Coprime b.natAbs)
    (he : a^2+b^3=c^17) (hu : Survivor 17 a b c) :
    ∃ k : ℤ, c = 3570*k ∧ -200057 ≤ k ∧ k ≤ 200057 ∧
      (2 ∣ k → -88512 ≤ k ∧ k ≤ 88512) := by
  have hc := right_ne_zero_of_mul h0
  obtain ⟨hy,eq⟩ := signed (by decide : Nat.Prime 17) cop he
  obtain ⟨k,hk⟩ := base hu
  have hz : 2 ≤ |c| := by rw [le_abs]; omega
  have h2 : 2 ∣ c.natAbs := Int.natAbs_dvd_natAbs.mpr (by omega : (2:ℤ) ∣ c)
  have ht := even_bound hz hy eq h2
  have hc1 : c.natAbs < 714207060 := lt_of_pow_lt_pow_left₀ 17 (by positivity)
    (ht.trans_lt (by decide +kernel : (2:ℕ)^500 < 714207060^17))
  refine ⟨k,hk,by omega,by omega,?_⟩
  intro hk2
  have h4 : 4 ∣ c.natAbs := Int.natAbs_dvd_natAbs.mpr (by omega : (4:ℤ) ∣ c)
  have ht' := four_bound hz hy eq h4
  have hc2 : c.natAbs < 315991410 := lt_of_pow_lt_pow_left₀ 17 (by positivity)
    (ht'.trans_lt (by decide +kernel : (2:ℕ)^480 < 315991410^17))
  omega

end FNSBridge.P17
end
