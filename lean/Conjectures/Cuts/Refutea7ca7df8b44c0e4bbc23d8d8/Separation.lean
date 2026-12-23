import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.Directions

-- SPDX-License-Identifier: Apache-2.0

/-!
# Separating the two equal columns

The argument is specialized to Lu's proof of Theorem 4, section 4,
https://doi.org/10.5281/zenodo.25519038. The signed triangle inequalities
are adapted from Singmaster (famininoo/singmaster-lean, Apache-2.0,
d645e6b0d695ce6121d4e5594a84c00d60c6ecdd, approved Outer010).
-/
namespace Paired686
open Real

theorem not_short {a b k t m : ℕ}
    (hk : m+2 ≤ k) (hm : 10 ≤ m) (ha : 2*k ≤ a) (hab : a+k ≤ b)
    (hu : core a k = t) (hv : core b k = t)
    (h : (m:ℝ)*rowCharge k a b ≤ log t)
    (C : ℕ) (c d : ℤ) (hc : c ≠ 0 ∨ d ≠ 0)
    (hm' : 3*(2+2*(C+c.natAbs+d.natAbs)) < m) :
    C*k < (c*(a:ℤ)+d*(b:ℤ)).natAbs := by
  have h₀ : 1 ≤ k := by omega
  have hM : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  have hbig := cost_forces_large h₀ (by omega) hu
    ((mul_le_mul_of_nonneg_right hM (positive_charge h₀ a b).le).trans h)
  have hC : C*k < a := by
    rw [pow_two] at hbig
    exact (Nat.mul_le_mul_right k (show C ≤ k by omega)).trans_lt hbig
  by_contra! hsmall
  have h₁ := Int.natAbs_sub_le (c*(a:ℤ)+d*(b:ℤ)) (d*(b:ℤ))
  have h₂ := Int.natAbs_sub_le (c*(a:ℤ)+d*(b:ℤ)) (c*(a:ℤ))
  rw [add_sub_cancel_right, Int.natAbs_mul, Int.natAbs_natCast,
    Int.natAbs_mul d, Int.natAbs_natCast] at h₁
  rw [add_sub_cancel_left, Int.natAbs_mul, Int.natAbs_natCast,
    Int.natAbs_mul c, Int.natAbs_natCast] at h₂
  by_cases hc' : c = 0
  · have hd := Int.natAbs_pos.mpr (hc.resolve_left (not_not.mpr hc'))
    have hle := Nat.mul_le_mul_right b hd
    rw [Nat.one_mul] at hle
    simp only [hc',Int.natAbs_zero,zero_mul] at h₂ hsmall
    omega
  by_cases hd' : d = 0
  · have hle := Nat.mul_le_mul_right a (Int.natAbs_pos.mpr hc')
    rw [Nat.one_mul] at hle
    simp only [hd',Int.natAbs_zero,zero_mul] at h₁ hsmall
    omega
  exact cannot_match (by omega) ha hab (by omega) hu hv h
    (Int.natAbs_pos.mpr hc') (Int.natAbs_pos.mpr hd') hm' (by omega) (by omega)

theorem conflict_of_high {a b k t m : ℕ}
    (hk : m+12 ≤ k) (ha : 2*k ≤ a) (hab : a+k ≤ b)
    (hu : core a k = t) (hv : core b k = t)
    (h : ((m:ℝ)+10)*rowCharge k a b ≤ log t) :
    Conflict m t (a,k) (b,k) := by
  have h₀ : 1 ≤ k := by omega
  have hw := positive_charge h₀ a b
  have hsmall : (m:ℝ)*rowCharge k a b ≤ log t := by linarith
  have hbig : ((m+10:ℕ):ℝ)*rowCharge k a b ≤ log t := by push_cast; exact h
  have hkt : k ≤ t := by
    have ht : 0 < t := by rw [← hu]; exact core_pos (by omega)
    have h₁ : (1:ℝ) ≤ k := by exact_mod_cast h₀
    have hlog : log (k:ℝ) ≤ log (2*k) :=
      log_le_log (Nat.cast_pos.mpr h₀) (by linarith)
    have hlog' := le_mul_of_one_le_left ((log_nonneg h₁).trans hlog) h₁
    have hmul := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hw.le
    exact (log_le_core ht h₀ (by linarith [basic_charge k a b])).le
  refine ⟨⟨h₀,ha,hu⟩,⟨h₀,by change 2*k ≤ b; omega,hv⟩,?_,le_rfl,hkt,hsmall,?_⟩
  · change m+2 ≤ k
    omega
  · intro C c d hc hm
    exact not_short (by omega) (by omega) ha hab hu hv hbig C c d hc (by omega)

end Paired686
