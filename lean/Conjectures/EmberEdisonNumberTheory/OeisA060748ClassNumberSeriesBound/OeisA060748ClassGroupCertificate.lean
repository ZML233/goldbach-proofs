import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace Oeis.A060748

theorem unit_exponent_eq_one {U : Type*} [Monoid U] {u generator : U} {k bound : ℕ}
    (hk : 0 < k) (hbound : k ≤ bound) (hu : u = generator ^ k)
    (htest : ∀ p : ℕ, p.Prime → p ≤ bound → ∀ v : U, u ≠ v ^ p) : k = 1 := by
  by_contra hk1
  obtain ⟨p, hp, m, hm⟩ := Nat.exists_prime_and_dvd hk1
  have hle : p ≤ bound := (Nat.le_of_dvd hk ⟨m, hm⟩).trans hbound
  exact htest p hp hle (generator ^ m) (by rw [hu, hm, mul_comm p m, pow_mul])

theorem injective_of_prime_order_tests {A G : Type*} [Group A] [Finite A] [Group G]
    (f : A →* G)
    (htest : ∀ p : ℕ, p.Prime → p ∣ Nat.card A → ∀ a : A, orderOf a = p → f a ≠ 1) :
    Function.Injective f := by
  apply f.ker_eq_bot_iff.mp
  apply bot_unique
  intro a ha
  change f a = 1 at ha
  rw [Subgroup.mem_bot]
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hne)
  refine htest p hp (hdvd.trans (orderOf_dvd_natCard a)) (a ^ (orderOf a / p)) ?_ ?_
  · exact orderOf_pow_orderOf_div (orderOf_pos a).ne' hdvd
  · rw [map_pow, ha, one_pow]

theorem class_group_bijective_of_regulator_bound {A G : Type*}
    [Group A] [Finite A] [Group G] [Finite G] (f : A →* G)
    (htest : ∀ p : ℕ, p.Prime → p ∣ Nat.card A → ∀ a : A, orderOf a = p → f a ≠ 1)
    {regulator upper : ℝ} (hreg : 0 < regulator)
    (hupper : (Nat.card G : ℝ) * regulator ≤ upper)
    (hcert : upper < 2 * (Nat.card A : ℝ) * regulator) : Function.Bijective f := by
  have hinj := injective_of_prime_order_tests f htest
  refine ⟨hinj, MonoidHom.range_eq_top.mp (f.range.index_eq_one.mp ?_)⟩
  have hcard : Nat.card A = Nat.card f.range := Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv
  have hlt := hupper.trans_lt hcert
  rw [hcard, ← f.range.card_mul_index, Nat.cast_mul] at hlt
  have hpos : 0 < (Nat.card f.range : ℝ) * regulator :=
    mul_pos (by exact_mod_cast (Nat.card_pos : 0 < Nat.card f.range)) hreg
  have hindex : (f.range.index : ℝ) < 2 := (mul_lt_mul_iff_right₀ hpos).mp (by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hlt)
  have hindexNat : f.range.index < 2 := by exact_mod_cast hindex
  have hne : f.range.index ≠ 0 := f.range.index_ne_zero_of_finite
  omega

end Oeis.A060748
