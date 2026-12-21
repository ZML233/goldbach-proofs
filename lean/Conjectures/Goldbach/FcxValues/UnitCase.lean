import Conjectures.Goldbach.FcxValues.UnitEuler
import Conjectures.Goldbach.FcxValues.UnitLebesgue
import Conjectures.Goldbach.FctBalanced.BConjecture

/-
SPDX-License-Identifier: Apache-2.0
A unit addend reduces to two classical cases and Beal's theorem.
-/

namespace CombinedBound

private theorem prime_gap (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (x y : ℤ) (hx : 1 < x) (hy : 1 < y) (he : x^p = y^q + 1) :
    p = 2 ∧ q = 3 ∧ x = 3 ∧ y = 2 := by
  by_cases hp₂ : p = 2
  · subst p
    by_cases hq₂ : q = 2
    · subst q
      have h : (x-y)*(x+y) = 1 := by linear_combination he
      have h₁ : 0 < x-y := pos_of_mul_pos_left (by omega : 0 < (x-y)*(x+y)) (by omega)
      nlinarith
    obtain ⟨hx',hy',hq'⟩ := Catalan.koChao_p_two q hq hq₂ x y (by omega) (by omega) he
    exact ⟨rfl,hq',by omega,hy'⟩
  by_cases hq₂ : q = 2
  · subst q
    exact (Catalan.lebesgue_q_two p hp hp₂ x y (by omega) (by omega) he).elim
  have h₁ := hp.two_le
  have h₂ := hq.two_le
  have h : y.toNat^q + 1 = x.toNat^p := by
    have e : (y.toNat:ℤ)^q + 1 = (x.toNat:ℤ)^p := by
      rw [Int.toNat_of_nonneg (show 0 ≤ y by omega),Int.toNat_of_nonneg (show 0 ≤ x by omega),he]
    exact_mod_cast e
  obtain ⟨r,hr,_,hr1,_⟩ := OAI.NumberTheory.Beal.imbalanced_beal y.toNat 1 x.toNat q 3 p
    (by omega) (by decide) (by omega) (by omega) (by decide) (by omega) (by simpa using h)
  exact (hr.ne_one (Nat.eq_one_of_dvd_one hr1)).elim

theorem unit_gap (u v i j : ℕ) (hu : 2 ≤ u) (hv : 2 ≤ v) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (he : u^i = v^j + 1) : u = 3 ∧ v = 2 ∧ i = 2 ∧ j = 3 := by
  obtain ⟨rfl,rfl,h₁,h₂⟩ := Catalan.reduce_to_primes prime_gap u v i j hi hj
    (by omega) (by omega) (by exact_mod_cast he)
  omega

end CombinedBound
