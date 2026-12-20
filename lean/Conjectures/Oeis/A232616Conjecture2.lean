import Conjectures.Oeis.A232616Conjecture2.Elementary
import Conjectures.Oeis.A232616Conjecture2.Finite
import Conjectures.Oeis.A232616Conjecture2.Heights
import Conjectures.Oeis.A232616Conjecture2.WheelsA
import Conjectures.Oeis.A232616Conjecture2.WheelsB
import Conjectures.Oeis.A232616Conjecture2.WheelsC

-- SPDX-License-Identifier: Apache-2.0
-- For OeisA232616.conjecture_2, The Formal Conjectures Authors.

/-!
# OEIS A232616, power minus exponent

We reduce the exponent on the right to a prime. When it is 2, elementary
arguments treat even n, n = 3, and n = 5 (via Z[sqrt(-5)]), while a conjugate
pair gives height bounds for odd n >= 7 (yielding x = 2, n = 7, y = 11).
For prime exponents >= 3, LebesgueNagellOddPrime settles n = 2, elementary
factorization handles n = 4 and (n, m) = (6, 3), and sixth-degree height
estimates handle all remaining cases (yielding x = 2, n = 5, y = 3, m = 3).
-/

namespace PowerMinus

variable {x y n m : ℕ}

private lemma solve_square (hx : 1 < x) (hy : 1 < y) (hn : 1 < n)
    (he : x ^ n - n = y ^ 2) : x = 2 ∧ n = 7 ∧ y = 11 := by
  rcases Nat.even_or_odd n with hv | ho
  · exact (even_square hx hn hv he).elim
  have hn' := Nat.odd_iff.mp ho
  by_cases h3 : n = 3
  · subst n
    exact (no_mordell_three hx he).elim
  by_cases h5 : n = 5
  · subst n
    exact (FiveSquare.no_five_square hx he).elim
  by_cases h7 : n = 7
  · subst n
    by_cases hx2 : x = 2
    · subst x
      have hy2 : y ^ 2 = 121 := by simpa using he.symm
      have hy11 : y = 11 := by nlinarith
      exact ⟨rfl, rfl, hy11⟩
    · exfalso
      have hadd : x ^ 7 = y ^ 2 + 7 := ((sub_eq_iff_add_eq hx).mp he).symm
      exact Wheel.W72.exclude (by omega) (Square.seven hx hy he) hadd
  exfalso
  obtain ⟨hmax, hpow⟩ := Square.large hx hy (by omega) ho he
  by_cases h9 : n = 9
  · subst n
    have hadd : x ^ 9 = y ^ 2 + 9 := ((sub_eq_iff_add_eq hx).mp he).symm
    refine Wheel.W92.exclude hx ?_ hadd
    by_contra! hb
    exact (by decide +kernel : ¬ ((8388608 ^ 9) ^ 17 ≤ 2 ^ 1980 * 9 ^ 350))
      ((Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _).trans hpow)
  by_cases h11 : n = 11
  · subst n
    have hadd : x ^ 11 = y ^ 2 + 11 := ((sub_eq_iff_add_eq hx).mp he).symm
    refine Wheel.W112.exclude hx ?_ hadd
    by_contra! hb
    exact (by decide +kernel : ¬ ((262144 ^ 11) ^ 17 ≤ 2 ^ 1980 * 11 ^ 350))
      ((Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _).trans hpow)
  by_cases h13 : n = 13
  · subst n
    have hadd : x ^ 13 = y ^ 2 + 13 := ((sub_eq_iff_add_eq hx).mp he).symm
    refine Wheel.W132.exclude hx ?_ hadd
    by_contra! hb
    exact (by decide +kernel : ¬ ((131072 ^ 13) ^ 17 ≤ 2 ^ 1980 * 13 ^ 350))
      ((Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _).trans hpow)
  exact Finite.square hx (by omega) ho hmax hpow he

private lemma no_cube_high (hx : 1 < x) (hy : 1 < y) (hn : 6 ≤ n)
    (he : x ^ n - n = y ^ 3) : False := by
  by_cases h6 : n = 6
  · subst n
    exact cube_six hx hy he
  by_cases h8 : n = 8
  · subst n
    have hu := Six.low (Or.inr rfl) hx hy le_rfl he
    have hadd : x ^ 8 = y ^ 3 + 8 := ((sub_eq_iff_add_eq hx).mp he).symm
    refine Wheel.W83.exclude hx ?_ hadd
    by_contra! hb
    exact (by decide : ¬ (67108864 ^ 8 ≤ 2 ^ 130 * 8 ^ 25)) ((Nat.pow_le_pow_left hb _).trans hu)
  obtain ⟨hmax, hpow⟩ := Six.high hx hy hn (fun ht => (h8 ht).elim) le_rfl he
  by_cases h7 : n = 7
  · subst n
    have hadd : x ^ 7 = y ^ 3 + 7 := ((sub_eq_iff_add_eq hx).mp he).symm
    refine Wheel.W73.exclude hx ?_ hadd
    by_contra! hb
    exact (by decide : ¬ ((65536 ^ 7) ^ 2 ≤ 2 ^ 130 * 7 ^ 25))
      ((Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _).trans hpow)
  exact Finite.cube hx (by omega) hmax hpow he

private lemma no_high (hx : 1 < x) (hy : 1 < y) (hn : 6 ≤ n)
    (hm : m = 3 ∨ m = 5 ∨ m = 7 ∨ 11 ≤ m) (he : x ^ n - n = y ^ m) : False := by
  rcases hm with rfl | hm
  · exact no_cube_high hx hy hn he
  have h8 (h : n = 8) : Odd x := by
    subst n
    apply Nat.not_even_iff_odd.mp
    intro hv
    have := (Six.eight_even hx hy (by omega) hv he).1
    omega
  obtain ⟨hmax, hpow⟩ := Six.higher hx hy hn h8 (by omega) he
  exact Finite.high hx hy hn hm hmax hpow he

private lemma solve_five (hx : 1 < x) (hy : 1 < y)
    (hm : m = 3 ∨ m = 5 ∨ m = 7 ∨ 11 ≤ m) (he : x ^ 5 - 5 = y ^ m) :
    x = 2 ∧ y = 3 ∧ m = 3 := by
  rcases hm with rfl | rfl | hm
  · by_cases hx2 : x = 2
    · subst x
      have hy3' : y ^ 3 = 27 := by simpa using he.symm
      have hy3 : y = 3 := by
        rcases lt_trichotomy y 3 with hlt | heq | hgt
        · have : y ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
        · exact heq
        · have : 4 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
      exact ⟨rfl, hy3, rfl⟩
    · exfalso
      have hu := Six.low (Or.inl rfl) hx hy le_rfl he
      have hadd : x ^ 5 = y ^ 3 + 5 := ((sub_eq_iff_add_eq hx).mp he).symm
      refine Wheel.W53.exclude (by omega) ?_ hadd
      by_contra! hb
      exact (by decide : ¬ (274877906944 ^ 5 ≤ 2 ^ 130 * 5 ^ 25))
        ((Nat.pow_le_pow_left hb _).trans hu)
  · exact (gap_equal hx hy (by decide) he).elim
  · exact (Finite.five hy (by omega) (Six.swapped hx hy (Or.inr rfl) (by omega) he) he).elim

private lemma no_three (hx : 1 < x) (hy : 1 < y)
    (hm : m = 3 ∨ m = 5 ∨ m = 7 ∨ 11 ≤ m) (he : x ^ 3 - 3 = y ^ m) : False := by
  rcases hm with rfl | rfl | hm
  · exact gap_equal hx hy (by decide) he
  · have hadd : y ^ 5 + 3 = x ^ 3 := (sub_eq_iff_add_eq hx).mp he
    exact Wheel.W35.exclude hy (Six.three_five hx hy he) hadd
  · exact Finite.three hy (by omega) (Six.swapped hx hy (Or.inl rfl) (by omega) he) he

private lemma no_two (hx : 1 < x) (hy : 1 < y) (hp : m.Prime) (hm2 : m ≠ 2)
    (he : x ^ 2 - 2 = y ^ m) : False := by
  have hodd : Odd m := hp.odd_of_ne_two hm2
  have hadd : y ^ m + 2 = x ^ 2 := (sub_eq_iff_add_eq hx).mp he
  have hzeq : (x : ℤ) ^ 2 - 2 = (y : ℤ) ^ m := by
    have : ((y ^ m + 2 : ℕ) : ℤ) = ((x ^ 2 : ℕ) : ℤ) := by exact_mod_cast hadd
    push_cast at this
    linarith
  have hsol := (Conjectures.MathEncyclopedia.LebesgueNagellOddPrime m hp hodd (x : ℤ) (y : ℤ)).mp hzeq
  omega

theorem solve_prime (hx : 1 < x) (hy : 1 < y) (hn : 1 < n) (hp : m.Prime)
    (he : x ^ n - n = y ^ m) :
    (x = 2 ∧ n = 5 ∧ y = 3 ∧ m = 3) ∨ (x = 2 ∧ n = 7 ∧ y = 11 ∧ m = 2) := by
  by_cases h2 : m = 2
  · subst m
    obtain ⟨h1, h2', h3⟩ := solve_square hx hy hn he
    exact Or.inr ⟨h1, h2', h3, rfl⟩
  have hm : m = 3 ∨ m = 5 ∨ m = 7 ∨ 11 ≤ m := by
    by_cases h : 11 ≤ m
    · exact Or.inr (Or.inr (Or.inr h))
    have hh := (by decide +kernel : ∀ k : Fin 11, k.val.Prime →
      k.val = 2 ∨ k.val = 3 ∨ k.val = 5 ∨ k.val = 7) ⟨m, by omega⟩ hp
    exact (hh.resolve_left h2).imp_right (fun h => h.imp_right Or.inl)
  by_cases h2' : n = 2
  · subst n
    exact (no_two hx hy hp h2 he).elim
  by_cases h3 : n = 3
  · subst n
    exact (no_three hx hy hm he).elim
  by_cases h4 : n = 4
  · subst n
    exact (fourth hx hy (by omega) he).elim
  by_cases h5 : n = 5
  · subst n
    obtain ⟨h1, h3', h4'⟩ := solve_five hx hy hm he
    exact Or.inl ⟨h1, rfl, h3', h4'⟩
  exact (no_high hx hy (by omega) hm he).elim

theorem solve (hx : 1 < x) (hy : 1 < y) (hn : 1 < n) (hm : 1 < m)
    (he : x ^ n - n = y ^ m) :
    (x = 2 ∧ n = 5 ∧ y = 3 ∧ m = 3) ∨ (x = 2 ∧ n = 7 ∧ y = 11 ∧ m = 2) := by
  obtain ⟨p, hp, d, hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hd0 : 1 ≤ d := by
    by_contra! h
    rw [show d = 0 by omega, mul_zero] at hd
    omega
  have hy' : 1 < y ^ d := hy.trans_le (Nat.le_self_pow (by omega) y)
  have he' : x ^ n - n = (y ^ d) ^ p := by rw [← pow_mul, mul_comm d p, ← hd, he]
  have hs := solve_prime hx hy' hn hp he'
  have hd1 : d = 1 := by
    by_contra! h
    have hd2 : 2 ≤ d := by omega
    rcases hs with ⟨_, _, h3, _⟩ | ⟨_, _, h11, _⟩
    · have hh : 4 ≤ y ^ d :=
        (Nat.pow_le_pow_left hy 2).trans (Nat.pow_le_pow_right (by omega) hd2)
      omega
    · have hy4 : y < 4 := by
        by_contra! hge
        have hh : 16 ≤ y ^ d :=
          (Nat.pow_le_pow_left hge 2).trans (Nat.pow_le_pow_right (by omega) hd2)
        omega
      interval_cases y
      · have hd4 : d < 4 := by
          by_contra! hge
          have : 16 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) hge
          omega
        interval_cases d <;> simp at h11
      · have hd3 : d < 3 := by
          by_contra! hge
          have : 27 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide : 0 < 3) hge
          omega
        interval_cases d <;> simp at h11
  rw [hd1, pow_one] at hs
  rwa [hd, hd1, mul_one]

end PowerMinus

theorem Conjectures.Oeis.A232616Conjecture2 : (by
  classical
  exact
    ∀ (x y n m : ℕ) (hx : 1 < x) (hy : 1 < y) (hn : 1 < n) (hm : 1 < m), x ^ n - n = y ^ m ↔ (x = 2 ∧ n = 5 ∧ y = 3 ∧ m = 3) ∨ (x = 2 ∧ n = 7 ∧ y = 11 ∧ m = 2)) := by
  intro x y n m hx hy hn hm
  constructor
  · exact PowerMinus.solve hx hy hn hm
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> decide
