import Conjectures.Oeis.A232616Conjecture3.Elementary
import Conjectures.Oeis.A232616Conjecture3.Finite
import Conjectures.Oeis.A232616Conjecture3.Golden
import Conjectures.Oeis.A232616Conjecture3.Heights
import Conjectures.Oeis.A232616Conjecture3.MinusHeight
import Conjectures.Oeis.A232616Conjecture3.Mordell
import Conjectures.Oeis.A232616Conjecture3.Wheels

-- SPDX-License-Identifier: Apache-2.0
-- For OeisA232616.conjecture_3, The Formal Conjectures Authors.

/-!
# OEIS A232616, power plus exponent

We reduce the exponent on the right to a prime. When it is 2, the
Mordell and golden-ratio arguments treat n = 3 and 5, and a conjugate
pair gives height bounds for odd n ≥ 7. For prime exponents ≥ 3,
we use the quadratic norm for n = 2, a factorization for n = 4 and
sixth-degree height estimates for the other cases. All bounded
searches have explicit certificates checked by the kernel.
-/

namespace PowerPlus

variable {x y n m : ℕ}

private lemma no_square (hx : 1 < x) (hy : 1 < y) (hn : 1 < n)
    (he : x^n+n = y^2) : False := by
  rcases Nat.even_or_odd n with hv|ho
  · exact even_square hx hn hv he
  have hn' := Nat.odd_iff.mp ho
  by_cases h3 : n = 3
  · subst n
    exact no_mordell_three hx he
  by_cases h5 : n = 5
  · subst n
    exact Golden.no_five hx (Square.five hx hy he) he
  by_cases h7 : n = 7
  · subst n
    exact Wheel.W7_2_7_0.exclude (B := y) hx (Square.seven hx hy he) he
  obtain ⟨hmax,hpow⟩ := Square.large hx hy (by omega) ho he
  by_cases h9 : n = 9
  · subst n
    refine Wheel.W9_2_9_0.exclude (B := y) hx ?_ he
    by_contra! hb
    exact (by decide +kernel : ¬ ((8388608^9)^17 ≤ 2^1980 * 9^350))
      ((Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _).trans hpow)
  by_cases h11 : n = 11
  · subst n
    refine Wheel.W11_2_11_0.exclude (B := y) hx ?_ he
    by_contra! hb
    exact (by decide +kernel : ¬ ((262144^11)^17 ≤ 2^1980 * 11^350))
      ((Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _).trans hpow)
  by_cases h13 : n = 13
  · subst n
    refine Wheel.W13_2_13_0.exclude (B := y) hx ?_ he
    by_contra! hb
    exact (by decide +kernel : ¬ ((131072^13)^17 ≤ 2^1980 * 13^350))
      ((Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _).trans hpow)

  exact Finite.square hx (by omega) ho hmax hpow he

private lemma no_cube_high (hx : 1 < x) (hy : 1 < y) (hn : 6 ≤ n)
    (he : x^n+n = y^3) : False := by
  by_cases h8 : n = 8
  · subst n
    have hu := Six.low (Or.inr rfl) hx hy le_rfl he
    refine Wheel.W8_3_8_0.exclude (B := y) hx ?_ he
    by_contra! hb
    exact (by decide : ¬ (67108864^8 ≤ 2^130 * 8^25)) ((Nat.pow_le_pow_left hb _).trans hu)
  obtain ⟨hmax,hpow⟩ := Six.high hx hy hn (fun ht => (h8 ht).elim) le_rfl he
  by_cases h6 : n = 6
  · subst n
    refine Wheel.W6_3_6_0.exclude (B := y) hx ?_ he
    by_contra! hb
    exact (by decide : ¬ ((262144^6)^2 ≤ 2^130 * 6^25))
      ((Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _).trans hpow)
  by_cases h7 : n = 7
  · subst n
    refine Wheel.W7_3_7_0.exclude (B := y) hx ?_ he
    by_contra! hb
    exact (by decide : ¬ ((65536^7)^2 ≤ 2^130 * 7^25))
      ((Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _).trans hpow)
  exact Finite.cube hx (by omega) hmax hpow he

private lemma no_high (hx : 1 < x) (hy : 1 < y) (hn : 6 ≤ n)
    (hm : m = 3 ∨ m = 5 ∨ m = 7 ∨ 11 ≤ m) (he : x^n+n = y^m) : False := by
  rcases hm with rfl|hm
  · exact no_cube_high hx hy hn he
  have h8 (h : n = 8) : Odd x := by
    subst n
    apply Nat.not_even_iff_odd.mp
    intro hv
    have := (Six.eight_even hx hy (by omega) hv he).1
    omega
  obtain ⟨hmax,hpow⟩ := Six.higher hx hy hn h8 (by omega) he
  exact Finite.high hx hy hn hm hmax hpow he

private lemma no_five (hx : 1 < x) (hy : 1 < y)
    (hm : m = 3 ∨ m = 5 ∨ m = 7 ∨ 11 ≤ m) (he : x^5+5 = y^m) : False := by
  rcases hm with rfl|rfl|hm
  · have hu := Six.low (Or.inl rfl) hx hy le_rfl he
    refine Wheel.W5_3_5_0.exclude (B := y) hx ?_ he
    by_contra! hb
    exact (by decide : ¬ (274877906944^5 ≤ 2^130 * 5^25)) ((Nat.pow_le_pow_left hb _).trans hu)
  · exact gap_equal hx (by decide) he
  · exact Finite.five hy (by omega) (Six.swapped hx hy (Or.inr rfl) (by omega) he) he

private lemma solve_three (hx : 1 < x) (hy : 1 < y)
    (hm : m = 3 ∨ m = 5 ∨ m = 7 ∨ 11 ≤ m) (he : x^3+3 = y^m) :
    x = 5 ∧ y = 2 ∧ m = 7 := by
  rcases hm with rfl|rfl|hm
  · exact (gap_equal hx (by decide) he).elim
  · exact (Wheel.W5_3_0_3.exclude (B := x) hy (Six.three_five hx hy he) he.symm).elim
  · exact Finite.three hy (by omega) (Six.swapped hx hy (Or.inl rfl) (by omega) he) he

private lemma solve_two (hy : 1 < y) (hp : m.Prime)
    (hm : m = 3 ∨ m = 5 ∨ m = 7 ∨ 11 ≤ m) (he : x^2+2 = y^m) :
    x = 5 ∧ y = 3 ∧ m = 3 := by
  by_cases h11 : 11 ≤ m
  · obtain ⟨hxo,hyo⟩ := MinusTwo.odd_bases hp.one_lt he
    have hy3 : 3 ≤ y := by have := Nat.odd_iff.mp hyo; omega
    have hi := MinusTwo.Height.bound hp h11 hy3 hxo hyo (by exact_mod_cast he)
    exact (Finite.minus hy h11 hi he).elim
  · exact MinusTwo.small (by omega) he

theorem solve_prime (hx : 1 < x) (hy : 1 < y) (hn : 1 < n) (hp : m.Prime)
    (he : x^n+n = y^m) :
    (x = 5 ∧ n = 2 ∧ y = 3 ∧ m = 3) ∨ (x = 5 ∧ n = 3 ∧ y = 2 ∧ m = 7) := by
  by_cases h2 : m = 2
  · subst m
    exact (no_square hx hy hn he).elim
  have hm : m = 3 ∨ m = 5 ∨ m = 7 ∨ 11 ≤ m := by
    by_cases h : 11 ≤ m
    · exact Or.inr (Or.inr (Or.inr h))
    have hh := (by decide +kernel : ∀ k : Fin 11, k.val.Prime →
      k.val = 2 ∨ k.val = 3 ∨ k.val = 5 ∨ k.val = 7) ⟨m,by omega⟩ hp
    exact (hh.resolve_left h2).imp_right (fun h => h.imp_right Or.inl)
  by_cases h2' : n = 2
  · subst n
    obtain ⟨h1,h2',h3⟩ := solve_two hy hp hm he
    exact Or.inl ⟨h1,rfl,h2',h3⟩
  by_cases h3 : n = 3
  · subst n
    obtain ⟨h1,h3',h4⟩ := solve_three hx hy hm he
    exact Or.inr ⟨h1,rfl,h3',h4⟩
  by_cases h4 : n = 4
  · subst n
    exact (fourth hx (by omega) he).elim
  by_cases h5 : n = 5
  · subst n
    exact (no_five hx hy hm he).elim
  exact (no_high hx hy (by omega) hm he).elim

theorem solve (hx : 1 < x) (hy : 1 < y) (hn : 1 < n) (hm : 1 < m)
    (he : x^n+n = y^m) :
    (x = 5 ∧ n = 2 ∧ y = 3 ∧ m = 3) ∨ (x = 5 ∧ n = 3 ∧ y = 2 ∧ m = 7) := by
  obtain ⟨p,hp,d,hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hd0 : 1 ≤ d := by
    by_contra! h
    rw [show d = 0 by omega,mul_zero] at hd
    omega
  have hy' : 1 < y^d := hy.trans_le (Nat.le_self_pow (by omega) y)
  have he' : x^n+n = (y^d)^p := by rw [← pow_mul,mul_comm d p,← hd,he]
  have hs := solve_prime hx hy' hn hp he'
  have hd1 : d = 1 := by
    by_contra! h
    have hh : 4 ≤ y^d :=
      (Nat.pow_le_pow_left hy 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  rw [hd1,pow_one] at hs
  rwa [hd,hd1,mul_one]

end PowerPlus

theorem Conjectures.Oeis.A232616Conjecture3 : (by
  classical
  exact
    ∀ (x y n m : ℕ) (hx : 1 < x) (hy : 1 < y) (hn : 1 < n) (hm : 1 < m), x ^ n + n = y ^ m ↔ (x = 5 ∧ n = 2 ∧ y = 3 ∧ m = 3) ∨ (x = 5 ∧ n = 3 ∧ y = 2 ∧ m = 7)) := by
  intro x y n m hx hy hn hm
  constructor
  · exact PowerPlus.solve hx hy hn hm
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) <;> decide
