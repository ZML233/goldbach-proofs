import Conjectures.Kourovka.LaurentElementaryGeneration.BoundedPrime

noncomputable section

namespace LaurentSteps.Reduction

open Polynomial

variable {A B : Poly}

theorem Bounded.neg (h : Bounded A B) : Bounded A (-B) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun P => ?_⟩
  simpa only [neg_mul, mul_neg] using hd (-P)

theorem Bounded.combine (h : Bounded A B) (U V : Poly) : Bounded A (A * U + B * V) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun P => ?_⟩
  obtain ⟨Q, R, he, hr⟩ := hd (V * P)
  refine ⟨U * P + Q, R, ?_, hr⟩
  rw [add_mul, mul_assoc B V P, he]
  ring

theorem Bounded.cancel_nat {n : ℕ} (hb : Bounded A (C (n : ℤ))) (hn : n ≠ 0)
    (ha : ∀ (p : ℕ) [Fact p.Prime], A.map (Int.castRingHom (ZMod p)) ≠ 0) :
    Bounded A 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · simpa [h1] using hb
    obtain ⟨p, hp, m, hm⟩ := Nat.exists_prime_and_dvd h1
    have hm0 : m ≠ 0 := by
      intro h0
      exact hn (by rw [hm, h0, mul_zero])
    have hlt : m < n := by
      rw [hm]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hm0)
    have : Fact p.Prime := ⟨hp⟩
    rw [hm, Nat.cast_mul] at hb
    exact ih m hlt (hb.cancel_prime (ha p)) hm0

theorem Bounded.cancel_int {c : ℤ} (hb : Bounded A (C c)) (hc : c ≠ 0)
    (ha : ∀ (p : ℕ) [Fact p.Prime], A.map (Int.castRingHom (ZMod p)) ≠ 0) :
    Bounded A 1 := by
  have h : Bounded A (C (c.natAbs : ℤ)) := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 c with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h, map_neg]
      exact hb.neg
  exact h.cancel_nat (Int.natAbs_ne_zero.mpr hc) ha

/-- Compare the leading terms of a high power of X and its representative. -/
theorem Bounded.monic_of_one (hb : Bounded A 1) (ha : 0 < A.leadingCoeff) : A.Monic := by
  obtain ⟨d, hd⟩ := hb
  obtain ⟨Q, R, he, hr⟩ := hd (X ^ (d + 1))
  rw [one_mul] at he
  have hlt : R.degree < (X ^ (d + 1) : Poly).degree := by
    apply degree_lt_degree
    rw [natDegree_X_pow]
    exact Nat.lt_succ_of_le hr
  have h1 : A.leadingCoeff * Q.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← sub_eq_iff_eq_add.mpr he, leadingCoeff_sub_of_degree_lt hlt]
    exact (monic_X_pow _).leadingCoeff
  have hu : IsUnit A.leadingCoeff := isUnit_iff_dvd_one.mpr ⟨_, h1.symm⟩
  exact (Int.isUnit_iff.mp hu).resolve_right (by omega)

/-- The uniform remainder bound forces a positive leading coefficient to be
one as soon as there is a nonzero constant in the ideal and the pair has
nonzero reduction at every prime. -/
theorem bounded_monic {A B : Poly} (hb : Bounded A B)
    (hn : ∀ (p : ℕ) [Fact p.Prime],
      A.map (Int.castRingHom (ZMod p)) ≠ 0 ∨ B.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hc : ∃ (c : ℤ) (U V : Poly), c ≠ 0 ∧ A * U + B * V = Polynomial.C c)
    (ha : 0 < A.leadingCoeff) : A.Monic := by
  obtain ⟨c, U, V, h0, he⟩ := hc
  have h := hb.combine U V
  rw [he] at h
  have hA (p : ℕ) [Fact p.Prime] := hb.map_left_ne_zero p (hn p)
  exact (h.cancel_int h0 hA).monic_of_one ha

end LaurentSteps.Reduction
