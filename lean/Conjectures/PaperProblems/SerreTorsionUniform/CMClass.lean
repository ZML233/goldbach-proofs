import Mathlib
import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic

/-
SPDX-License-Identifier: Apache-2.0
This proof uses the Serre uniformity library adapted from lsernau/abc-lean
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Copyright 2026 Anthropic, PBC. Proof by Alpöge et al. with Claude,
rewritten by Luke Sernau with Claude. Additional arguments for the rational
complex multiplication case and the task statement are supplied here.
Licensed under the Apache License, Version 2.0. See the root file
for the full license, notices and Mathlib credits.
-/

namespace CMJ

def discriminants : Finset ℕ :=
  {3,4,7,8,11,12,16,19,27,28,43,67,163}

def Primitive (a b c : ℤ) : Prop := Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1

def Good (d : ℕ) : Prop :=
  ∀ a b c : ℤ, 1 < a → 4*a*c = b^2 + d → Primitive a b c → (d : ℤ) ≤ 4*a

variable {d p m : ℕ}

theorem Good.test (h : Good d) {a b c : ℕ} (ha : 1 < a)
    (he : 4*a*c = b^2+d) (hc : a.Coprime c) : d ≤ 4*a := by
  have ht : Primitive a b c := by
    simp only [Primitive, Int.natAbs_natCast]
    exact Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left _ _) hc
  exact_mod_cast h a b c (by exact_mod_cast ha) (by exact_mod_cast he) ht

theorem Good.uniqueReduced (h : Good d) (hd : 3 ≤ d) (hmod : d % 4 = 0 ∨ d % 4 = 3) :
    ∃! t, HeegnerForm.Reduced d t := by
  let u : ℤ × ℤ × ℤ := (1, ↑(d % 2), ↑((d + 1) / 4))
  refine ⟨u, ?_, ?_⟩
  · simp only [u, HeegnerForm.Reduced, Int.natAbs_one, Nat.gcd_one_left]
    rcases hmod with hm|hm
    · rw [show d % 2 = 0 by omega]
      norm_num
      omega
    · rw [show d % 2 = 1 by omega]
      norm_num
      omega
  · rintro ⟨a,b,c⟩ ⟨ha,hc,hprim,hdisc,hba,hab,hac,_⟩
    dsimp only at *
    have ha1 : a = 1 := by
      by_contra hne
      have hle := h a b c (by omega) (by omega) hprim
      have hsq : b^2 ≤ a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ a + b by omega)]
      have hge : 2 ≤ a := by omega
      nlinarith [mul_le_mul_of_nonneg_left hac ha.le, mul_le_mul_of_nonneg_right hge ha.le]
    subst a
    have hb : b = 0 ∨ b = 1 := by omega
    simp only [u, Prod.mk.injEq]
    rcases hb with rfl|rfl <;> norm_num at * <;> omega

theorem Good.squared (h : Good (p^2*m)) (hp : p.Prime) {b c : ℕ}
    (he : 4*c = b^2 + m) (hc : ¬p ∣ c) : m ≤ 4 := by
  have hle := h.test (a := p^2) (b := p*b) (c := c) (by nlinarith [hp.two_le])
    (by linear_combination p^2 * he) ((hp.coprime_iff_not_dvd.mpr hc).pow_left 2)
  rw [mul_comm 4] at hle
  exact Nat.le_of_mul_le_mul_left hle (pow_pos hp.pos 2)

theorem Good.two_odd_case (h : Good (2^2*m)) (hm : m % 8 = 7) : m = 7 := by
  by_cases h16 : m % 16 = 7
  · have le := h.test (a := 8) (b := 2) (c := (m+1)/8) (by decide)
      (by norm_num; omega)
      ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ (m+1)/8)).pow_left 3)
    norm_num at le
    omega
  · have le := h.test (a := 8) (b := 6) (c := (m+9)/8) (by decide)
      (by norm_num; omega)
      ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ (m+9)/8)).pow_left 3)
    norm_num at le
    omega

theorem Good.squared_cases (h : Good (p^2*m)) (hp : p.Prime)
    (hmod : m % 4 = 0 ∨ m % 4 = 3) : m ≤ 4 ∨ (p = 2 ∧ m = 7) := by
  rcases hmod with h0|h3
  · left
    by_cases hpc : p ∣ m/4
    · have hpc' : ¬p ∣ m/4+1 := by
        intro h'
        exact hp.not_dvd_one (by simpa using Nat.dvd_sub h' hpc)
      exact h.squared hp (b := 2) (by norm_num; omega) hpc'
    · exact h.squared hp (b := 0) (by norm_num; omega) hpc
  · by_cases hpc : p ∣ (m+1)/4
    · by_cases hpc' : p ∣ (m+1)/4 + 2
      · have hp2 : p ∣ 2 := by simpa using Nat.dvd_sub hpc' hpc
        have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
        subst p
        exact .inr ⟨rfl, h.two_odd_case (by omega)⟩
      · exact .inl (h.squared hp (b := 3) (by norm_num; omega) hpc')
    · exact .inl (h.squared hp (b := 1) (by norm_num; omega) hpc)

theorem odd_sq_mod_eight (hp : p % 2 = 1) : p^2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have h : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases h with h|h|h|h <;> rw [h]

theorem Good.squared_mem (h : Good (p^2*m)) (hp : p.Prime)
    (hm : 0 < m) (hmod : m % 4 = 0 ∨ m % 4 = 3) : p^2*m ∈ discriminants := by
  rcases h.squared_cases hp hmod with small|⟨rfl, rfl⟩
  · have h34 : m = 3 ∨ m = 4 := by omega
    rcases hp.eq_two_or_odd with htwo|hodd
    · subst p
      rcases h34 with rfl|rfl <;> decide
    have h8 := odd_sq_mod_eight hodd
    have h2 : 3 ≤ p := by have := hp.two_le; omega
    rcases h34 with rfl|rfl
    · by_cases h3 : p = 3
      · subst p
        decide
      have n3 : ¬3 ∣ p^2 := fun hdvd =>
        h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
          (Nat.prime_three.dvd_of_dvd_pow hdvd)).symm
      have le := h.test (a := 3) (b := 3) (c := (p^2+3)/4) (by decide)
        (by norm_num; omega) (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega))
      exfalso
      nlinarith
    · have le := h.test (a := 2) (b := 2) (c := (p^2+1)/2) (by decide)
        (by norm_num; omega) (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
      exfalso
      nlinarith
  · decide

theorem Good.mem (h : Good d) (hd : 3 ≤ d) (hmod : d % 4 = 0 ∨ d % 4 = 3) :
    d ∈ discriminants := by
  have fundamental (hf : (d % 4 = 3 ∧ Squarefree d) ∨
      ∃ m : ℕ, d = 4*m ∧ (m % 4 = 1 ∨ m % 4 = 2) ∧ Squarefree m) : d ∈ discriminants := by
    exact (by decide :
      ({3,4,7,8,11,19,43,67,163} : Finset ℕ) ⊆ discriminants)
        ((HeegnerForm.classification d hd hf).mp (h.uniqueReduced hd hmod))
  rcases hmod with h0|h3
  · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
    by_cases hm : m % 4 = 0 ∨ m % 4 = 3
    · exact h.squared_mem Nat.prime_two (by omega) hm
    by_cases sq : Squarefree m
    · exact fundamental (.inr ⟨m,rfl,by omega,sq⟩)
    rw [Nat.squarefree_iff_prime_squarefree] at sq
    push Not at sq
    obtain ⟨p,hp,r,hpr⟩ := sq
    have er : 4*m = p^2*(4*r) := by rw [hpr]; ring
    rw [er] at h ⊢
    exact h.squared_mem hp (Nat.pos_of_mul_pos_left (by omega : 0 < p^2 * (4*r)))
      (.inl (by omega))
  · by_cases sq : Squarefree d
    · exact fundamental (.inl ⟨h3,sq⟩)
    rw [Nat.squarefree_iff_prime_squarefree] at sq
    push Not at sq
    obtain ⟨p,hp,m,he⟩ := sq
    rw [← sq] at he
    rw [he] at h hd h3 ⊢
    have hm : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < p^2*m)
    rcases hp.eq_two_or_odd with rfl|odd
    · norm_num at h3
    · have hp4 : p^2 % 4 = 1 := by have := odd_sq_mod_eight odd; omega
      rw [Nat.mul_mod, hp4, one_mul, Nat.mod_mod] at h3
      exact h.squared_mem hp hm (.inr h3)

end CMJ
