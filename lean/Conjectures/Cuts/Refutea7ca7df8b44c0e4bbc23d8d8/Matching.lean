import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer009
import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.Rows

-- SPDX-License-Identifier: Apache-2.0
-- Adapted for equal odd parts, with a factor at 2 charged separately in each row.
-- Math: ZeHua Lu, Prime divisors of quotients of consecutive products and a problem
-- of Erdős (2026), https://doi.org/10.5281/zenodo.25519038, Sections 4–5.
-- Source: approved Singmaster modules in Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.

/-!
## Short relations between two rows

Specialization to disjoint intervals of equal length of Lu's argument in
section 4.2. Prime powers of the common odd part suffice. The counting and
grouping arguments are adapted from the Apache-2.0 Singmaster library
(famininoo/singmaster-lean d645e6b0d695ce6121d4e5594a84c00d60c6ecdd)
as distributed in the approved modules Outer009 and Outer010.
-/

namespace Paired686
open Singmaster

theorem core_dvd (a k : ℕ) : core a k ∣ a.choose k :=
  ⟨removed a k, (split_core a k).trans (mul_comm _ _)⟩

theorem exact_prime_power_residue {a k t p : ℕ} (hk : 0 < k) (hka : k ≤ a)
    (ht : t ∣ a.choose k) (hp : p ∈ t.primeFactors) :
    a % p ^ t.factorization p < k ∧ p ^ t.factorization p ∣ a - a % p ^ t.factorization p := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have ht0 : t ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.choose_ne_zero hka) ht
  have hd := (hpr.pow_dvd_iff_le_factorization ht0).2 le_rfl
  exact ⟨mod_prime_pow_lt_column hk hka hpr (dvd_trans hd ht), Nat.dvd_sub_mod _⟩

theorem grouped_exact_prime_powers_dvd {a k t j : ℕ} {s : Finset ℕ}
    (hk : 0 < k) (hka : k ≤ a) (ht : t ∣ a.choose k)
    (hs : s ⊆ t.primeFactors) (hj : ∀ p ∈ s, a % p ^ t.factorization p = j) :
    (∏ p ∈ s, p ^ t.factorization p) ∣ a - j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have h₁ := (exact_prime_power_residue hk hka ht (hs (Finset.mem_insert_self p s))).2
    rw [hj p (Finset.mem_insert_self p s)] at h₁
    have h₂ := ih (fun _ h => hs (Finset.mem_insert_of_mem h))
      (fun q h => hj q (Finset.mem_insert_of_mem h))
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ h₁ h₂
    have hcop : ∀ q ∈ s, (p ^ t.factorization p).Coprime (q ^ t.factorization q) := by
      intro q hq
      exact Nat.coprime_pow_primes _ _
        (Nat.prime_of_mem_primeFactors (hs (Finset.mem_insert_self p s)))
        (Nat.prime_of_mem_primeFactors (hs (Finset.mem_insert_of_mem hq)))
        (fun he => hp (he ▸ hq))
    clear h₁ h₂ hs hj hp ih
    induction s using Finset.induction_on with
    | empty => simp
    | @insert q s hq ih =>
      rw [Finset.prod_insert hq]
      exact (hcop q (Finset.mem_insert_self q s)).mul_right
        (ih (fun r hr => hcop r (Finset.mem_insert_of_mem hr)))

theorem exact_mass_bound {b l t B : ℕ} {S : Finset ℕ} (hl : 0 < l) (hlb : l ≤ b)
    (ht : t ∣ b.choose l)
    (h : ∀ p ∈ t.primeFactors, b % p ^ t.factorization p ∈ S ∨ p ^ t.factorization p ≤ B) :
    t ≤ b ^ S.card * B.factorial := by
  classical
  let Q (p : ℕ) := p ^ t.factorization p
  let R (p : ℕ) := b % Q p
  let U := t.primeFactors.filter (fun p => R p ∈ S)
  let V := t.primeFactors.filter (fun p => R p ∉ S)
  have ht0 : t ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.choose_ne_zero hlb) ht
  have hu : ∀ p ∈ U, R p ∈ S := fun _ hp => (Finset.mem_filter.mp hp).2
  have hv : ∀ p ∈ V, p ∈ t.primeFactors ∧ Q p ≤ B := by
    intro p hp
    obtain ⟨hp', hR⟩ := Finset.mem_filter.mp hp
    exact ⟨hp', (h p hp').resolve_left hR⟩
  have hU : (∏ p ∈ U, Q p) ≤ b ^ S.card := by
    rw [← Finset.prod_fiberwise_of_maps_to hu Q, ← Finset.prod_const]
    apply Finset.prod_le_prod
    intro j hj
    let W := U.filter (fun p => R p = j)
    change (∏ p ∈ W, Q p) ≤ b
    by_cases hW : W.Nonempty
    · obtain ⟨p,hp⟩ := hW
      have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hjl : j < l := by
        rw [← (Finset.mem_filter.mp hp).2]
        exact (exact_prime_power_residue hl hlb ht hp').1
      have hd : (∏ p ∈ W, Q p) ∣ b - j :=
        grouped_exact_prime_powers_dvd hl hlb ht
          (fun _ hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
          (fun _ hx => (Finset.mem_filter.mp hx).2)
      exact (Nat.le_of_dvd (by omega) hd).trans (Nat.sub_le _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hW, Finset.prod_empty]
      omega
  have hV : (∏ p ∈ V, Q p) ≤ B.factorial := by
    let f (p : ℕ) := Q p - 1
    have hpos : ∀ p ∈ V, 0 < Q p := fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hv p hp).1).pos _
    have hQ : ∀ p ∈ V, f p + 1 = Q p := fun p hp => by
      have := hpos p hp
      dsimp [f]
      omega
    have hsub : V.image f ⊆ Finset.range B := by
      intro j hj
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
      apply Finset.mem_range.mpr
      have := hQ p hp
      have := (hv p hp).2
      omega
    have hinj : Set.InjOn f ↑V := by
      intro p hp q hq he
      have hp' := Nat.prime_of_mem_primeFactors (hv p hp).1
      have hq' := Nat.prime_of_mem_primeFactors (hv q hq).1
      have hpe : 0 < t.factorization p := by
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hv p hp).1)
      have heq : Q p = Q q := by rw [← hQ p hp, ← hQ q hq, he]
      have hd : p ∣ Q p := by simpa [Q] using (pow_dvd_pow p (show 1 ≤ t.factorization p by omega))
      rw [heq] at hd
      exact (Nat.prime_dvd_prime_iff_eq hp' hq').mp (hp'.dvd_of_dvd_pow hd)
    rw [Nat.factorial_eq_prod_range_add_one]
    calc
      (∏ p ∈ V, Q p) = ∏ p ∈ V, (f p + 1) := Finset.prod_congr rfl hQ |>.symm
      _ = ∏ j ∈ V.image f, (j + 1) := (Finset.prod_image hinj).symm
      _ ≤ ∏ j ∈ Finset.range B, (j + 1) :=
        Nat.le_of_dvd (by positivity) (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hsplit : (∏ p ∈ U, Q p) * (∏ p ∈ V, Q p) = t := by
    dsimp [U,V]
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_primeFactors_pow_factorization ht0).symm
  exact hsplit ▸ Nat.mul_le_mul hU hV

private theorem index_eq_of_half_eq {c d i i' j j' : ℕ}
    (hd : 0 < d) (hcd : d < c)
    (he : (c : ℤ) * ((i' : ℤ) - i) = (d : ℤ) * ((j' : ℤ) - j))
    (hj : j / 2 = j' / 2) : j = j' := by
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have hcdZ : (d : ℤ) < c := by exact_mod_cast hcd
  have hcZ : (0 : ℤ) ≤ c := by linarith
  have hlow : (-1 : ℤ) ≤ (j' : ℤ) - j := by omega
  have hhigh : (j' : ℤ) - j ≤ 1 := by omega
  have h1 := mul_le_mul_of_nonneg_left hlow hdZ.le
  have h2 := mul_le_mul_of_nonneg_left hhigh hdZ.le
  have hi : i = i' := by
    rcases lt_trichotomy i i' with hlt | heq | hgt
    · have hsz : (1 : ℤ) ≤ (i' : ℤ) - i := by omega
      have hh := mul_le_mul_of_nonneg_left hsz hcZ
      linarith
    · exact heq
    · have hsz : (i' : ℤ) - i ≤ -1 := by omega
      have hh := mul_le_mul_of_nonneg_left hsz hcZ
      linarith
  subst i'
  have hzero : (d : ℤ) * ((j' : ℤ) - j) = 0 := by linarith
  rcases mul_eq_zero.mp hzero with hd0 | hdiff
  · omega
  · omega

theorem matched_card_le {a b k c d : ℕ}
    (ha : k ≤ a) (hab : a+k ≤ b)
    (_hc : 0 < c) (hd : 0 < d) (S : Finset ℕ)
    (hs : ∀ j ∈ S, j < k ∧ ∃ i < k, c * (a-i) = d * (b-j)) :
    S.card ≤ k / 2 + 1 := by
  classical
  let f (j : ℕ) : ℕ := if h : j ∈ S then Classical.choose (hs j h).2 else 0
  have hf {j : ℕ} (hj : j ∈ S) : f j < k ∧ c * (a-f j) = d * (b-j) := by
    simpa only [f, dite_eq_left hj] using Classical.choose_spec (hs j hj).2
  have hz {j : ℕ} (hj : j ∈ S) :
      (c : ℤ) * ((a : ℤ) - f j) = (d : ℤ) * ((b : ℤ) - j) := by
    have hfa : f j ≤ a := by have := (hf hj).1; omega
    have hjb : j ≤ b := by have := (hs j hj).1; omega
    rw [← Int.ofNat_sub hfa, ← Int.ofNat_sub hjb]
    exact_mod_cast (hf hj).2
  have hdiff {j j' : ℕ} (hj : j ∈ S) (hj' : j' ∈ S) :
      (c : ℤ) * ((f j' : ℤ) - f j) = (d : ℤ) * ((j' : ℤ) - j) := by
    linarith only [hz hj, hz hj']
  by_cases hgt : d < c
  · have hcard : S.card ≤ (Finset.range (k/2+1)).card := by
      apply Finset.card_le_card_of_injOn (fun j => j / 2)
      · intro j hj
        change j ∈ S at hj
        have := (hs j hj).1
        change j / 2 ∈ Finset.range (k/2+1)
        exact Finset.mem_range.mpr (by omega)
      · intro j hj j' hj' hh
        exact index_eq_of_half_eq hd hgt (hdiff hj hj') hh
    simpa using hcard
  · have hempty : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hi := (hs j hj).1
      have h₁ := Nat.mul_le_mul_right (a-f j) (le_of_not_gt hgt)
      have h₂ := Nat.mul_lt_mul_of_pos_left (by omega : a-f j < b-j) hd
      exact (Nat.ne_of_lt (h₁.trans_lt h₂)) (hf hj).2
    simp [hempty]

theorem large_residue_match {a b k c d C q i j : ℕ}
    (ha : c*a ≤ d*b + C*k) (hb : d*b ≤ c*a + C*k)
    (hi : i < k) (hj : j < k) (hq : (C+c+d)*k < q)
    (hqi : q ∣ a-i) (hqj : q ∣ b-j) : c*(a-i) = d*(b-j) := by
  have h₁ := Nat.mul_le_mul_left c (show i ≤ k by omega)
  have h₂ := Nat.mul_le_mul_left d hj.le
  have h₃ : q ∣ c*(a-i) := dvd_mul_of_dvd_right hqi _
  have h₄ : q ∣ d*(b-j) := dvd_mul_of_dvd_right hqj _
  rw [Nat.add_mul, Nat.add_mul] at hq
  rcases lt_trichotomy (c*(a-i)) (d*(b-j)) with h | h | h
  · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub h₄ h₃)
    rw [Nat.mul_sub,Nat.mul_sub] at hle
    omega
  · exact h
  · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub h₃ h₄)
    rw [Nat.mul_sub,Nat.mul_sub] at hle
    omega

theorem near_direction_bound {a b k t c d C : ℕ}
    (hk : 0 < k) (hak : k ≤ a) (hab : a+k ≤ b)
    (hat : t ∣ a.choose k) (hbt : t ∣ b.choose k) (hc : 0 < c) (hd : 0 < d)
    (ha : c*a ≤ d*b + C*k) (hb : d*b ≤ c*a + C*k) :
    t ≤ b^(k/2+1) * ((C+c+d)*k).factorial := by
  classical
  let S := (Finset.range k).filter (fun j => ∃ i < k, c*(a-i) = d*(b-j))
  have hS : S.card ≤ k/2+1 := by
    apply matched_card_le hak hab hc hd
    intro j hj
    exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩
  refine le_trans (exact_mass_bound (S := S) hk (by omega) hbt ?_)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hS))
  intro p hp
  rcases le_or_gt (p^t.factorization p) ((C+c+d)*k) with h | h
  · exact Or.inr h
  obtain ⟨hi,hqi⟩ := exact_prime_power_residue hk (by omega) hat hp
  obtain ⟨hj,hqj⟩ := exact_prime_power_residue hk (by omega) hbt hp
  exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,
    _,hi,large_residue_match ha hb hi hj h hqi hqj⟩)

end Paired686
