import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Recover the exponents from valuations and use injectivity of natural powers.
Adapted from FcxRecover1, FcxRecover2 and FcxRecover3.
-/

namespace FullCheck

lemma notPP_of_prime {c p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ c) (hnsq : ¬ p ^ 2 ∣ c) :
    ∀ w k : ℕ, 2 ≤ k → w ^ k ≠ c := by
  intro w k hk h
  have hpw : p ∣ w := hp.dvd_of_dvd_pow (h.symm ▸ hdvd)
  obtain ⟨m, rfl⟩ := hpw
  have h2 : p ^ 2 ∣ (p * m) ^ k := by
    rw [mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p hk) _
  exact hnsq (h ▸ h2)

lemma exists_repr {N x a c e : ℕ} (hc2 : 2 ≤ c) (ha : 2 ≤ a)
    (hc : c ^ e = N) (hx : x ^ a = N)
    (hpp : ∀ w k : ℕ, 2 ≤ k → w ^ k ≠ c) : a ∣ e ∧ x = c ^ (e / a) := by
  have h : x ^ a = c ^ e := by rw [hx, hc]
  obtain ⟨w, hw1, hw2⟩ := Nat.exists_eq_pow_of_pow_eq_pow (a := x) (b := c) (m := a) (n := e)
    (Or.inl (by omega : a ≠ 0)) h
  have hk : a / Nat.gcd a e = 1 := by
    rcases Nat.eq_zero_or_pos (a / Nat.gcd a e) with h0 | hpos
    · rw [h0, pow_zero] at hw2
      omega
    · by_contra hne
      have h2 : 2 ≤ a / Nat.gcd a e := by omega
      exact hpp w (a / Nat.gcd a e) h2 hw2.symm
  have hga : Nat.gcd a e = a := by
    have h1 : a / Nat.gcd a e * Nat.gcd a e = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a e)
    rw [hk, one_mul] at h1
    exact h1
  have hae : a ∣ e := by
    rw [← hga]
    exact Nat.gcd_dvd_right a e
  have hw : w = c := by
    rw [hga, Nat.div_self (by omega : 0 < a), pow_one] at hw2
    exact hw2.symm
  refine ⟨hae, ?_⟩
  rw [hw, hga] at hw1
  exact hw1

lemma dvd_prime_eq {p a : ℕ} (hp : Nat.Prime p) (ha : 2 ≤ a) (h : a ∣ p) : a = p := by
  rcases hp.eq_one_or_self_of_dvd a h with h1 | h1
  · omega
  · exact h1

lemma dvd4 {a : ℕ} (ha : 2 ≤ a) (h : a ∣ 4) : a = 2 ∨ a = 4 := by
  have hle : a ≤ 4 := Nat.le_of_dvd (by norm_num) h
  have hc : a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases hc with h1 | h1 | h1
  · left; exact h1
  · rw [h1] at h; norm_num at h
  · right; exact h1

lemma dvd8 {a : ℕ} (ha : 2 ≤ a) (h : a ∣ 8) : a = 2 ∨ a = 4 ∨ a = 8 := by
  have hle : a ≤ 8 := Nat.le_of_dvd (by norm_num) h
  have hc : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
  rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1
  · left; exact h1
  · rw [h1] at h; norm_num at h
  · right; left; exact h1
  · rw [h1] at h; norm_num at h
  · rw [h1] at h; norm_num at h
  · rw [h1] at h; norm_num at h
  · right; right; exact h1

lemma dvd9 {a : ℕ} (ha : 2 ≤ a) (h : a ∣ 9) : a = 3 ∨ a = 9 := by
  have hle : a ≤ 9 := Nat.le_of_dvd (by norm_num) h
  have hc : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by omega
  rcases hc with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · rw [h1] at h; norm_num at h
  · left; exact h1
  · rw [h1] at h; norm_num at h
  · rw [h1] at h; norm_num at h
  · rw [h1] at h; norm_num at h
  · rw [h1] at h; norm_num at h
  · rw [h1] at h; norm_num at h
  · right; exact h1

theorem recover1 : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    ∀ x a y b z c : ℕ, sol x a y b z c → (x^a,y^b,z^c) ∈ ({(32, 49, 81),(169, 343, 512),(128, 4913, 5041),(243, 14641, 14884)} : Finset (ℕ × ℕ × ℕ)) →
    (x,a,y,b,z,c) ∈ ({(2, 5, 7, 2, 3, 4),(13, 2, 7, 3, 2, 9),(2, 7, 17, 3, 71, 2),(3, 5, 11, 4, 122, 2)} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))) := by
  dsimp only
  rintro x a y b z c ⟨hx0, hy0, hz0, ha, hb, hc, hh, hcop, hle, heq⟩ hmem
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with h | h | h | h
  · obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨hda, hxa⟩ := exists_repr (c := 2) (N := 32) (e := 5) (by norm_num) ha (by norm_num) h1
      (notPP_of_prime (p := 2) (c := 2) (by norm_num) (by norm_num) (by norm_num))
    have hae : a = 5 := dvd_prime_eq (by norm_num) ha hda
    subst hae
    obtain ⟨hdb, hxb⟩ := exists_repr (c := 7) (N := 49) (e := 2) (by norm_num) hb (by norm_num) h2
      (notPP_of_prime (p := 7) (c := 7) (by norm_num) (by norm_num) (by norm_num))
    have hbe : b = 2 := dvd_prime_eq (by norm_num) hb hdb
    subst hbe
    obtain ⟨hdc, hxc⟩ := exists_repr (c := 3) (N := 81) (e := 4) (by norm_num) hc (by norm_num) h3
      (notPP_of_prime (p := 3) (c := 3) (by norm_num) (by norm_num) (by norm_num))
    rcases dvd4 hc hdc with rfl | rfl
    · norm_num at hxa hxb hxc hh
    · norm_num at hxa hxb hxc hh
      subst hxa; subst hxb; subst hxc
      decide
  · obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨hda, hxa⟩ := exists_repr (c := 13) (N := 169) (e := 2) (by norm_num) ha (by norm_num) h1
      (notPP_of_prime (p := 13) (c := 13) (by norm_num) (by norm_num) (by norm_num))
    have hae : a = 2 := dvd_prime_eq (by norm_num) ha hda
    subst hae
    obtain ⟨hdb, hxb⟩ := exists_repr (c := 7) (N := 343) (e := 3) (by norm_num) hb (by norm_num) h2
      (notPP_of_prime (p := 7) (c := 7) (by norm_num) (by norm_num) (by norm_num))
    have hbe : b = 3 := dvd_prime_eq (by norm_num) hb hdb
    subst hbe
    obtain ⟨hdc, hxc⟩ := exists_repr (c := 2) (N := 512) (e := 9) (by norm_num) hc (by norm_num) h3
      (notPP_of_prime (p := 2) (c := 2) (by norm_num) (by norm_num) (by norm_num))
    rcases dvd9 hc hdc with rfl | rfl
    · norm_num at hxa hxb hxc hh
    · norm_num at hxa hxb hxc hh
      subst hxa; subst hxb; subst hxc
      decide
  · obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨hda, hxa⟩ := exists_repr (c := 2) (N := 128) (e := 7) (by norm_num) ha (by norm_num) h1
      (notPP_of_prime (p := 2) (c := 2) (by norm_num) (by norm_num) (by norm_num))
    have hae : a = 7 := dvd_prime_eq (by norm_num) ha hda
    subst hae
    obtain ⟨hdb, hxb⟩ := exists_repr (c := 17) (N := 4913) (e := 3) (by norm_num) hb (by norm_num) h2
      (notPP_of_prime (p := 17) (c := 17) (by norm_num) (by norm_num) (by norm_num))
    have hbe : b = 3 := dvd_prime_eq (by norm_num) hb hdb
    subst hbe
    obtain ⟨hdc, hxc⟩ := exists_repr (c := 71) (N := 5041) (e := 2) (by norm_num) hc (by norm_num) h3
      (notPP_of_prime (p := 71) (c := 71) (by norm_num) (by norm_num) (by norm_num))
    have hce : c = 2 := dvd_prime_eq (by norm_num) hc hdc
    subst hce
    norm_num at hxa hxb hxc hh
    subst hxa; subst hxb; subst hxc
    decide
  · obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨hda, hxa⟩ := exists_repr (c := 3) (N := 243) (e := 5) (by norm_num) ha (by norm_num) h1
      (notPP_of_prime (p := 3) (c := 3) (by norm_num) (by norm_num) (by norm_num))
    have hae : a = 5 := dvd_prime_eq (by norm_num) ha hda
    subst hae
    obtain ⟨hdb, hxb⟩ := exists_repr (c := 11) (N := 14641) (e := 4) (by norm_num) hb (by norm_num) h2
      (notPP_of_prime (p := 11) (c := 11) (by norm_num) (by norm_num) (by norm_num))
    obtain ⟨hdc, hxc⟩ := exists_repr (c := 122) (N := 14884) (e := 2) (by norm_num) hc (by norm_num) h3
      (notPP_of_prime (p := 2) (c := 122) (by norm_num) (by norm_num) (by norm_num))
    have hce : c = 2 := dvd_prime_eq (by norm_num) hc hdc
    subst hce
    rcases dvd4 hb hdb with rfl | rfl
    · norm_num at hxa hxb hxc hh
    · norm_num at hxa hxb hxc hh
      subst hxa; subst hxb; subst hxc
      decide

theorem recover2 : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    ∀ x a y b z c : ℕ, sol x a y b z c → (x^a,y^b,z^c) ∈ ({(410338673, 443688652450511, 443689062789184),(2827145944, 4899400744681, 4902227890625)} : Finset (ℕ × ℕ × ℕ)) →
    (x,a,y,b,z,c) ∈ ({(17, 7, 76271, 3, 21063928, 2),(1414, 3, 2213459, 2, 65, 7)} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))) := by
  have expDvd (x i n p k : ℕ) (e : x^i = n) (h : n ≠ 0) (hp : p.Prime)
      (hl : p^k ∣ n) (hu : ¬ p^(k+1) ∣ n) : i ∣ k := by
    have le := (hp.pow_dvd_iff_le_factorization h).mp hl
    have lt := mt (hp.pow_dvd_iff_le_factorization h).mpr hu
    have eq : n.factorization p = k := by omega
    rw [← e, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at eq
    exact ⟨x.factorization p, eq.symm⟩
  intro sol x a y b z c hs ht
  obtain ⟨_, _, _, ha, hb, hc, hyp, _⟩ := hs
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
  rcases ht with ⟨ex, ey, ez⟩ | ⟨ex, ey, ez⟩
  · have da := expDvd x a _ 17 7 ex (by decide) (by norm_num) (by decide) (by decide)
    have va := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp da).resolve_left (by omega)
    subst a
    have hx : x = 17 := (Nat.pow_left_inj (by decide : 7 ≠ 0)).mp (ex.trans (by decide))
    subst x
    have db := expDvd y b _ 13 3 ey (by decide) (by norm_num) (by decide) (by decide)
    have vb := ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp db).resolve_left (by omega)
    subst b
    have hy : y = 76271 := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (ey.trans (by decide))
    subst y
    have dc := expDvd z c _ 79 2 ez (by decide) (by norm_num) (by decide) (by decide)
    have vc := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp dc).resolve_left (by omega)
    subst c
    have hz : z = 21063928 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (ez.trans (by decide))
    subst z
    decide
  · have da := expDvd x a _ 2 3 ex (by decide) (by norm_num) (by decide) (by decide)
    have va := ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp da).resolve_left (by omega)
    subst a
    have hx : x = 1414 := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (ex.trans (by decide))
    subst x
    have db := expDvd y b _ 479 2 ey (by decide) (by norm_num) (by decide) (by decide)
    have vb := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp db).resolve_left (by omega)
    subst b
    have hy : y = 2213459 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (ey.trans (by decide))
    subst y
    have dc := expDvd z c _ 5 7 ez (by decide) (by norm_num) (by decide) (by decide)
    have vc := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp dc).resolve_left (by omega)
    subst c
    have hz : z = 65 := (Nat.pow_left_inj (by decide : 7 ≠ 0)).mp (ez.trans (by decide))
    subst z
    decide

theorem recover3 : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    ∀ x a y b z c : ℕ, sol x a y b z c → (x^a,y^b,z^c) ∈ ({(794537372728, 234466010672089, 235260548044817),(11688200277601, 890888060733048, 902576261010649),(1406408618241, 2399506333156, 3805914951397)} : Finset (ℕ × ℕ × ℕ)) →
    (x,a,y,b,z,c) ∈ ({(9262, 3, 15312283, 2, 113, 7),(43, 8, 96222, 3, 30042907, 2),(33, 8, 1549034, 2, 15613, 3)} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))) := by
  have expDvd (x i n p k : ℕ) (e : x^i = n) (h : n ≠ 0) (hp : p.Prime)
      (hl : p^k ∣ n) (hu : ¬ p^(k+1) ∣ n) : i ∣ k := by
    have le := (hp.pow_dvd_iff_le_factorization h).mp hl
    have lt := mt (hp.pow_dvd_iff_le_factorization h).mpr hu
    have eq : n.factorization p = k := by omega
    rw [← e, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at eq
    exact ⟨x.factorization p, eq.symm⟩
  intro sol x a y b z c hs ht
  obtain ⟨_, _, _, ha, hb, hc, hyp, _⟩ := hs
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
  rcases ht with ⟨ex, ey, ez⟩ | ⟨ex, ey, ez⟩ | ⟨ex, ey, ez⟩
  · have da := expDvd x a _ 2 3 ex (by decide) (by norm_num) (by decide) (by decide)
    have va := ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp da).resolve_left (by omega)
    subst a
    have hx : x = 9262 := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (ex.trans (by decide))
    subst x
    have db := expDvd y b _ 7 2 ey (by decide) (by norm_num) (by decide) (by decide)
    have vb := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp db).resolve_left (by omega)
    subst b
    have hy : y = 15312283 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (ey.trans (by decide))
    subst y
    have dc := expDvd z c _ 113 7 ez (by decide) (by norm_num) (by decide) (by decide)
    have vc := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp dc).resolve_left (by omega)
    subst c
    have hz : z = 113 := (Nat.pow_left_inj (by decide : 7 ≠ 0)).mp (ez.trans (by decide))
    subst z
    decide
  · have db := expDvd y b _ 2 3 ey (by decide) (by norm_num) (by decide) (by decide)
    have vb := ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp db).resolve_left (by omega)
    subst b
    have hy : y = 96222 := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (ey.trans (by decide))
    subst y
    have dc := expDvd z c _ 109 2 ez (by decide) (by norm_num) (by decide) (by decide)
    have vc := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp dc).resolve_left (by omega)
    subst c
    have hz : z = 30042907 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (ez.trans (by decide))
    subst z
    have da := expDvd x a _ 43 8 ex (by decide) (by norm_num) (by decide) (by decide)
    have va : a = 8 := by
      have hi := Nat.le_of_dvd (by decide : 0 < 8) da
      interval_cases a <;> first | rfl | exact absurd da (by decide) | exact absurd hyp (by decide)
    subst a
    have hx : x = 43 := (Nat.pow_left_inj (by decide : 8 ≠ 0)).mp (ex.trans (by decide))
    subst x
    decide
  · have db := expDvd y b _ 2 2 ey (by decide) (by norm_num) (by decide) (by decide)
    have vb := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp db).resolve_left (by omega)
    subst b
    have hy : y = 1549034 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (ey.trans (by decide))
    subst y
    have dc := expDvd z c _ 13 3 ez (by decide) (by norm_num) (by decide) (by decide)
    have vc := ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp dc).resolve_left (by omega)
    subst c
    have hz : z = 15613 := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (ez.trans (by decide))
    subst z
    have da := expDvd x a _ 3 8 ex (by decide) (by norm_num) (by decide) (by decide)
    have va : a = 8 := by
      have hi := Nat.le_of_dvd (by decide : 0 < 8) da
      interval_cases a <;> first | rfl | exact absurd da (by decide) | exact absurd hyp (by decide)
    subst a
    have hx : x = 33 := (Nat.pow_left_inj (by decide : 8 ≠ 0)).mp (ex.trans (by decide))
    subst x
    decide

end FullCheck
