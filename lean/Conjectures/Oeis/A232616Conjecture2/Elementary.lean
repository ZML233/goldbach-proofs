import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.Tactic

-- SPDX-License-Identifier: Apache-2.0
-- For OeisA232616.conjecture_2, The Formal Conjectures Authors.
-- Elementary cases for x^n - n = y^m:
--   even n with m = 2, n = 3 with m = 2, n = 5 with m = 2 (via Z[sqrt(-5)]),
--   n = m >= 3, n = 4 with m >= 3, and n = 6 with m = 3.

namespace PowerMinus

private lemma n_lt_pow_base {x n : ℕ} (hx : 1 < x) : n < x ^ n :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hx n)

lemma sub_eq_iff_add_eq {x y n m : ℕ} (hx : 1 < x) :
    x ^ n - n = y ^ m ↔ y ^ m + n = x ^ n := by
  have hlt := n_lt_pow_base (n := n) hx
  omega

theorem even_square {x y n : ℕ} (hx : 1 < x) (hn : 1 < n) (heven : Even n)
    (he : x ^ n - n = y ^ 2) : False := by
  obtain ⟨k, rfl⟩ := heven
  have hk : 1 ≤ k := by omega
  have hadd : y ^ 2 + (k + k) = x ^ (k + k) := (sub_eq_iff_add_eq hx).mp he
  have hsq : x ^ (k + k) = (x ^ k) ^ 2 := by rw [← pow_mul, mul_two]
  rw [hsq] at hadd
  have hylt : y < x ^ k := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  by_cases hk1 : k = 1
  · subst k
    rw [pow_one] at hylt hadd
    have hy1 : 1 ≤ y := by nlinarith
    have h2 : (x - y) * (x + y) = 2 := by
      have : x ^ 2 - y ^ 2 = 2 := by omega
      zify [hylt.le] at this ⊢
      nlinarith
    have hxpy : 3 ≤ x + y := by omega
    have hxm : 1 ≤ x - y := by omega
    nlinarith
  by_cases hk2 : k = 2
  · subst k
    have h4 : (x ^ 2 - y) * (x ^ 2 + y) = 4 := by
      have : (x ^ 2) ^ 2 - y ^ 2 = 4 := by omega
      zify [hylt.le] at this ⊢
      nlinarith
    have hxm : 1 ≤ x ^ 2 - y := by omega
    have hxp : 5 ≤ x ^ 2 + y := by nlinarith
    nlinarith
  have hk3 : 3 ≤ k := by omega
  have h2k : k + k < 2 * x ^ k - 1 := by
    have hpow : 2 ^ k ≤ x ^ k := Nat.pow_le_pow_left hx k
    have hlin : k + 1 < 2 ^ k := by
      clear hadd hsq hylt hpow hx he hk1 hk2 hk
      induction hk3 with
      | refl => decide
      | @step j hj ih =>
        change 3 ≤ j at hj
        have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
        rw [pow_succ]; omega
    omega
  have hge : y ≤ x ^ k - 1 := by omega
  have hsq2 : y ^ 2 ≤ (x ^ k - 1) ^ 2 := Nat.pow_le_pow_left hge 2
  have hxp : 1 ≤ x ^ k := Nat.one_le_pow k x (by omega)
  have hexp : (x ^ k - 1) ^ 2 + (2 * x ^ k - 1) = (x ^ k) ^ 2 := by
    zify [hxp, show 1 ≤ 2 * x ^ k by omega]; ring
  omega

theorem gap_equal {x y n : ℕ} (hx : 1 < x) (hy : 1 < y) (hn : 3 ≤ n)
    (he : x ^ n - n = y ^ n) : False := by
  have hadd : y ^ n + n = x ^ n := (sub_eq_iff_add_eq hx).mp he
  have hlt : y < x := by
    by_contra! h
    have := Nat.pow_le_pow_left h n
    omega
  have h1 : (y + 1) ^ n ≤ x ^ n := Nat.pow_le_pow_left hlt n
  have h2 : y ^ n + n * y ^ (n - 1) < (y + 1) ^ n := by
    have haux : ∀ k : ℕ, 2 ≤ k → y ^ k + k * y ^ (k - 1) < (y + 1) ^ k := by
      intro k hk
      induction hk with
      | refl => norm_num; nlinarith
      | @step j hj ih =>
        change 2 ≤ j at hj
        have hstep : y ^ (j + 1) + (j + 1) * y ^ j < (y ^ j + j * y ^ (j - 1)) * (y + 1) := by
          have hj1 : j - 1 + 1 = j := by omega
          have hpow : y ^ (j - 1) * y = y ^ j := by rw [← pow_succ, hj1]
          have hpos : 0 < y ^ (j - 1) := by positivity
          rw [pow_succ]
          nlinarith [hpow]
        have hmul := Nat.mul_lt_mul_of_pos_right ih (by omega : 0 < y + 1)
        rw [pow_succ]
        exact hstep.trans hmul
    exact haux n (by omega)
  have hy1 : 1 ≤ y ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
  nlinarith

theorem cube_six {x y : ℕ} (hx : 1 < x) (hy : 1 < y) (he : x ^ 6 - 6 = y ^ 3) : False := by
  have hadd : y ^ 3 + 6 = (x ^ 2) ^ 3 := by
    have h := (sub_eq_iff_add_eq hx).mp he
    rw [show x ^ 6 = (x ^ 2) ^ 3 by ring] at h
    exact h
  have hlt : y < x ^ 2 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  have hge : (y + 1) ^ 3 ≤ (x ^ 2) ^ 3 := Nat.pow_le_pow_left hlt 3
  nlinarith

theorem fourth {x y m : ℕ} (hx : 1 < x) (_hy : 1 < y) (hm : 3 ≤ m)
    (he : x ^ 4 - 4 = y ^ m) : False := by
  have hadd : y ^ m + 4 = x ^ 4 := (sub_eq_iff_add_eq hx).mp he
  have hfac : (x ^ 2 - 2) * (x ^ 2 + 2) = y ^ m := by
    have hx2 : 2 ≤ x ^ 2 := by nlinarith
    zify [hx2] at hadd ⊢
    linarith
  rcases Nat.even_or_odd x with ⟨k, rfl⟩ | hodd
  · have h16x : 16 ∣ (k + k) ^ 4 := by
      have : (k + k) ^ 4 = 16 * k ^ 4 := by ring
      rw [this]; exact dvd_mul_right 16 _
    have h2ym : 2 ∣ y ^ m := by omega
    have h2y : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow h2ym
    have h8y : 8 ∣ y ^ m := (pow_dvd_pow 2 hm).trans (pow_dvd_pow_of_dvd h2y m)
    omega
  · have hcop : Nat.Coprime (x ^ 2 - 2) (x ^ 2 + 2) := by
      apply Nat.coprime_of_dvd'
      intro p hp hd1 hd2
      have h4 : p ∣ 4 := by
        have hsub := Nat.dvd_sub hd2 hd1
        have hx2 : 2 ≤ x ^ 2 := by nlinarith
        rwa [show x ^ 2 + 2 - (x ^ 2 - 2) = 4 by omega] at hsub
      have hp2 : p = 2 := by
        have hle := Nat.le_of_dvd (by decide) h4
        have hge := hp.two_le
        interval_cases p
        · rfl
        · omega
        · exact absurd hp (by decide)
      subst hp2
      have hxodd : Odd (x ^ 2) := hodd.pow
      have : Odd (x ^ 2 + 2) := by obtain ⟨t, ht⟩ := hxodd; exact ⟨t + 1, by omega⟩
      exact (this.not_two_dvd_nat hd2).elim
    have hunit : IsUnit (gcd (x ^ 2 - 2) (x ^ 2 + 2)) := by
      rw [show gcd (x ^ 2 - 2) (x ^ 2 + 2) = 1 from hcop.gcd_eq_one]; exact isUnit_one
    obtain ⟨a, ha⟩ := exists_associated_pow_of_mul_eq_pow hunit hfac
    obtain ⟨b, hb⟩ := exists_associated_pow_of_mul_eq_pow (by rwa [gcd_comm])
      (mul_comm (x ^ 2 - 2) (x ^ 2 + 2) ▸ hfac)
    rw [associated_iff_eq] at ha hb
    have hlt : a < b := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle m
      omega
    have hx2 : 4 ≤ x ^ 2 := by nlinarith
    have ha1 : 1 ≤ a := by
      by_contra! h0
      have : a = 0 := by omega
      subst this; rw [zero_pow (by omega)] at ha; omega
    have hdiff : b ^ m - a ^ m = 4 := by omega
    have hgap : (a + 1) ^ m ≤ b ^ m := Nat.pow_le_pow_left hlt m
    have hbig : a ^ m + 7 ≤ (a + 1) ^ m := by
      clear hdiff hgap hfac hadd ha hb hcop hunit he hx _hy hodd hx2
      induction hm with
      | refl => nlinarith
      | @step j hj ih =>
        rw [pow_succ, pow_succ]
        have : 1 ≤ a ^ j := Nat.one_le_pow j a ha1
        nlinarith
    omega

theorem no_mordell_three {x y : ℕ} (hx : 1 < x) (he : x ^ 3 - 3 = y ^ 2) : False := by
  have hadd : y ^ 2 + 3 = x ^ 3 := (sub_eq_iff_add_eq hx).mp he
  rcases Nat.even_or_odd x with ⟨k, rfl⟩ | hodd
  · have h8x : 8 ∣ (k + k) ^ 3 := by
      have : (k + k) ^ 3 = 8 * k ^ 3 := by ring
      rw [this]; exact dvd_mul_right 8 _
    have hmod : y ^ 2 % 8 = 5 := by omega
    rw [Nat.pow_mod] at hmod
    exact (by decide : ∀ r : Fin 8, r.val ^ 2 % 8 ≠ 5) ⟨y % 8, Nat.mod_lt y (by decide)⟩ hmod
  · have hx3 : x % 4 = 3 := by
      have hm : (x ^ 3) % 4 = (y ^ 2 + 3) % 4 := by rw [← hadd]
      rw [Nat.pow_mod, Nat.add_mod, Nat.pow_mod y 2 4] at hm
      have hxm : x % 4 = 1 ∨ x % 4 = 3 := by obtain ⟨t, rfl⟩ := hodd; omega
      have hym : y % 4 < 4 := Nat.mod_lt y (by decide)
      rcases hxm with h1 | h3
      · rw [h1] at hm
        exfalso
        exact (by decide : ∀ r : Fin 4, (r.val ^ 2 % 4 + 3 % 4) % 4 ≠ 1 ^ 3 % 4) ⟨y % 4, hym⟩ hm.symm
      · exact h3
    have hfac : y ^ 2 + 4 = (x + 1) * (x ^ 2 - x + 1) := by
      have hxle : x ≤ x ^ 2 := by nlinarith
      zify [hxle] at hadd ⊢
      nlinarith
    have hqmod : (x ^ 2 - x + 1) % 4 = 3 := by
      have hxle : x ≤ x ^ 2 := by nlinarith
      obtain ⟨t, ht⟩ : ∃ t : ℕ, x = 4 * t + 3 := ⟨x / 4, by omega⟩
      have : x ^ 2 - x + 1 = 4 * (4 * t ^ 2 + 5 * t + 1) + 3 := by
        zify [hxle]; rw [ht]; push_cast; ring
      omega
    have hex_p : ∀ m : ℕ, m % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ m := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm3
        by_cases hp : m.Prime
        · exact ⟨m, hp, hm3, dvd_refl m⟩
        · obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
          by_cases hp3 : p % 4 = 3
          · exact ⟨p, hpp, hp3, hpd⟩
          · have hp2 : p ≠ 2 := by intro h2; subst h2; omega
            have hp1 : p % 4 = 1 := by
              obtain ⟨t, ht⟩ := hpp.odd_of_ne_two hp2
              omega
            obtain ⟨q, rfl⟩ := hpd
            have hq3 : q % 4 = 3 := by
              have hmq : (p * q) % 4 = 3 := hm3
              rw [Nat.mul_mod, hp1] at hmq
              omega
            have hql : q < p * q := lt_mul_of_one_lt_left (by omega) hpp.one_lt
            obtain ⟨r, hrp, hr3, hrd⟩ := ih q hql hq3
            exact ⟨r, hrp, hr3, dvd_mul_of_dvd_right hrd p⟩
    obtain ⟨p, hpp, hp3, hpd⟩ := hex_p (x ^ 2 - x + 1) hqmod
    have hpy4 : p ∣ y ^ 2 + 2 ^ 2 := by
      have : y ^ 2 + 2 ^ 2 = (x + 1) * (x ^ 2 - x + 1) := by linarith
      rw [this]; exact dvd_mul_of_dvd_right hpd (x + 1)
    have : Fact p.Prime := ⟨hpp⟩
    have hz : ((y : ZMod p) ^ 2 + (2 : ZMod p) ^ 2) = 0 := by
      have h0 : ((y ^ 2 + 2 ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpy4
      push_cast at h0
      rw [show (2 : ZMod p) ^ 2 = 4 by norm_num]
      exact h0
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
      have := Nat.le_of_dvd (by decide) h2d
      omega
    have hsq : ((y : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 = -1 := by
      rw [mul_pow, inv_pow, eq_neg_iff_add_eq_zero]
      have hmul : (y : ZMod p) ^ 2 * ((2 : ZMod p) ^ 2)⁻¹ + 1 =
          ((y : ZMod p) ^ 2 + (2 : ZMod p) ^ 2) * ((2 : ZMod p) ^ 2)⁻¹ := by
        rw [add_mul, mul_inv_cancel₀ (pow_ne_zero 2 h2ne)]
      rw [hmul, hz, zero_mul]
    have hnsq : ¬ IsSquare (-1 : ZMod p) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]
      omega
    exact hnsq ⟨(y : ZMod p) * (2 : ZMod p)⁻¹, by rw [← sq, hsq]⟩

namespace FiveSquare

private lemma sq_emod (a m : ℤ) : a ^ 2 % m = (a % m) ^ 2 % m := by
  rw [sq, sq, Int.mul_emod]

private lemma pow5_emod (a m : ℤ) : a ^ 5 % m = (a % m) ^ 5 % m := by
  have h1 : a ^ 5 = a * (a * (a * (a * a))) := by ring
  have h2 : (a % m) ^ 5 = (a % m) * ((a % m) * ((a % m) * ((a % m) * (a % m)))) := by ring
  rw [h1, h2]
  simp only [Int.mul_emod, Int.emod_emod]

structure Z5 where
  re : ℤ
  im : ℤ

private lemma Z5.ext {u v : Z5} (h1 : u.re = v.re) (h2 : u.im = v.im) : u = v := by
  cases u; cases v; simp_all

def Z5.mul (u v : Z5) : Z5 := ⟨u.re * v.re - 5 * u.im * v.im, u.re * v.im + u.im * v.re⟩
def Z5.conj (u : Z5) : Z5 := ⟨u.re, -u.im⟩
def Z5.norm (u : Z5) : ℤ := u.re ^ 2 + 5 * u.im ^ 2
def Z5.pow (u : Z5) : ℕ → Z5
  | 0 => ⟨1, 0⟩
  | n + 1 => Z5.mul u (Z5.pow u n)

lemma Z5.norm_mul (u v : Z5) : (Z5.mul u v).norm = u.norm * v.norm := by
  unfold Z5.norm Z5.mul; ring
lemma Z5.norm_pow (u : Z5) (n : ℕ) : (u.pow n).norm = u.norm ^ n := by
  induction n with
  | zero => unfold Z5.pow Z5.norm; ring
  | succ n ih => rw [Z5.pow, Z5.norm_mul, ih, pow_succ']
lemma Z5.mul_assoc (u v w : Z5) : Z5.mul (Z5.mul u v) w = Z5.mul u (Z5.mul v w) := by
  apply Z5.ext <;> simp [Z5.mul] <;> ring
lemma Z5.pow_mul (u v : Z5) (n : ℕ) : (Z5.mul u v).pow n = Z5.mul (u.pow n) (v.pow n) := by
  induction n with
  | zero => apply Z5.ext <;> simp [Z5.pow, Z5.mul]
  | succ n ih =>
    simp only [Z5.pow, ih]
    apply Z5.ext <;> simp [Z5.mul] <;> ring

private lemma thue_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    {A B : ℤ} (hd : (p : ℤ) ∣ A ^ 2 + 5 * B ^ 2) (hnb : ¬ (p : ℤ) ∣ B) :
    ∃ a b : ℤ, a ^ 2 + 5 * b ^ 2 = p ∨ a ^ 2 + 5 * b ^ 2 = 2 * p := by
  have : Fact p.Prime := ⟨hp⟩
  have hBne : (B : ZMod p) ≠ 0 := fun h0 => hnb ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp h0)
  let rZ : ZMod p := (A : ZMod p) * (B : ZMod p)⁻¹
  let r : ℤ := rZ.val
  have hr_sq : (p : ℤ) ∣ r ^ 2 + 5 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hrval : (r : ZMod p) = rZ := by simp [r]
    rw [hrval]
    have h0 : ((A ^ 2 + 5 * B ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    push_cast at h0
    have hmul : rZ ^ 2 + 5 = ((A : ZMod p) ^ 2 + 5 * (B : ZMod p) ^ 2) * ((B : ZMod p) ^ 2)⁻¹ := by
      dsimp [rZ]
      rw [mul_pow, inv_pow, add_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hBne), mul_one]
    rw [hmul, h0, zero_mul]
  let m : ℕ := Nat.sqrt p
  have hm_lt : p < (m + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt p
    nlinarith
  let f : Fin (m + 1) × Fin (m + 1) → ZMod p :=
    fun q => (q.1.val : ZMod p) + (r : ZMod p) * (q.2.val : ZMod p)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    simpa [sq] using hm_lt
  obtain ⟨q1, q2, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let u : ℤ := (q1.1.val : ℤ) - (q2.1.val : ℤ)
  let v : ℤ := (q1.2.val : ℤ) - (q2.2.val : ℤ)
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext <;> omega
  have hu_le : |u| ≤ m := by
    have h1 := q1.1.isLt; have h2 := q2.1.isLt
    rw [abs_le]; omega
  have hv_le : |v| ≤ m := by
    have h1 := q1.2.isLt; have h2 := q2.2.isLt
    rw [abs_le]; omega
  have hcong : (p : ℤ) ∣ u + r * v := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h0 : f q1 - f q2 = 0 := sub_eq_zero.mpr hfeq
    dsimp [f] at h0
    push_cast [u, v]
    linear_combination h0
  have hd_norm : (p : ℤ) ∣ u ^ 2 + 5 * v ^ 2 := by
    obtain ⟨t1, ht1⟩ := hcong
    obtain ⟨t2, ht2⟩ := hr_sq
    refine ⟨p * t1 ^ 2 - 2 * t1 * r * v + t2 * v ^ 2, ?_⟩
    have hu_eq : u = p * t1 - r * v := by linarith
    have hr_eq : r ^ 2 = p * t2 - 5 := by linarith
    rw [hu_eq]
    linear_combination v ^ 2 * hr_eq
  have hpos : 0 < u ^ 2 + 5 * v ^ 2 := by
    rcases huv_ne with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg u, sq_nonneg v]
  have hm2 : (m : ℤ) ^ 2 ≤ p := by
    rw [sq]; exact_mod_cast Nat.sqrt_le p
  have hlt6 : u ^ 2 + 5 * v ^ 2 < 6 * (p : ℤ) := by
    have hu2 : u ^ 2 ≤ (m : ℤ) ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu_le 2
    have hv2 : v ^ 2 ≤ (m : ℤ) ^ 2 := by
      rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) hv_le 2
    have hmp : (m : ℤ) ^ 2 < p := by
      rcases lt_or_eq_of_le hm2 with h | h
      · exact h
      · exfalso
        have hpm : p = m ^ 2 := by exact_mod_cast h.symm
        exact hp.not_isSquare ⟨m, by rw [sq] at hpm; exact hpm⟩
    nlinarith
  obtain ⟨k, hk⟩ := hd_norm
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hk1 : 1 ≤ k := by nlinarith
  have hk5 : k ≤ 5 := by nlinarith
  interval_cases k
  · exact ⟨u, v, Or.inl (by linarith)⟩
  · exact ⟨u, v, Or.inr (by linarith)⟩
  · have h3 : (u ^ 2 + 5 * v ^ 2) % 3 = 0 := by omega
    rw [Int.add_emod, Int.mul_emod, sq_emod u 3, sq_emod v 3] at h3
    have hcases : (u - v) % 3 = 0 ∨ (u + v) % 3 = 0 := by
      have : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
      have : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
      rcases ‹u % 3 = 0 ∨ _› with h | h | h <;> rcases ‹v % 3 = 0 ∨ _› with g | g | g <;>
        simp [h, g] at h3 <;> omega
    rcases hcases with hm | hp'
    · obtain ⟨a', ha'⟩ : ∃ a', u + 5 * v = 3 * a' := ⟨(u + 5 * v) / 3, by omega⟩
      obtain ⟨b', hb'⟩ : ∃ b', u - v = 3 * b' := ⟨(u - v) / 3, by omega⟩
      refine ⟨a', b', Or.inr ?_⟩
      have h9 : 9 * (a' ^ 2 + 5 * b' ^ 2) = 6 * (u ^ 2 + 5 * v ^ 2) := by
        linear_combination (-ha') * (u + 5 * v + 3 * a') - 5 * hb' * (u - v + 3 * b')
      linarith
    · obtain ⟨a', ha'⟩ : ∃ a', u - 5 * v = 3 * a' := ⟨(u - 5 * v) / 3, by omega⟩
      obtain ⟨b', hb'⟩ : ∃ b', u + v = 3 * b' := ⟨(u + v) / 3, by omega⟩
      refine ⟨a', b', Or.inr ?_⟩
      have h9 : 9 * (a' ^ 2 + 5 * b' ^ 2) = 6 * (u ^ 2 + 5 * v ^ 2) := by
        linear_combination (-ha') * (u - 5 * v + 3 * a') - 5 * hb' * (u + v + 3 * b')
      linarith
  · have huv2 : u % 2 = 0 ∧ v % 2 = 0 := by
      have h2m : (u ^ 2 + 5 * v ^ 2) % 2 = 0 := by omega
      rw [Int.add_emod, Int.mul_emod, sq_emod u 2, sq_emod v 2] at h2m
      have hu4 : u % 2 = 0 ∨ u % 2 = 1 := by omega
      have hv4 : v % 2 = 0 ∨ v % 2 = 1 := by omega
      rcases hu4 with h | h <;> rcases hv4 with g | g
      · exact ⟨h, g⟩
      · exfalso; simp [h, g] at h2m
      · exfalso; simp [h, g] at h2m
      · exfalso
        have hp_odd : (p : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
        obtain ⟨u', hu'⟩ : ∃ u', u = 2 * u' + 1 := ⟨u / 2, by omega⟩
        obtain ⟨v', hv'⟩ : ∃ v', v = 2 * v' + 1 := ⟨v / 2, by omega⟩
        have : (2 * u' + 1) ^ 2 + 5 * (2 * v' + 1) ^ 2 = 4 * (u' ^ 2 + u' + 5 * v' ^ 2 + 5 * v' + 1) + 2 := by ring
        rw [hu', hv'] at hk; omega
    obtain ⟨u', hu'⟩ : ∃ u', u = 2 * u' := ⟨u / 2, by omega⟩
    obtain ⟨v', hv'⟩ : ∃ v', v = 2 * v' := ⟨v / 2, by omega⟩
    rw [hu', hv'] at hk
    exact ⟨u', v', Or.inl (by linarith)⟩
  · have hu5 : u % 5 = 0 := by
      have h5m : (u ^ 2 + 5 * v ^ 2) % 5 = 0 := by omega
      rw [Int.add_emod, Int.mul_emod, sq_emod u 5] at h5m
      have : u % 5 = 0 ∨ u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
      rcases this with h | h | h | h | h <;> simp [h] at h5m <;> omega
    obtain ⟨u', hu'⟩ : ∃ u', u = 5 * u' := ⟨u / 5, by omega⟩
    rw [hu'] at hk
    exact ⟨v, u', Or.inl (by linarith)⟩

private lemma z5_dvd_of_norm {α γ : Z5} {d : ℤ} (hd : 0 < d) (hng : γ.norm = d)
    (h1 : d ∣ α.re * γ.re + 5 * α.im * γ.im)
    (h2 : d ∣ α.im * γ.re - α.re * γ.im) :
    ∃ β : Z5, α = Z5.mul γ β := by
  obtain ⟨r, hr⟩ := h1
  obtain ⟨s, hs⟩ := h2
  refine ⟨⟨r, s⟩, ?_⟩
  apply Z5.ext
  · change α.re = γ.re * r - 5 * γ.im * s
    have hcalc : d * (γ.re * r - 5 * γ.im * s) = γ.norm * α.re := by
      unfold Z5.norm
      linear_combination γ.re * (-hr) - 5 * γ.im * (-hs)
    rw [hng] at hcalc
    exact mul_left_cancel₀ hd.ne' hcalc.symm
  · change α.im = γ.re * s + γ.im * r
    have hcalc : d * (γ.re * s + γ.im * r) = γ.norm * α.im := by
      unfold Z5.norm
      linear_combination γ.re * (-hs) + γ.im * (-hr)
    rw [hng] at hcalc
    exact mul_left_cancel₀ hd.ne' hcalc.symm

private lemma z5_coprime_of_mul {α γ β : Z5} (hc : IsCoprime α.re α.im) (h : α = Z5.mul γ β) :
    IsCoprime β.re β.im := by
  obtain ⟨u, v, huv⟩ := hc
  refine ⟨u * γ.re + v * γ.im, v * γ.re - 5 * u * γ.im, ?_⟩
  have hre : α.re = γ.re * β.re - 5 * γ.im * β.im := by rw [h]; rfl
  have him : α.im = γ.re * β.im + γ.im * β.re := by rw [h]; rfl
  linear_combination huv - u * hre - v * him

private lemma z5_re_dvd {p : ℕ} (hp : p.Prime) {α γ : Z5}
    (hγ : (p : ℤ) ∣ γ.norm)
    (h2 : (p : ℤ) ∣ α.im * γ.re - α.re * γ.im)
    (hnb : ¬ (p : ℤ) ∣ γ.im) :
    (p : ℤ) ∣ α.re * γ.re + 5 * α.im * γ.im := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hg0 : (γ.re : ZMod p) ^ 2 + 5 * (γ.im : ZMod p) ^ 2 = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hγ
    unfold Z5.norm at h; push_cast at h; exact h
  have h20 : (α.im : ZMod p) * (γ.re : ZMod p) - (α.re : ZMod p) * (γ.im : ZMod p) = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h2
    push_cast at h; exact h
  have hne : (γ.im : ZMod p) ≠ 0 := fun h => hnb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  push_cast
  apply mul_right_cancel₀ hne
  rw [zero_mul]
  linear_combination (α.im : ZMod p) * hg0 - (γ.re : ZMod p) * h20

private lemma choose_sign {p : ℕ} (hp : p.Prime)
    {α : Z5} (hα : (p : ℤ) ∣ α.norm) {a b : ℤ} (hγ : (p : ℤ) ∣ a ^ 2 + 5 * b ^ 2) :
    ∃ γ : Z5, γ.re = a ∧ (γ.im = b ∨ γ.im = -b) ∧
      (p : ℤ) ∣ α.im * γ.re - α.re * γ.im := by
  have hprod : (p : ℤ) ∣ (α.im * a - α.re * b) * (α.im * a + α.re * b) := by
    obtain ⟨t1, ht1⟩ := hα
    obtain ⟨t2, ht2⟩ := hγ
    unfold Z5.norm at ht1
    refine ⟨α.im ^ 2 * t2 - b ^ 2 * t1, ?_⟩
    linear_combination α.im ^ 2 * ht2 - b ^ 2 * ht1
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hprod with h1 | h2
  · exact ⟨⟨a, b⟩, rfl, Or.inl rfl, h1⟩
  · exact ⟨⟨a, -b⟩, rfl, Or.inr rfl, by simpa [sub_neg_eq_add] using h2⟩

private lemma not_dvd_of_coprime_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {α : Z5} (hc : IsCoprime α.re α.im)
    (hre : (p : ℤ) ∣ 2 * α.re) (him : (p : ℤ) ∣ 2 * α.im) : False := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2nd : ¬ (p : ℤ) ∣ 2 := by
    intro h; have h' : p ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd (by decide) h'; have := hp.two_le; omega
  have hr : (p : ℤ) ∣ α.re := (hpz.dvd_or_dvd hre).resolve_left h2nd
  have hi : (p : ℤ) ∣ α.im := (hpz.dvd_or_dvd him).resolve_left h2nd
  obtain ⟨u, v, huv⟩ := hc
  have h1 : (p : ℤ) ∣ 1 := by
    rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hr u) (dvd_mul_of_dvd_right hi v)
  exact hp.not_dvd_one (by exact_mod_cast h1)

private lemma dvd_of_dvd_two_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {k : ℕ} {x : ℤ}
    (h : (p : ℤ) ^ k ∣ 2 * x) : (p : ℤ) ^ k ∣ x := by
  have hcop : IsCoprime ((p : ℤ) ^ k) 2 := by
    have h1 : Nat.Coprime (p ^ k) 2 :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr (hp.odd_of_ne_two hp2).not_two_dvd_nat).symm).pow_left k
    exact_mod_cast h1.isCoprime
  exact hcop.dvd_of_dvd_mul_left h

private lemma exact_pow_dvd {p : ℕ} (hp : p.Prime)
    {γ : Z5} (hng : γ.norm = p) :
    ∀ k : ℕ, ∀ α : Z5, IsCoprime α.re α.im → (p : ℤ) ^ k ∣ α.norm →
      (p : ℤ) ∣ α.im * γ.re - α.re * γ.im →
      ∃ β : Z5, α = Z5.mul (γ.pow k) β ∧ IsCoprime β.re β.im := by
  intro k
  induction k with
  | zero =>
    intro α hc _ _
    exact ⟨α, by apply Z5.ext <;> simp [Z5.pow, Z5.mul], hc⟩
  | succ k ih =>
    intro α hc hd h2
    have hnb : ¬ (p : ℤ) ∣ γ.im := by
      intro hpb
      have hpa2 : (p : ℤ) ∣ γ.re ^ 2 := by
        have : γ.re ^ 2 = p - 5 * γ.im ^ 2 := by unfold Z5.norm at hng; linarith
        rw [this]; exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_right (dvd_pow hpb (by decide)) 5)
      have hpa : (p : ℤ) ∣ γ.re := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpa2
      obtain ⟨r, hr⟩ := hpa; obtain ⟨s, hs⟩ := hpb
      have hp2d : (p : ℤ) ^ 2 ∣ (p : ℤ) := ⟨r ^ 2 + 5 * s ^ 2, by unfold Z5.norm at hng; rw [hr, hs] at hng; linarith⟩
      have hp2n : p ^ 2 ∣ p := by exact_mod_cast hp2d
      nlinarith [Nat.le_of_dvd hp.pos hp2n, hp.two_le]
    have h1 := z5_re_dvd hp (by rw [hng]) h2 hnb
    obtain ⟨α1, hα1⟩ := z5_dvd_of_norm (by exact_mod_cast hp.pos) hng h1 h2
    have hc1 := z5_coprime_of_mul hc hα1
    have hd1 : (p : ℤ) ^ k ∣ α1.norm := by
      have hn : α.norm = p * α1.norm := by rw [hα1, Z5.norm_mul, hng]
      rw [hn, pow_succ'] at hd
      exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp hd
    cases k with
    | zero =>
      exact ⟨α1, by rw [hα1]; apply Z5.ext <;> simp [Z5.pow, Z5.mul], hc1⟩
    | succ k' =>
      have hpα1 : (p : ℤ) ∣ α1.norm := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k')) hd1
      have hprod : (p : ℤ) ∣ (α1.im * γ.re - α1.re * γ.im) * (α1.im * γ.re + α1.re * γ.im) := by
        obtain ⟨t1, ht1⟩ := hpα1
        unfold Z5.norm at ht1 hng
        refine ⟨α1.im ^ 2 - γ.im ^ 2 * t1, ?_⟩
        linear_combination α1.im ^ 2 * hng - γ.im ^ 2 * ht1
      have h2' : (p : ℤ) ∣ α1.im * γ.re - α1.re * γ.im := by
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hprod with hok | hbad
        · exact hok
        · exfalso
          have hγc : (p : ℤ) ∣ γ.conj.norm := by
            have : γ.conj.norm = γ.norm := by unfold Z5.norm Z5.conj; ring
            rw [this, hng]
          have hbad1 : (p : ℤ) ∣ α1.re * γ.re - 5 * α1.im * γ.im := by
            have := z5_re_dvd hp (γ := γ.conj) hγc
              (by simpa [Z5.conj, sub_neg_eq_add] using hbad) (by simpa [Z5.conj] using hnb)
            simpa [Z5.conj, mul_neg, sub_eq_add_neg] using this
          have hre_div : (p : ℤ) ∣ α.re := by
            have hre : α.re = γ.re * α1.re - 5 * γ.im * α1.im := by rw [hα1]; rfl
            rw [hre]; convert hbad1 using 1; ring
          have him_div : (p : ℤ) ∣ α.im := by
            have him : α.im = γ.re * α1.im + γ.im * α1.re := by rw [hα1]; rfl
            rw [him]; convert hbad using 1; ring
          obtain ⟨u, v, huv⟩ := hc
          have hp1 : (p : ℤ) ∣ 1 := by
            rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hre_div u) (dvd_mul_of_dvd_right him_div v)
          exact hp.not_dvd_one (by exact_mod_cast hp1)
      obtain ⟨β, hβ, hcβ⟩ := ih α1 hc1 hd1 h2'
      exact ⟨β, by rw [hα1, hβ]; simp only [Z5.pow, Z5.mul_assoc], hcβ⟩

private lemma half_prod {π1 π2 : Z5} {p q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (h1 : π1.norm = 2 * p) (h2 : π2.norm = 2 * q) :
    ∃ γ : Z5, 2 * γ.re = (Z5.mul π1 π2).re ∧ 2 * γ.im = (Z5.mul π1 π2).im ∧ γ.norm = p * q := by
  have hodd1 : π1.re % 2 = 1 ∧ π1.im % 2 = 1 := by
    unfold Z5.norm at h1
    have hp_odd : (p : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have hm : (π1.re ^ 2 + 5 * π1.im ^ 2) % 2 = 0 := by omega
    rw [Int.add_emod, Int.mul_emod, sq_emod π1.re 2, sq_emod π1.im 2] at hm
    have hre : π1.re % 2 = 0 ∨ π1.re % 2 = 1 := by omega
    have him : π1.im % 2 = 0 ∨ π1.im % 2 = 1 := by omega
    rcases hre with hr | hr <;> rcases him with hi | hi
    · exfalso
      obtain ⟨r, hr'⟩ : ∃ r, π1.re = 2 * r := ⟨π1.re / 2, by omega⟩
      obtain ⟨s, hs'⟩ : ∃ s, π1.im = 2 * s := ⟨π1.im / 2, by omega⟩
      have : (2 * r) ^ 2 + 5 * (2 * s) ^ 2 = 4 * (r ^ 2 + 5 * s ^ 2) := by ring
      rw [hr', hs'] at h1; omega
    · exfalso; simp [hr, hi] at hm
    · exfalso; simp [hr, hi] at hm
    · exact ⟨hr, hi⟩
  have hodd2 : π2.re % 2 = 1 ∧ π2.im % 2 = 1 := by
    unfold Z5.norm at h2
    have hq_odd : (q : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have hm : (π2.re ^ 2 + 5 * π2.im ^ 2) % 2 = 0 := by omega
    rw [Int.add_emod, Int.mul_emod, sq_emod π2.re 2, sq_emod π2.im 2] at hm
    have hre : π2.re % 2 = 0 ∨ π2.re % 2 = 1 := by omega
    have him : π2.im % 2 = 0 ∨ π2.im % 2 = 1 := by omega
    rcases hre with hr | hr <;> rcases him with hi | hi
    · exfalso
      obtain ⟨r, hr'⟩ : ∃ r, π2.re = 2 * r := ⟨π2.re / 2, by omega⟩
      obtain ⟨s, hs'⟩ : ∃ s, π2.im = 2 * s := ⟨π2.im / 2, by omega⟩
      have : (2 * r) ^ 2 + 5 * (2 * s) ^ 2 = 4 * (r ^ 2 + 5 * s ^ 2) := by ring
      rw [hr', hs'] at h2; omega
    · exfalso; simp [hr, hi] at hm
    · exfalso; simp [hr, hi] at hm
    · exact ⟨hr, hi⟩
  obtain ⟨r1, hr1⟩ : ∃ r1, π1.re = 2 * r1 + 1 := ⟨π1.re / 2, by omega⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, π1.im = 2 * s1 + 1 := ⟨π1.im / 2, by omega⟩
  obtain ⟨r2, hr2⟩ : ∃ r2, π2.re = 2 * r2 + 1 := ⟨π2.re / 2, by omega⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, π2.im = 2 * s2 + 1 := ⟨π2.im / 2, by omega⟩
  have hre2 : (2 : ℤ) ∣ (Z5.mul π1 π2).re := by
    simp only [Z5.mul, hr1, hs1, hr2, hs2]
    exact ⟨2 * r1 * r2 + r1 + r2 - 10 * s1 * s2 - 5 * s1 - 5 * s2 - 2, by ring⟩
  have him2 : (2 : ℤ) ∣ (Z5.mul π1 π2).im := by
    simp only [Z5.mul, hr1, hs1, hr2, hs2]
    exact ⟨2 * r1 * s2 + r1 + s2 + 2 * s1 * r2 + s1 + r2 + 1, by ring⟩
  obtain ⟨r, hr⟩ := hre2
  obtain ⟨s, hs⟩ := him2
  refine ⟨⟨r, s⟩, hr.symm, hs.symm, ?_⟩
  have hnm : (Z5.mul π1 π2).norm = 4 * (p * q : ℤ) := by
    rw [Z5.norm_mul, h1, h2]; ring
  have h4 : 4 * (⟨r, s⟩ : Z5).norm = (Z5.mul π1 π2).norm := by
    unfold Z5.norm; rw [hr, hs]; ring
  linarith

private lemma exact_pow_dvd_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {π γ : Z5} (hπ : π.norm = 2 * p) (hnb : ¬ (p : ℤ) ∣ π.im)
    (hγre : 2 * γ.re = (Z5.mul π π).re) (hγim : 2 * γ.im = (Z5.mul π π).im)
    (hγnorm : γ.norm = p * p) :
    ∀ k : ℕ, ∀ α : Z5, IsCoprime α.re α.im → ((p : ℤ) * p) ^ k ∣ α.norm →
      (p : ℤ) ∣ α.im * π.re - α.re * π.im →
      ∃ β : Z5, α = Z5.mul (γ.pow k) β ∧ IsCoprime β.re β.im := by
  intro k
  induction k with
  | zero =>
    intro α hc _ _
    exact ⟨α, by apply Z5.ext <;> simp [Z5.pow, Z5.mul], hc⟩
  | succ k ih =>
    intro α hc hd h2
    have hp2α : (p : ℤ) ^ 2 ∣ α.norm := by
      have h1 : (p : ℤ) * p ∣ α.norm := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) hd
      rwa [sq]
    have hπp : (p : ℤ) ∣ π.norm := ⟨2, by linarith⟩
    have h1 := z5_re_dvd hp hπp h2 hnb
    obtain ⟨r1, hr1⟩ := h1
    obtain ⟨i1, hi1⟩ := h2
    let δ : Z5 := ⟨r1, i1⟩
    have hδnorm : (p : ℤ) ∣ δ.norm := by
      obtain ⟨m, hm⟩ := hp2α
      have hcalc : (p : ℤ) ^ 2 * δ.norm = (2 * p) * α.norm := by
        unfold Z5.norm; dsimp [δ]
        have h1' : (p : ℤ) * r1 = α.re * π.re + 5 * α.im * π.im := hr1.symm
        have h2' : (p : ℤ) * i1 = α.im * π.re - α.re * π.im := hi1.symm
        have : (p * r1) ^ 2 + 5 * (p * i1) ^ 2 = (α.re ^ 2 + 5 * α.im ^ 2) * (π.re ^ 2 + 5 * π.im ^ 2) := by
          rw [h1', h2']; ring
        unfold Z5.norm at hπ
        linear_combination this + (α.re ^ 2 + 5 * α.im ^ 2) * hπ
      rw [hm] at hcalc
      have hcancel : δ.norm = 2 * p * m := by
        apply mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0))
        linarith
      exact ⟨2 * m, by linarith⟩
    have hδprod : (p : ℤ) ∣ (δ.im * π.re - δ.re * π.im) * (δ.im * π.re + δ.re * π.im) := by
      obtain ⟨t1, ht1⟩ := hδnorm
      unfold Z5.norm at ht1 hπ
      refine ⟨2 * δ.im ^ 2 - π.im ^ 2 * t1, ?_⟩
      linear_combination δ.im ^ 2 * hπ - π.im ^ 2 * ht1
    have hδ2 : (p : ℤ) ∣ δ.im * π.re - δ.re * π.im := by
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hδprod with hok | hbad
      · exact hok
      · exfalso
        have hbad1 : (p : ℤ) ∣ δ.re * π.re - 5 * δ.im * π.im := by
          have := z5_re_dvd hp (γ := π.conj) (by simpa [Z5.norm, Z5.conj] using hπp)
            (by simpa [Z5.conj, sub_neg_eq_add] using hbad) (by simpa [Z5.conj] using hnb)
          simpa [Z5.conj, mul_neg, sub_eq_add_neg] using this
        have hre_eq : δ.re * π.re - 5 * δ.im * π.im = 2 * α.re := by
          apply mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)
          dsimp [δ]; unfold Z5.norm at hπ
          linear_combination π.re * (-hr1) - 5 * π.im * (-hi1) + α.re * hπ
        have him_eq : δ.im * π.re + δ.re * π.im = 2 * α.im := by
          apply mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)
          dsimp [δ]; unfold Z5.norm at hπ
          linear_combination π.re * (-hi1) + π.im * (-hr1) + α.im * hπ
        rw [hre_eq] at hbad1; rw [him_eq] at hbad
        exact not_dvd_of_coprime_two hp hp2 hc hbad1 hbad
    have hδ1 := z5_re_dvd hp hπp hδ2 hnb
    have hγ1 : (p : ℤ) * p ∣ α.re * γ.re + 5 * α.im * γ.im := by
      have h2eq : 2 * (α.re * γ.re + 5 * α.im * γ.im) = p * (δ.re * π.re + 5 * δ.im * π.im) := by
        dsimp [δ]; simp only [Z5.mul] at hγre hγim
        linear_combination α.re * hγre + 5 * α.im * hγim + π.re * hr1 + 5 * π.im * hi1
      have hd2 : (p : ℤ) ^ 2 ∣ 2 * (α.re * γ.re + 5 * α.im * γ.im) := by
        rw [h2eq, sq]; exact mul_dvd_mul_left (p : ℤ) hδ1
      rw [← sq]; exact dvd_of_dvd_two_mul hp hp2 hd2
    have hγ2 : (p : ℤ) * p ∣ α.im * γ.re - α.re * γ.im := by
      have h2eq : 2 * (α.im * γ.re - α.re * γ.im) = p * (δ.im * π.re - δ.re * π.im) := by
        dsimp [δ]; simp only [Z5.mul] at hγre hγim
        linear_combination α.im * hγre - α.re * hγim + π.re * hi1 - π.im * hr1
      have hd2 : (p : ℤ) ^ 2 ∣ 2 * (α.im * γ.re - α.re * γ.im) := by
        rw [h2eq, sq]; exact mul_dvd_mul_left (p : ℤ) hδ2
      rw [← sq]; exact dvd_of_dvd_two_mul hp hp2 hd2
    have hpos : (0 : ℤ) < (p : ℤ) * p := by exact_mod_cast Nat.mul_pos hp.pos hp.pos
    obtain ⟨α1, hα1⟩ := z5_dvd_of_norm hpos hγnorm hγ1 hγ2
    have hc1 := z5_coprime_of_mul hc hα1
    have hd1 : ((p : ℤ) * p) ^ k ∣ α1.norm := by
      have hn : α.norm = ((p : ℤ) * p) * α1.norm := by rw [hα1, Z5.norm_mul, hγnorm]
      rw [hn, pow_succ'] at hd
      exact (mul_dvd_mul_iff_left hpos.ne').mp hd
    cases k with
    | zero =>
      exact ⟨α1, by rw [hα1]; apply Z5.ext <;> simp [Z5.pow, Z5.mul], hc1⟩
    | succ k' =>
      have hpα1 : (p : ℤ) ∣ α1.norm :=
        dvd_trans (dvd_mul_right (p : ℤ) (p : ℤ)) (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k')) hd1)
      have hprod : (p : ℤ) ∣ (α1.im * π.re - α1.re * π.im) * (α1.im * π.re + α1.re * π.im) := by
        obtain ⟨t1, ht1⟩ := hpα1
        unfold Z5.norm at ht1 hπ
        refine ⟨2 * α1.im ^ 2 - π.im ^ 2 * t1, ?_⟩
        linear_combination α1.im ^ 2 * hπ - π.im ^ 2 * ht1
      have h2' : (p : ℤ) ∣ α1.im * π.re - α1.re * π.im := by
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hprod with hok | hbad
        · exact hok
        · exfalso
          have hbad1 : (p : ℤ) ∣ α1.re * π.re - 5 * α1.im * π.im := by
            have := z5_re_dvd hp (γ := π.conj) (by simpa [Z5.norm, Z5.conj] using hπp)
              (by simpa [Z5.conj, sub_neg_eq_add] using hbad) (by simpa [Z5.conj] using hnb)
            simpa [Z5.conj, mul_neg, sub_eq_add_neg] using this
          have hre_div : (p : ℤ) ∣ 2 * α.re := by
            have hre : α.re = γ.re * α1.re - 5 * γ.im * α1.im := by rw [hα1]; rfl
            have hcalc : 2 * α.re =
                (α1.re * π.re - 5 * α1.im * π.im) * π.re - 5 * (α1.im * π.re + α1.re * π.im) * π.im := by
              simp only [Z5.mul] at hγre hγim
              linear_combination 2 * hre + α1.re * hγre - 5 * α1.im * hγim
            rw [hcalc]
            exact dvd_sub (dvd_mul_of_dvd_left hbad1 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hbad 5) _)
          have him_div : (p : ℤ) ∣ 2 * α.im := by
            have him : α.im = γ.re * α1.im + γ.im * α1.re := by rw [hα1]; rfl
            have hcalc : 2 * α.im =
                (α1.re * π.re - 5 * α1.im * π.im) * π.im + (α1.im * π.re + α1.re * π.im) * π.re := by
              simp only [Z5.mul] at hγre hγim
              linear_combination 2 * him + α1.im * hγre + α1.re * hγim
            rw [hcalc]
            exact dvd_add (dvd_mul_of_dvd_left hbad1 _) (dvd_mul_of_dvd_left hbad _)
          exact not_dvd_of_coprime_two hp hp2 hc hre_div him_div
      obtain ⟨β, hβ, hcβ⟩ := ih α1 hc1 hd1 h2'
      exact ⟨β, by rw [hα1, hβ]; simp only [Z5.pow, Z5.mul_assoc], hcβ⟩

private lemma exact_pow_dvd_pq {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hpq : p ≠ q) {π1 π2 γ : Z5} (hπ1 : π1.norm = 2 * p) (hπ2 : π2.norm = 2 * q)
    (hnb1 : ¬ (p : ℤ) ∣ π1.im) (hnb2 : ¬ (q : ℤ) ∣ π2.im)
    (hγre : 2 * γ.re = (Z5.mul π1 π2).re) (hγim : 2 * γ.im = (Z5.mul π1 π2).im)
    (hγnorm : γ.norm = p * q) :
    ∀ k : ℕ, ∀ α : Z5, IsCoprime α.re α.im → ((p : ℤ) * q) ^ k ∣ α.norm →
      (p : ℤ) ∣ α.im * π1.re - α.re * π1.im →
      (q : ℤ) ∣ α.im * π2.re - α.re * π2.im →
      ∃ β : Z5, α = Z5.mul (γ.pow k) β ∧ IsCoprime β.re β.im := by
  intro k
  induction k with
  | zero =>
    intro α hc _ _ _
    exact ⟨α, by apply Z5.ext <;> simp [Z5.pow, Z5.mul], hc⟩
  | succ k ih =>
    intro α hc hd h2p h2q
    have hπ1p : (p : ℤ) ∣ π1.norm := ⟨2, by linarith⟩
    have hπ2q : (q : ℤ) ∣ π2.norm := ⟨2, by linarith⟩
    have h1p := z5_re_dvd hp hπ1p h2p hnb1
    have h1q := z5_re_dvd hq hπ2q h2q hnb2
    have hcop_pq : IsCoprime (p : ℤ) (q : ℤ) := by
      exact_mod_cast ((Nat.coprime_primes hp hq).mpr hpq).isCoprime
    have hγ1 : (p : ℤ) * q ∣ α.re * γ.re + 5 * α.im * γ.im := by
      have hp_part : (p : ℤ) ∣ α.re * γ.re + 5 * α.im * γ.im := by
        have hcalc : 2 * (α.re * γ.re + 5 * α.im * γ.im) =
            (α.re * π1.re + 5 * α.im * π1.im) * π2.re + 5 * (α.im * π1.re - α.re * π1.im) * π2.im := by
          simp only [Z5.mul] at hγre hγim
          linear_combination α.re * hγre + 5 * α.im * hγim
        have hd2 : (p : ℤ) ^ 1 ∣ 2 * (α.re * γ.re + 5 * α.im * γ.im) := by
          rw [pow_one, hcalc]
          exact dvd_add (dvd_mul_of_dvd_left h1p _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2p 5) _)
        simpa using dvd_of_dvd_two_mul hp hp2 hd2
      have hq_part : (q : ℤ) ∣ α.re * γ.re + 5 * α.im * γ.im := by
        have hcalc : 2 * (α.re * γ.re + 5 * α.im * γ.im) =
            (α.re * π2.re + 5 * α.im * π2.im) * π1.re + 5 * (α.im * π2.re - α.re * π2.im) * π1.im := by
          simp only [Z5.mul] at hγre hγim
          linear_combination α.re * hγre + 5 * α.im * hγim
        have hd2 : (q : ℤ) ^ 1 ∣ 2 * (α.re * γ.re + 5 * α.im * γ.im) := by
          rw [pow_one, hcalc]
          exact dvd_add (dvd_mul_of_dvd_left h1q _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2q 5) _)
        simpa using dvd_of_dvd_two_mul hq hq2 hd2
      exact hcop_pq.mul_dvd hp_part hq_part
    have hγ2 : (p : ℤ) * q ∣ α.im * γ.re - α.re * γ.im := by
      have hp_part : (p : ℤ) ∣ α.im * γ.re - α.re * γ.im := by
        have hcalc : 2 * (α.im * γ.re - α.re * γ.im) =
            (α.im * π1.re - α.re * π1.im) * π2.re - (α.re * π1.re + 5 * α.im * π1.im) * π2.im := by
          simp only [Z5.mul] at hγre hγim
          linear_combination α.im * hγre - α.re * hγim
        have hd2 : (p : ℤ) ^ 1 ∣ 2 * (α.im * γ.re - α.re * γ.im) := by
          rw [pow_one, hcalc]
          exact dvd_sub (dvd_mul_of_dvd_left h2p _) (dvd_mul_of_dvd_left h1p _)
        simpa using dvd_of_dvd_two_mul hp hp2 hd2
      have hq_part : (q : ℤ) ∣ α.im * γ.re - α.re * γ.im := by
        have hcalc : 2 * (α.im * γ.re - α.re * γ.im) =
            (α.im * π2.re - α.re * π2.im) * π1.re - (α.re * π2.re + 5 * α.im * π2.im) * π1.im := by
          simp only [Z5.mul] at hγre hγim
          linear_combination α.im * hγre - α.re * hγim
        have hd2 : (q : ℤ) ^ 1 ∣ 2 * (α.im * γ.re - α.re * γ.im) := by
          rw [pow_one, hcalc]
          exact dvd_sub (dvd_mul_of_dvd_left h2q _) (dvd_mul_of_dvd_left h1q _)
        simpa using dvd_of_dvd_two_mul hq hq2 hd2
      exact hcop_pq.mul_dvd hp_part hq_part
    have hpos : (0 : ℤ) < (p : ℤ) * q := by exact_mod_cast Nat.mul_pos hp.pos hq.pos
    obtain ⟨α1, hα1⟩ := z5_dvd_of_norm hpos hγnorm hγ1 hγ2
    have hc1 := z5_coprime_of_mul hc hα1
    have hd1 : ((p : ℤ) * q) ^ k ∣ α1.norm := by
      have hn : α.norm = ((p : ℤ) * q) * α1.norm := by rw [hα1, Z5.norm_mul, hγnorm]
      rw [hn, pow_succ'] at hd
      exact (mul_dvd_mul_iff_left hpos.ne').mp hd
    cases k with
    | zero =>
      exact ⟨α1, by rw [hα1]; apply Z5.ext <;> simp [Z5.pow, Z5.mul], hc1⟩
    | succ k' =>
      have hpqα1 : (p : ℤ) * q ∣ α1.norm := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k')) hd1
      have hpα1 : (p : ℤ) ∣ α1.norm := dvd_trans (dvd_mul_right _ _) hpqα1
      have hqα1 : (q : ℤ) ∣ α1.norm := dvd_trans (dvd_mul_left _ _) hpqα1
      have h2p' : (p : ℤ) ∣ α1.im * π1.re - α1.re * π1.im := by
        have hprod : (p : ℤ) ∣ (α1.im * π1.re - α1.re * π1.im) * (α1.im * π1.re + α1.re * π1.im) := by
          obtain ⟨t1, ht1⟩ := hpα1; unfold Z5.norm at ht1 hπ1
          refine ⟨2 * α1.im ^ 2 - π1.im ^ 2 * t1, ?_⟩
          linear_combination α1.im ^ 2 * hπ1 - π1.im ^ 2 * ht1
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hprod with hok | hbad
        · exact hok
        · exfalso
          have hbad1 : (p : ℤ) ∣ α1.re * π1.re - 5 * α1.im * π1.im := by
            have := z5_re_dvd hp (γ := π1.conj) (by simpa [Z5.norm, Z5.conj] using hπ1p)
              (by simpa [Z5.conj, sub_neg_eq_add] using hbad) (by simpa [Z5.conj] using hnb1)
            simpa [Z5.conj, mul_neg, sub_eq_add_neg] using this
          have hre_div : (p : ℤ) ∣ 2 * α.re := by
            have hre : α.re = γ.re * α1.re - 5 * γ.im * α1.im := by rw [hα1]; rfl
            have hcalc : 2 * α.re =
                (α1.re * π1.re - 5 * α1.im * π1.im) * π2.re - 5 * (α1.im * π1.re + α1.re * π1.im) * π2.im := by
              simp only [Z5.mul] at hγre hγim
              linear_combination 2 * hre + α1.re * hγre - 5 * α1.im * hγim
            rw [hcalc]
            exact dvd_sub (dvd_mul_of_dvd_left hbad1 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hbad 5) _)
          have him_div : (p : ℤ) ∣ 2 * α.im := by
            have him : α.im = γ.re * α1.im + γ.im * α1.re := by rw [hα1]; rfl
            have hcalc : 2 * α.im =
                (α1.re * π1.re - 5 * α1.im * π1.im) * π2.im + (α1.im * π1.re + α1.re * π1.im) * π2.re := by
              simp only [Z5.mul] at hγre hγim
              linear_combination 2 * him + α1.im * hγre + α1.re * hγim
            rw [hcalc]
            exact dvd_add (dvd_mul_of_dvd_left hbad1 _) (dvd_mul_of_dvd_left hbad _)
          exact not_dvd_of_coprime_two hp hp2 hc hre_div him_div
      have h2q' : (q : ℤ) ∣ α1.im * π2.re - α1.re * π2.im := by
        have hprod : (q : ℤ) ∣ (α1.im * π2.re - α1.re * π2.im) * (α1.im * π2.re + α1.re * π2.im) := by
          obtain ⟨t1, ht1⟩ := hqα1; unfold Z5.norm at ht1 hπ2
          refine ⟨2 * α1.im ^ 2 - π2.im ^ 2 * t1, ?_⟩
          linear_combination α1.im ^ 2 * hπ2 - π2.im ^ 2 * ht1
        rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hprod with hok | hbad
        · exact hok
        · exfalso
          have hbad1 : (q : ℤ) ∣ α1.re * π2.re - 5 * α1.im * π2.im := by
            have := z5_re_dvd hq (γ := π2.conj) (by simpa [Z5.norm, Z5.conj] using hπ2q)
              (by simpa [Z5.conj, sub_neg_eq_add] using hbad) (by simpa [Z5.conj] using hnb2)
            simpa [Z5.conj, mul_neg, sub_eq_add_neg] using this
          have hre_div : (q : ℤ) ∣ 2 * α.re := by
            have hre : α.re = γ.re * α1.re - 5 * γ.im * α1.im := by rw [hα1]; rfl
            have hcalc : 2 * α.re =
                (α1.re * π2.re - 5 * α1.im * π2.im) * π1.re - 5 * (α1.im * π2.re + α1.re * π2.im) * π1.im := by
              simp only [Z5.mul] at hγre hγim
              linear_combination 2 * hre + α1.re * hγre - 5 * α1.im * hγim
            rw [hcalc]
            exact dvd_sub (dvd_mul_of_dvd_left hbad1 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hbad 5) _)
          have him_div : (q : ℤ) ∣ 2 * α.im := by
            have him : α.im = γ.re * α1.im + γ.im * α1.re := by rw [hα1]; rfl
            have hcalc : 2 * α.im =
                (α1.re * π2.re - 5 * α1.im * π2.im) * π1.im + (α1.im * π2.re + α1.re * π2.im) * π1.re := by
              simp only [Z5.mul] at hγre hγim
              linear_combination 2 * him + α1.im * hγre + α1.re * hγim
            rw [hcalc]
            exact dvd_add (dvd_mul_of_dvd_left hbad1 _) (dvd_mul_of_dvd_left hbad _)
          exact not_dvd_of_coprime_two hq hq2 hc hre_div him_div
      obtain ⟨β, hβ, hcβ⟩ := ih α1 hc1 hd1 h2p' h2q'
      exact ⟨β, by rw [hα1, hβ]; simp only [Z5.pow, Z5.mul_assoc], hcβ⟩

set_option maxHeartbeats 600000 in
private lemma fifth_power_factor :
    ∀ x : ℕ, Odd x → ¬ 5 ∣ x → ∀ α : Z5, IsCoprime α.re α.im → α.norm = (x : ℤ) ^ 5 →
      ∃ β : Z5, α = β.pow 5 := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hxodd hx5 α hc hnorm
    have hxpos : 0 < x := by obtain ⟨k, rfl⟩ := hxodd; omega
    by_cases hx1 : x = 1
    · subst hx1
      unfold Z5.norm at hnorm
      norm_num at hnorm
      have him0 : α.im = 0 := by nlinarith [sq_nonneg α.re]
      have hre1 : α.re = 1 ∨ α.re = -1 := sq_eq_one_iff.mp (by nlinarith)
      rcases hre1 with h1 | h1
      · exact ⟨⟨1, 0⟩, by apply Z5.ext <;> simp [Z5.pow, Z5.mul, h1, him0]⟩
      · exact ⟨⟨-1, 0⟩, by apply Z5.ext <;> simp [Z5.pow, Z5.mul, h1, him0]⟩
    obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hx1
    have hp2 : p ≠ 2 := fun h => hxodd.not_two_dvd_nat (h ▸ hpd)
    have hp5 : p ≠ 5 := fun h => hx5 (h ▸ hpd)
    have hp_norm : (p : ℤ) ^ 5 ∣ α.norm := by
      rw [hnorm]; exact pow_dvd_pow_of_dvd (by exact_mod_cast hpd) 5
    have hp_n1 : (p : ℤ) ∣ α.norm := dvd_trans (dvd_pow_self _ (by decide)) hp_norm
    have hnb_α : ¬ (p : ℤ) ∣ α.im := by
      intro hpi
      have hpa2 : (p : ℤ) ∣ α.re ^ 2 := by
        obtain ⟨t, ht⟩ := hp_n1; unfold Z5.norm at ht
        have : α.re ^ 2 = p * t - 5 * α.im ^ 2 := by linarith
        rw [this]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_pow hpi (by decide)) 5)
      have hpa : (p : ℤ) ∣ α.re := (Nat.prime_iff_prime_int.mp hpp).dvd_of_dvd_pow hpa2
      obtain ⟨u, v, huv⟩ := hc
      have : (p : ℤ) ∣ 1 := by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpa u) (dvd_mul_of_dvd_right hpi v)
      exact hpp.not_dvd_one (by exact_mod_cast this)
    obtain ⟨a, b, hab⟩ := thue_five hpp hp2 hp5 hp_n1 hnb_α
    rcases hab with h1 | h2
    · obtain ⟨γ, hgre, hgim, hg2⟩ := choose_sign hpp hp_n1 (by rw [h1])
      have hng : γ.norm = p := by
        unfold Z5.norm; rw [hgre]; rcases hgim with h | h <;> rw [h] <;> linarith
      obtain ⟨α', hα', hc'⟩ := exact_pow_dvd hpp hng 5 α hc hp_norm hg2
      obtain ⟨x', hx'⟩ := hpd
      have hx'pos : 0 < x' := by
        by_contra! h0; have : x' = 0 := by omega
        rw [this, mul_zero] at hx'; omega
      have hx'lt : x' < x := by rw [hx']; exact lt_mul_of_one_lt_left hx'pos hpp.one_lt
      have hx'odd : Odd x' := hxodd.of_dvd_nat ⟨p, by rw [hx', mul_comm]⟩
      have hx'5 : ¬ 5 ∣ x' := fun h => hx5 (hx' ▸ dvd_mul_of_dvd_right h p)
      have hn' : α'.norm = (x' : ℤ) ^ 5 := by
        have hmul : (p : ℤ) ^ 5 * α'.norm = (p : ℤ) ^ 5 * (x' : ℤ) ^ 5 := by
          have h1 : α.norm = (p : ℤ) ^ 5 * α'.norm := by rw [hα', Z5.norm_mul, Z5.norm_pow, hng]
          rw [← h1, hnorm, hx']; push_cast; ring
        exact mul_left_cancel₀ (pow_ne_zero 5 (by exact_mod_cast hpp.ne_zero)) hmul
      obtain ⟨β', rfl⟩ := ih x' hx'lt hx'odd hx'5 α' hc' hn'
      exact ⟨Z5.mul γ β', by rw [hα', Z5.pow_mul]⟩
    · have hp3 : p % 4 = 3 := by
        have hodd_ab : a % 2 = 1 ∧ b % 2 = 1 := by
          have hp_odd : (p : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
          have hm : (a ^ 2 + 5 * b ^ 2) % 2 = 0 := by omega
          rw [Int.add_emod, Int.mul_emod, sq_emod a 2, sq_emod b 2] at hm
          have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha2 with ha | ha <;> rcases hb2 with hb | hb
          · exfalso
            obtain ⟨r, hr'⟩ : ∃ r, a = 2 * r := ⟨a / 2, by omega⟩
            obtain ⟨s, hs'⟩ : ∃ s, b = 2 * s := ⟨b / 2, by omega⟩
            have : (2 * r) ^ 2 + 5 * (2 * s) ^ 2 = 4 * (r ^ 2 + 5 * s ^ 2) := by ring
            rw [hr', hs'] at h2; omega
          · exfalso; simp [ha, hb] at hm
          · exfalso; simp [ha, hb] at hm
          · exact ⟨ha, hb⟩
        obtain ⟨r, hr'⟩ : ∃ r, a = 2 * r + 1 := ⟨a / 2, by omega⟩
        obtain ⟨s, hs'⟩ : ∃ s, b = 2 * s + 1 := ⟨b / 2, by omega⟩
        have hr2 : (r * (r + 1)) % 2 = 0 := by
          rcases Int.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · have : (t + t) * (t + t + 1) = 2 * (t * (2 * t + 1)) := by ring
            omega
          · have : (2 * t + 1) * (2 * t + 1 + 1) = 2 * ((2 * t + 1) * (t + 1)) := by ring
            omega
        have hs2 : (s * (s + 1)) % 2 = 0 := by
          rcases Int.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · have : (t + t) * (t + t + 1) = 2 * (t * (2 * t + 1)) := by ring
            omega
          · have : (2 * t + 1) * (2 * t + 1 + 1) = 2 * ((2 * t + 1) * (t + 1)) := by ring
            omega
        have hexp : (2 * r + 1) ^ 2 + 5 * (2 * s + 1) ^ 2 = 4 * (r * (r + 1)) + 20 * (s * (s + 1)) + 6 := by ring
        rw [hr', hs'] at h2
        omega
      have hxmod4 : x % 4 = 1 := by
        have hα1 : α.norm % 4 = 1 := by
          unfold Z5.norm
          have hαodd : (α.re ^ 2 + 5 * α.im ^ 2) % 2 = 1 := by
            have h0 : α.norm % 2 = 1 := by
              rw [hnorm]
              have : (x : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hxodd
              have h5 := pow5_emod (x : ℤ) 2
              rw [this] at h5
              norm_num at h5; omega
            exact h0
          rw [Int.add_emod, Int.mul_emod, sq_emod α.re 2, sq_emod α.im 2] at hαodd
          have hre2 : α.re % 2 = 0 ∨ α.re % 2 = 1 := by omega
          have him2 : α.im % 2 = 0 ∨ α.im % 2 = 1 := by omega
          rcases hre2 with hr | hr <;> rcases him2 with hi | hi
          · exfalso; simp [hr, hi] at hαodd
          · obtain ⟨r, hr'⟩ : ∃ r, α.re = 2 * r := ⟨α.re / 2, by omega⟩
            obtain ⟨s, hs'⟩ : ∃ s, α.im = 2 * s + 1 := ⟨α.im / 2, by omega⟩
            rw [hr', hs']; ring_nf; omega
          · obtain ⟨r, hr'⟩ : ∃ r, α.re = 2 * r + 1 := ⟨α.re / 2, by omega⟩
            obtain ⟨s, hs'⟩ : ∃ s, α.im = 2 * s := ⟨α.im / 2, by omega⟩
            rw [hr', hs']; ring_nf; omega
          · exfalso; simp [hr, hi] at hαodd
        have hxm : (x : ℤ) % 4 = 1 ∨ (x : ℤ) % 4 = 3 := by
          have : (x : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hxodd
          omega
        rcases hxm with h1 | h3
        · exact_mod_cast h1
        · exfalso
          have h5 := pow5_emod (x : ℤ) 4
          rw [h3] at h5; norm_num at h5; rw [hnorm] at hα1; omega
      obtain ⟨x1, hx1eq⟩ := hpd
      have hx1_mod4 : x1 % 4 = 3 := by
        have : (p * x1) % 4 = 1 := hx1eq ▸ hxmod4
        rw [Nat.mul_mod, hp3] at this; omega
      have hex_q : ∀ m : ℕ, m % 4 = 3 → ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ∣ m := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ihm =>
          intro hm3
          by_cases hqm : m.Prime
          · exact ⟨m, hqm, hm3, dvd_refl m⟩
          · obtain ⟨q, hqq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
            by_cases hq3 : q % 4 = 3
            · exact ⟨q, hqq, hq3, hqd⟩
            · have hq2 : q ≠ 2 := by intro h; subst h; omega
              have hq1 : q % 4 = 1 := by obtain ⟨t, ht⟩ := hqq.odd_of_ne_two hq2; omega
              obtain ⟨m', rfl⟩ := hqd
              have hm'3 : m' % 4 = 3 := by rw [Nat.mul_mod, hq1] at hm3; omega
              obtain ⟨r, hrp, hr3, hrd⟩ := ihm m' (lt_mul_of_one_lt_left (by omega) hqq.one_lt) hm'3
              exact ⟨r, hrp, hr3, dvd_mul_of_dvd_right hrd q⟩
      obtain ⟨q, hqq, hq3, hqd1⟩ := hex_q x1 hx1_mod4
      have hq2 : q ≠ 2 := by omega
      have hq5 : q ≠ 5 := by omega
      obtain ⟨x2, hx2eq⟩ := hqd1
      have hxeq : x = p * q * x2 := by rw [hx1eq, hx2eq]; ring
      have hx2lt : x2 < x := by
        have hpq2 : 1 < p * q := by nlinarith [hpp.two_le, hqq.two_le]
        have hx2pos : 0 < x2 := by
          by_contra! h0; have : x2 = 0 := by omega
          rw [this, mul_zero] at hxeq; omega
        rw [hxeq]; exact lt_mul_of_one_lt_left hx2pos hpq2
      have hx2odd : Odd x2 := hxodd.of_dvd_nat ⟨p * q, by rw [hxeq, mul_comm]⟩
      have hx25 : ¬ 5 ∣ x2 := fun h => hx5 (hxeq ▸ dvd_mul_of_dvd_right h (p * q))
      have hnb1 : ¬ (p : ℤ) ∣ b := by
        intro hpb
        have hpa2 : (p : ℤ) ∣ a ^ 2 := by
          have : a ^ 2 = 2 * p - 5 * b ^ 2 := by linarith
          rw [this]; exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right (dvd_pow hpb (by decide)) 5)
        have hpa : (p : ℤ) ∣ a := (Nat.prime_iff_prime_int.mp hpp).dvd_of_dvd_pow hpa2
        obtain ⟨r, rfl⟩ := hpa; obtain ⟨s, rfl⟩ := hpb
        have : (p : ℤ) ^ 2 ∣ 2 * p := ⟨r ^ 2 + 5 * s ^ 2, by linarith⟩
        have : (p : ℤ) ∣ 2 := (mul_dvd_mul_iff_right (by exact_mod_cast hpp.ne_zero : (p : ℤ) ≠ 0)).mp (by rwa [sq] at this)
        have : p ∣ 2 := by exact_mod_cast this
        have := Nat.le_of_dvd (by decide) this; omega
      obtain ⟨π1, h1re, h1im, h1d2⟩ := choose_sign (a := a) (b := b) hpp hp_n1 ⟨2, by linarith⟩
      have hnπ1 : π1.norm = 2 * p := by unfold Z5.norm; rw [h1re]; rcases h1im with h | h <;> rw [h] <;> linarith
      have hnbπ1 : ¬ (p : ℤ) ∣ π1.im := by rcases h1im with h | h <;> rw [h] <;> simpa using hnb1
      have hpq_norm : ((p : ℤ) * q) ^ 5 ∣ α.norm := by
        rw [hnorm, hxeq]; push_cast; exact pow_dvd_pow_of_dvd ⟨(x2 : ℤ), by ring⟩ 5
      by_cases hpq : p = q
      · subst hpq
        obtain ⟨γ, hγre, hγim, hγnorm⟩ := half_prod hpp hp2 hpp hp2 hnπ1 hnπ1
        obtain ⟨α', hα', hc'⟩ := exact_pow_dvd_sq hpp hp2 hnπ1 hnbπ1 hγre hγim hγnorm 5 α hc hpq_norm h1d2
        have hn' : α'.norm = (x2 : ℤ) ^ 5 := by
          have hmul : ((p : ℤ) * p) ^ 5 * α'.norm = ((p : ℤ) * p) ^ 5 * (x2 : ℤ) ^ 5 := by
            have h1 : α.norm = ((p : ℤ) * p) ^ 5 * α'.norm := by rw [hα', Z5.norm_mul, Z5.norm_pow, hγnorm]
            rw [← h1, hnorm, hxeq]; push_cast; ring
          exact mul_left_cancel₀ (pow_ne_zero 5 (mul_ne_zero (by exact_mod_cast hpp.ne_zero) (by exact_mod_cast hpp.ne_zero))) hmul
        obtain ⟨β', rfl⟩ := ih x2 hx2lt hx2odd hx25 α' hc' hn'
        exact ⟨Z5.mul γ β', by rw [hα', Z5.pow_mul]⟩
      · have hq_n1 : (q : ℤ) ∣ α.norm := dvd_trans (dvd_mul_left _ _) (dvd_trans (dvd_pow_self _ (by decide)) hpq_norm)
        have hnb_αq : ¬ (q : ℤ) ∣ α.im := by
          intro hqi
          have hqa2 : (q : ℤ) ∣ α.re ^ 2 := by
            obtain ⟨t, ht⟩ := hq_n1; unfold Z5.norm at ht
            have : α.re ^ 2 = q * t - 5 * α.im ^ 2 := by linarith
            rw [this]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_pow hqi (by decide)) 5)
          have hqa : (q : ℤ) ∣ α.re := (Nat.prime_iff_prime_int.mp hqq).dvd_of_dvd_pow hqa2
          obtain ⟨u, v, huv⟩ := hc
          have : (q : ℤ) ∣ 1 := by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hqa u) (dvd_mul_of_dvd_right hqi v)
          exact hqq.not_dvd_one (by exact_mod_cast this)
        obtain ⟨a2, b2, hab2⟩ := thue_five hqq hq2 hq5 hq_n1 hnb_αq
        have h2q : a2 ^ 2 + 5 * b2 ^ 2 = 2 * q := by
          rcases hab2 with hbad | hok
          · exfalso
            have hqodd : (q : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp (hqq.odd_of_ne_two hq2)
            have hm : (a2 ^ 2 + 5 * b2 ^ 2) % 2 = 1 := by omega
            rw [Int.add_emod, Int.mul_emod, sq_emod a2 2, sq_emod b2 2] at hm
            have hre2 : a2 % 2 = 0 ∨ a2 % 2 = 1 := by omega
            have him2 : b2 % 2 = 0 ∨ b2 % 2 = 1 := by omega
            rcases hre2 with hr | hr <;> rcases him2 with hi | hi
            · simp [hr, hi] at hm
            · obtain ⟨r, hr'⟩ : ∃ r, a2 = 2 * r := ⟨a2 / 2, by omega⟩
              obtain ⟨s, hs'⟩ : ∃ s, b2 = 2 * s + 1 := ⟨b2 / 2, by omega⟩
              have : (q : ℤ) % 4 = 3 := by exact_mod_cast hq3
              rw [hr', hs'] at hbad; ring_nf at hbad; omega
            · obtain ⟨r, hr'⟩ : ∃ r, a2 = 2 * r + 1 := ⟨a2 / 2, by omega⟩
              obtain ⟨s, hs'⟩ : ∃ s, b2 = 2 * s := ⟨b2 / 2, by omega⟩
              have : (q : ℤ) % 4 = 3 := by exact_mod_cast hq3
              rw [hr', hs'] at hbad; ring_nf at hbad; omega
            · simp [hr, hi] at hm
          · exact hok
        have hnb2 : ¬ (q : ℤ) ∣ b2 := by
          intro hqb
          have hqa2 : (q : ℤ) ∣ a2 ^ 2 := by
            have : a2 ^ 2 = 2 * q - 5 * b2 ^ 2 := by linarith
            rw [this]; exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right (dvd_pow hqb (by decide)) 5)
          have hqa : (q : ℤ) ∣ a2 := (Nat.prime_iff_prime_int.mp hqq).dvd_of_dvd_pow hqa2
          obtain ⟨r, rfl⟩ := hqa; obtain ⟨s, rfl⟩ := hqb
          have : (q : ℤ) ^ 2 ∣ 2 * q := ⟨r ^ 2 + 5 * s ^ 2, by linarith⟩
          have : (q : ℤ) ∣ 2 := (mul_dvd_mul_iff_right (by exact_mod_cast hqq.ne_zero : (q : ℤ) ≠ 0)).mp (by rwa [sq] at this)
          have : q ∣ 2 := by exact_mod_cast this
          have := Nat.le_of_dvd (by decide) this; omega
        obtain ⟨π2, h2re, h2im, h2d2⟩ := choose_sign (a := a2) (b := b2) hqq hq_n1 ⟨2, by linarith⟩
        have hnπ2 : π2.norm = 2 * q := by unfold Z5.norm; rw [h2re]; rcases h2im with h | h <;> rw [h] <;> linarith
        have hnbπ2 : ¬ (q : ℤ) ∣ π2.im := by rcases h2im with h | h <;> rw [h] <;> simpa using hnb2
        obtain ⟨γ, hγre, hγim, hγnorm⟩ := half_prod hpp hp2 hqq hq2 hnπ1 hnπ2
        obtain ⟨α', hα', hc'⟩ :=
          exact_pow_dvd_pq hpp hp2 hqq hq2 hpq hnπ1 hnπ2 hnbπ1 hnbπ2 hγre hγim hγnorm 5 α hc hpq_norm h1d2 h2d2
        have hn' : α'.norm = (x2 : ℤ) ^ 5 := by
          have hmul : ((p : ℤ) * q) ^ 5 * α'.norm = ((p : ℤ) * q) ^ 5 * (x2 : ℤ) ^ 5 := by
            have h1 : α.norm = ((p : ℤ) * q) ^ 5 * α'.norm := by rw [hα', Z5.norm_mul, Z5.norm_pow, hγnorm]
            rw [← h1, hnorm, hxeq]; push_cast; ring
          exact mul_left_cancel₀ (pow_ne_zero 5 (mul_ne_zero (by exact_mod_cast hpp.ne_zero) (by exact_mod_cast hqq.ne_zero))) hmul
        obtain ⟨β', rfl⟩ := ih x2 hx2lt hx2odd hx25 α' hc' hn'
        exact ⟨Z5.mul γ β', by rw [hα', Z5.pow_mul]⟩

theorem no_five_square {x y : ℕ} (hx : 1 < x) (he : x ^ 5 - 5 = y ^ 2) : False := by
  have hadd : y ^ 2 + 5 = x ^ 5 := (sub_eq_iff_add_eq hx).mp he
  have hxodd : Odd x := by
    rcases Nat.even_or_odd x with ⟨k, rfl⟩ | hodd
    · exfalso
      have h4x : 4 ∣ (k + k) ^ 5 := by
        have : (k + k) ^ 5 = 4 * (8 * k ^ 5) := by ring
        rw [this]; exact dvd_mul_right 4 _
      have hmod : y ^ 2 % 4 = 3 := by omega
      rw [Nat.pow_mod] at hmod
      exact (by decide : ∀ r : Fin 4, r.val ^ 2 % 4 ≠ 3) ⟨y % 4, Nat.mod_lt y (by decide)⟩ hmod
    · exact hodd
  have hx5 : ¬ 5 ∣ x := by
    intro h5x
    have h25x : 25 ∣ x ^ 5 := (by decide : 25 ∣ 5 ^ 5).trans (pow_dvd_pow_of_dvd h5x 5)
    have h5y : 5 ∣ y := Nat.prime_five.dvd_of_dvd_pow (by omega : 5 ∣ y ^ 2)
    have h25y : 25 ∣ y ^ 2 := (by decide : 25 ∣ 5 ^ 2).trans (pow_dvd_pow_of_dvd h5y 2)
    omega
  have hnorm : (⟨(y : ℤ), 1⟩ : Z5).norm = (x : ℤ) ^ 5 := by
    dsimp [Z5.norm]; exact_mod_cast (by linarith : y ^ 2 + 5 * 1 ^ 2 = x ^ 5)
  obtain ⟨β, hβ⟩ := fifth_power_factor x hxodd hx5 ⟨(y : ℤ), 1⟩ isCoprime_one_right hnorm
  have him : (1 : ℤ) = (β.pow 5).im := congrArg Z5.im hβ
  have hexp : (β.pow 5).im =
      5 * (β.re ^ 4 * β.im - 10 * β.re ^ 2 * β.im ^ 3 + 5 * β.im ^ 5) := by
    simp only [Z5.pow, Z5.mul]; ring
  rw [hexp] at him
  omega

end FiveSquare
end PowerMinus
