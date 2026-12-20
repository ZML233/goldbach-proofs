import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- For OeisA232616.conjecture_3, The Formal Conjectures Authors.
-- Euclidean division in the ring of integers of Q(sqrt(-2)) and
-- extraction of roots adapted from FctCube8.P05, extended to odd powers.
-- Imaginary part divisibility as in LebesgueNagellOddPrime.Basics.

namespace PowerPlus
namespace MinusTwo

abbrev D := Zsqrtd (-2)
open Zsqrtd

private theorem approx {m : ℤ} (hm : 0 < m) (a : ℤ) :
    4*(a - m*((a + m/2)/m))^2 ≤ m^2 := by
  have h := Int.emod_nonneg (a+m/2) hm.ne'
  have h' := Int.emod_lt_of_pos (a+m/2) hm
  rw [Int.emod_def] at h h'
  let u := a-m*((a+m/2)/m)
  have hl : 0 ≤ m-2*u := by dsimp [u]; omega
  have hr : 0 ≤ m+2*u := by dsimp [u]; omega
  change 4*u^2 ≤ m^2
  linarith only [mul_nonneg hl hr]

private def quot (x y : D) : D :=
  ⟨((x*star y).re+y.norm/2)/y.norm, ((x*star y).im+y.norm/2)/y.norm⟩

private theorem pos {y : D} (hy : y ≠ 0) : 0 < y.norm :=
  lt_of_le_of_ne (norm_nonneg (by decide) _) (Ne.symm (mt (norm_eq_zero_iff (by decide) y).mp hy))

private theorem lt_norm (x y : D) (hy : y ≠ 0) : (x - y*quot x y).norm < y.norm := by
  have hp := pos hy
  have h : ((x - y*quot x y)*star y).norm < y.norm^2 := by
    rw [show (x - y*quot x y)*star y = x*star y-(y.norm:D)*quot x y by
          rw [norm_eq_mul_conj]; ring]
    rw [norm_def,re_sub,im_sub,re_mul (y.norm:D) _,im_mul (y.norm:D) _,re_intCast,im_intCast]
    simp only [quot, mul_zero, zero_mul, add_zero]
    linarith only [approx hp (x*star y).re,approx hp (x*star y).im,pow_pos hp 2]
  rw [norm_mul,norm_conj,sq] at h
  exact lt_of_mul_lt_mul_right h hp.le

private theorem lt_measure (x : D) {y : D} (hy : y ≠ 0) :
    (x-y*quot x y).norm.natAbs < y.norm.natAbs := by
  apply Int.ofNat_lt.mp
  rw [Int.natAbs_of_nonneg (norm_nonneg (by decide) _),
      Int.natAbs_of_nonneg (norm_nonneg (by decide) _)]
  exact lt_norm x y hy

private theorem le_measure (x : D) {y : D} (hy : y ≠ 0) :
    x.norm.natAbs ≤ (x*y).norm.natAbs := by
  rw [norm_mul,Int.natAbs_mul]
  have hp := pos hy
  exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)

local instance : EuclideanDomain D :=
  { Zsqrtd.commRing, Zsqrtd.nontrivial with
    quotient := quot
    remainder := fun x y => x-y*quot x y
    quotient_zero := by intro x; ext <;> simp [quot]
    quotient_mul_add_remainder_eq := fun _ _ => by ring
    r := _
    r_wellFounded := (measure (Int.natAbs ∘ Zsqrtd.norm)).wf
    remainder_lt := lt_measure
    mul_left_not_lt := fun a _ hb => not_lt_of_ge (le_measure a hb) }

private theorem unit_sign (e : Dˣ) : (e:D) = 1 ∨ (e:D) = -1 := by
  let z : D := e
  have hn : z.norm = 1 := (norm_eq_one_iff' (by decide) z).mpr e.isUnit
  rw [norm_def] at hn
  have hn' : z.re^2 + 2*z.im^2 = 1 := by linarith only [hn]
  have hi : z.im = 0 := by
    by_contra h
    have h1 := sq_pos_of_ne_zero h
    have h2 := sq_nonneg z.re
    omega
  have hr : z.re^2 = 1 := by simpa [hi] using hn'
  change z = 1 ∨ z = -1
  rcases sq_eq_one_iff.mp hr with h|h
  · exact Or.inl (by ext <;> simp [h,hi])
  · exact Or.inr (by ext <;> simp [h,hi])

private theorem primitive {X Y : ℤ} (hc : IsCoprime X Y) (ho : Odd X) :
    IsCoprime (⟨X,Y⟩ : D) (star (⟨X,Y⟩ : D)) := by
  let p : D := ⟨X,Y⟩
  let q : D := star p
  obtain ⟨u,v,huv⟩ := hc
  let A : D := ⟨2*u,-v⟩
  let B : D := ⟨2*u,v⟩
  have h4 : A*p+B*q = ((4 : ℤ) : D) := by
    ext <;> simp [A,B,p,q] <;> linarith only [huv]
  obtain ⟨k,hk⟩ := ho
  let t := 2*k^2+2*k+Y^2
  have hpq : p*q = ((2*t+1 : ℤ) : D) := by
    rw [show p*q = p * star p from rfl, ← norm_eq_mul_conj]
    congr 1
    simp only [norm_def,p,t,hk]
    ring
  change IsCoprime p q
  refine ⟨((1-2*t : ℤ) : D)*q + ((t^2:ℤ):D)*A, ((t^2:ℤ):D)*B, ?_⟩
  calc
    _ = ((1-2*t : ℤ) : D)*(p*q) + ((t^2:ℤ):D)*(A*p+B*q) := by ring
    _ = 1 := by rw [hpq,h4]; push_cast; ring

theorem root (X Y S : ℤ) (k : ℕ) (hk : Odd k) (hc : IsCoprime X Y) (ho : Odd X)
    (he : X^2+2*Y^2 = S^k) : ∃ z : D, (⟨X,Y⟩:D) = z^k := by
  let _ := EuclideanDomain.gcdMonoid D
  let p : D := ⟨X,Y⟩
  have hg : IsUnit (GCDMonoid.gcd p (star p)) := (gcd_isUnit_iff _ _).mpr (primitive hc ho)
  have hm : p * star p = (S:D)^k := by
    rw [←norm_eq_mul_conj, ←Int.cast_pow, ← he]
    congr 1
    simp only [p,norm_def]
    ring
  obtain ⟨d,e,hde⟩ := exists_associated_pow_of_mul_eq_pow hg hm
  change ∃ z : D, p = z^k
  rcases unit_sign e with h|h
  · exact ⟨d,by rw [←hde,h,mul_one]⟩
  · exact ⟨-d,by rw [←hde,h,hk.neg_pow]; ring⟩

private lemma im_pow_dvd {a b : ℤ} {p : ℕ} : b ∣ ((⟨a, b⟩ : D) ^ p).im := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_left b _) (dvd_mul_of_dvd_left ih a)


private lemma cube_case {x y : ℕ} (a b : ℤ) (hb : b = 1 ∨ b = -1)
    (he : x^2+2 = y^3) (hz : (⟨(x:ℤ),1⟩:D) = (⟨a,b⟩:D)^3) : x = 5 ∧ y = 3 := by
  have hi := congrArg Zsqrtd.im hz
  have hr := congrArg Zsqrtd.re hz
  simp only [pow_succ,pow_zero,one_mul,im_mul,re_mul] at hi hr
  have hx : x = 5 := by
    rcases hb with rfl|rfl
    · have ha : a^2 = 1 := by linarith only [hi]
      rcases sq_eq_one_iff.mp ha with rfl|rfl <;> norm_num at hr
      omega
    · have ha : 3*a^2 = 1 := by linarith only [hi]
      omega
  subst x
  exact ⟨rfl,Nat.pow_left_injective (by decide : 3 ≠ 0) (show y^3 = 3^3 by omega)⟩

private lemma fifth_case (a b : ℤ) (hb : b = 1 ∨ b = -1)
    (hi : 1 = ((⟨a,b⟩:D)^5).im) : False := by
  have h : 1 = b * (5*a^4 - 20*a^2 + 4) := by
    simp only [pow_succ,pow_zero,one_mul,im_mul,re_mul] at hi
    rcases hb with rfl|rfl <;> linarith only [hi]
  have hm := congrArg (fun t : ℤ => (t:ZMod 8)) h
  push_cast at hm
  have hn : ∀ t : ZMod 8, (1:ZMod 8) ≠ 1 * (5*t^4 - 20*t^2 + 4) ∧
      (1:ZMod 8) ≠ -1 * (5*t^4 - 20*t^2 + 4) := by decide
  rcases hb with rfl|rfl
  · push_cast at hm
    exact (hn _).1 hm
  · push_cast at hm
    exact (hn _).2 hm

private lemma seventh_case (a b : ℤ) (hb : b = 1 ∨ b = -1)
    (hi : 1 = ((⟨a,b⟩:D)^7).im) : False := by
  have h : 1 = b * (7*a^6 - 70*a^4 + 84*a^2 - 8) := by
    simp only [pow_succ,pow_zero,one_mul,im_mul,re_mul] at hi
    rcases hb with rfl|rfl <;> linarith only [hi]
  have hm := congrArg (fun t : ℤ => (t:ZMod 8)) h
  push_cast at hm
  have hn : ∀ t : ZMod 8, (1:ZMod 8) ≠ 1 * (7*t^6 - 70*t^4 + 84*t^2 - 8) ∧
      (1:ZMod 8) ≠ -1 * (7*t^6 - 70*t^4 + 84*t^2 - 8) := by decide
  rcases hb with rfl|rfl
  · push_cast at hm
    exact (hn _).1 hm
  · push_cast at hm
    exact (hn _).2 hm

lemma odd_bases {x y m : ℕ} (hm : 1 < m) (he : x^2+2=y^m) : Odd (x:ℤ) ∧ Odd y := by
  have ho : Odd x := by
    apply Nat.not_even_iff_odd.mp
    intro hx
    have h4 : 4 ∣ x^2 := pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hx) 2
    have hy := Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ y^m)
    have hy4 : 4 ∣ y^m := (pow_dvd_pow 2 hm).trans (pow_dvd_pow_of_dvd hy m)
    omega
  refine ⟨by exact_mod_cast ho, (Nat.odd_pow_iff (by omega : m ≠ 0)).mp ?_⟩
  rw [← he]
  exact (ho.pow).add_even (by decide)

theorem small {x y m : ℕ} (hm : m = 3 ∨ m = 5 ∨ m = 7) (he : x^2+2 = y^m) :
    x = 5 ∧ y = 3 ∧ m = 3 := by
  have ho := (odd_bases (by omega) he).1
  have hmo : Odd m := by rw [Nat.odd_iff]; omega
  obtain ⟨⟨a,b⟩,hz⟩ := root x 1 y m hmo (⟨0,1,by ring⟩) ho (by
    rw [one_pow,mul_one]
    exact_mod_cast he)
  have hd : b ∣ 1 := by
    have h := im_pow_dvd (a := a) (b := b) (p := m)
    rw [← hz] at h
    exact h
  have hb := Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
  rcases hm with rfl|rfl|rfl
  · exact ⟨(cube_case a b hb he hz).1,(cube_case a b hb he hz).2,rfl⟩
  · exact (fifth_case a b hb (congrArg Zsqrtd.im hz)).elim
  · exact (seventh_case a b hb (congrArg Zsqrtd.im hz)).elim

end MinusTwo

variable {x y n m : ℕ}

private lemma gap_three {a b : ℕ} (hm : 3 ≤ m) (hab : a < b) :
    a^m + 3*a^(m-1) ≤ b^m := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
  calc
    _ = a^k * (a^3+3*a^2) := by rw [show k+3-1=k+2 by omega]; ring
    _ ≤ (a+1)^k * (a+1)^3 := by
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by nlinarith)
    _ = (a+1)^(k+3) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left hab _

theorem gap_equal (hx : 1 < x) (hn : 3 ≤ n) (he : x^n+n = y^n) : False := by
  have hxy : x < y := (Nat.pow_lt_pow_iff_left (by omega : n ≠ 0)).mp (by omega)
  have hp := Nat.lt_two_pow_self (n := n-1)
  have hh := hp.trans_le (Nat.pow_le_pow_left hx _)
  have := gap_three hn hxy
  omega

theorem even_square (hx : 1 < x) (hn : 1 < n) (hn' : Even n) (he : x^n+n = y^2) : False := by
  obtain ⟨k,rfl⟩ := hn'
  rw [pow_add, ← sq] at he
  have hxy : x^k < y := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  have h1 := Nat.pow_le_pow_left (show x^k+1 ≤ y from hxy) 2
  have hk : k < x^k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hx _)
  nlinarith

-- Sophie Germain's factorization. For odd x the two factors are
-- coprime, odd, and too close to be distinct m-th powers.
theorem fourth (hx : 1 < x) (hm : 3 ≤ m) (he : x^4+4 = y^m) : False := by
  have h2 : ¬ 2 ∣ x := by
    intro hd
    have h8 : 8 ∣ x^4 := (by decide : 8 ∣ 2^4).trans (pow_dvd_pow_of_dvd hd 4)
    have hyd := Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ y^m)
    have hy8 : 8 ∣ y^m := (pow_dvd_pow 2 hm).trans (pow_dvd_pow_of_dvd hyd m)
    omega
  obtain ⟨k,rfl⟩ : ∃ k, x=k+1 := ⟨x-1,by omega⟩
  let A := k^2+1
  let B := (k+2)^2+1
  have hAB : A*B = y^m := by rw [← he]; unfold A B; ring
  have hgap : A+4*(k+1) = B := by unfold A B; ring
  have hA2 : ¬ 2 ∣ A := by
    have h : 2 ∣ k^2 := dvd_pow (by omega : 2 ∣ k) (by decide)
    unfold A
    omega
  have hc : Nat.Coprime A B := by
    apply Nat.coprime_of_dvd'
    intro l hl ha hb
    have hd : l ∣ 4*(k+1) := (Nat.dvd_add_iff_right ha).mpr (by rwa [hgap])
    have hnot : ¬ l ∣ 2 := fun ht => hA2 (by rwa [Nat.prime_two.dvd_iff_eq hl.ne_one |>.mp ht])
    have hk1 : l ∣ k+1 := (hl.dvd_mul.mp hd).resolve_left
      (fun ht => hnot (hl.dvd_of_dvd_pow (n := 2) (m := 2) ht))
    have ht : l ∣ (k+1)^2+2 := by
      rw [show (k+1)^2+2 = A + 2*(k+1) by unfold A; ring]
      exact dvd_add ha (dvd_mul_of_dvd_right hk1 _)
    exact (hnot ((Nat.dvd_add_iff_right (dvd_pow hk1 (by decide : 2 ≠ 0))).mpr ht)).elim
  have hu : IsUnit (gcd A B) := by
    rw [show gcd A B = 1 from hc.gcd_eq_one]
    exact isUnit_one
  have hv : IsUnit (gcd B A) := by rwa [gcd_comm]
  obtain ⟨a,ha⟩ := exists_associated_pow_of_mul_eq_pow hu hAB
  obtain ⟨b,hb⟩ := exists_associated_pow_of_mul_eq_pow hv ((mul_comm B A).trans hAB)
  rw [associated_iff_eq] at ha hb
  have hA : 1 < A := by
    unfold A
    have hk : 0 < k := by omega
    have : 0 < k^2 := by positivity
    omega
  have ha1 : 1 < a := by
    by_contra! hb'
    have := Nat.pow_le_pow_left hb' m
    rw [ha,one_pow] at this
    omega
  have ha3 : 3 ≤ a := by
    by_contra! he'
    have hd : 2 ∣ a^m := dvd_pow (by omega) (by omega)
    exact hA2 (by rwa [ha] at hd)
  have hA3 : 27 ≤ A := by
    rw [← ha]
    exact (Nat.pow_le_pow_left ha3 3).trans (Nat.pow_le_pow_right (by omega) hm)
  have hlt : a < b := (Nat.pow_lt_pow_iff_left (by omega : m ≠ 0)).mp
    (by rw [ha,hb]; omega)
  have hgap' := gap_three hm hlt
  rw [ha,hb] at hgap'
  have hsmall : 3*a^(m-1) ≤ 4*(k+1) := by omega
  have hbig : 3*A ≤ (a^(m-1))^2 := by
    rw [← ha,← pow_mul]
    calc
      _ ≤ a * a^m := Nat.mul_le_mul_right _ ha3
      _ = a^(m+1) := (pow_succ' a m).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hsq := Nat.pow_le_pow_left hsmall 2
  rw [mul_pow] at hsq
  unfold A at hbig hA3
  have hk : 4 ≤ k := by nlinarith
  nlinarith [Nat.mul_le_mul_left k hk]

end PowerPlus
