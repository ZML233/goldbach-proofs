import Conjectures.Goldbach.FcxSquareSum.Builtp
import Conjectures.Goldbach.FcxValues.PositiveApply
import Conjectures.Goldbach.FcxValues.UnitCase
import Conjectures.Goldbach.FcxValues.FifteenQuintic
import Conjectures.Goldbach.FcxValues.FctCube12

/-
SPDX-License-Identifier: Apache-2.0
Assemble the three orderings and the general exponent argument.
The final case analysis adapts FctClose.
-/

namespace PrimeCubic

theorem bound {p : ℕ} (hp : 11 ≤ p) (hp' : p.Prime ∨ p = 25)
    (x y z : ℕ) (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (he : x^2+y^3=z^p ∨ x^2+z^p=y^3 ∨ y^3+z^p=x^2) :
    max (x^2) (max (y^3) (z^p)) ≤ 902576261010649 := by
  have hAll := PositiveGrid.Verify.clear_all PositiveGrid.Verify.pdone PositiveGrid.Verify.pzero
  rcases he with h|h|h
  · have hu := PositiveGrid.power hAll hp hp' hx hy hz hxy hxz hyz h
    omega
  · have hu : y^3 ≤ 902576261010649 :=
      EndGrid.close LargeProfile.Extended.pos_table
        (HighGrid.Verify.clear_all HighGrid.Verify.ndone HighGrid.Verify.nzero)
        (EndGrid.Verify.clear_all EndGrid.Verify.ndone EndGrid.Verify.nzero)
        hp hp' hx hy hz hxy hxz hyz h (by omega) le_rfl (by omega)
    omega
  have hu := PositiveGrid.sum hAll hp hp' hx hy hz hxy hxz hyz h
  omega

end PrimeCubic

namespace CombinedBound
open Conjectures.Goldbach

def Cut (j k : ℕ) : Prop :=
  ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
    (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
    max (x^2) (max (y^j) (z^k)) ≤ 902576261010649

private def good (k : ℕ) : Prop :=
  k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 12 ∨ k = 15 ∨ (11 ≤ k ∧ (k.Prime ∨ k = 25))

private theorem divisor (m : ℕ) (hm : 7 ≤ m) : ∃ k, k ∣ m ∧ good k := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm' : m ≤ 36
    · have h : ∀ m : Fin 37, 7 ≤ m.val → ∃ k : Fin 37, k.val ∣ m.val ∧ good k.val := by
        unfold good
        decide +kernel
      obtain ⟨k, hk, hg⟩ := h ⟨m,by omega⟩ hm
      exact ⟨k.val,hk,hg⟩
    by_cases hp : Nat.Prime m
    · exact ⟨m,dvd_refl _,by unfold good; right; right; right; right; right; right; exact ⟨by omega,.inl hp⟩⟩
    obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
    by_cases h : 7 ≤ a
    · obtain ⟨k,hk,hg⟩ := ih a ha h
      exact ⟨k, dvd_trans hk (hab ▸ Nat.dvd_mul_right a b), hg⟩
    have h' : 7 ≤ b := by
      by_contra! h₀
      exact hm' (hab ▸ Nat.mul_le_mul (show a ≤ 6 by omega) (show b ≤ 6 by omega))
    obtain ⟨k,hk,hg⟩ := ih b hb h'
    exact ⟨k, dvd_trans hk (hab ▸ Nat.dvd_mul_left b a), hg⟩

variable (h8 : Cut 3 8) (h10 : Cut 3 10)
include h8 h10

private theorem selected {k : ℕ} (hk : good k) : Cut 3 k := by
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|⟨hp,hk⟩
  · exact FctCube7
  · exact h8
  · exact FctCube9
  · exact h10
  · exact twelve
  · exact SquareLarge.fifteen
  exact PrimeCubic.bound hp hk

private theorem cube {n : ℕ} (hn : 7 ≤ n) : Cut 3 n := by
  intro x y z hx hy hz hxy hxz hyz he
  obtain ⟨k,⟨d,hd⟩,hk⟩ := divisor n hn
  have hd' : d ≠ 0 := by rintro rfl; simp at hd; omega
  rw [hd,Nat.mul_comm k d,pow_mul] at he ⊢
  exact selected h8 h10 hk x y (z^d) hx hy (Nat.one_lt_pow hd' hz) hxy
    (hxz.pow_right d) (hyz.pow_right d) he

theorem bound (x a y b z c : ℕ) (hx0 : 0 < x) (hy0 : 0 < y) (hz0 : 0 < z)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (h : a*b+b*c+c*a < a*b*c)
    (hxy : Nat.Coprime x y) (hle : x^a ≤ y^b) (he : x^a+y^b = z^c) :
    z^c ≤ 902576261010649 := by
  by_contra! hl
  have hz : 1 < z := by
    by_contra! h0
    rw [show z = 1 by omega, one_pow] at hl
    omega
  have hy : 1 < y := by
    by_contra! h0
    rw [show y = 1 by omega, one_pow] at he hle
    omega
  have hx : 1 < x := by
    by_contra! h0
    rw [show x = 1 by omega, one_pow] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := unit_gap z y c b hz hy hc hb (by omega)
    norm_num at hl
  have hs : a = 2 ∨ b = 2 ∨ c = 2 := by
    by_contra! ho
    obtain ⟨p,hp,hpx,hpy,_⟩ := OAI.NumberTheory.Beal.imbalanced_beal x y z a b c hx0 hy0 hz0 (by omega) (by omega) (by omega) he
    have hd := Nat.dvd_gcd hpx hpy
    rw [hxy.gcd_eq_one] at hd
    exact hp.ne_one (Nat.eq_one_of_dvd_one hd)
  have ordered (j k : ℕ) (hj : 2 ≤ j) (hk : j ≤ k) (ht : 2*j+j*k+2*k < 2*j*k) : Cut j k := by
    by_cases e : j = 2
    · subst j; omega
    by_cases f : j = 3
    · subst j; exact cube h8 h10 (n:=k) (by omega)
    by_cases g : j = 4
    · subst j; exact LargePairReview.quarticBound k (by omega)
    exact FctLargepair j k (by omega) hk
  have cp : Nat.Coprime (x^a) (y^b) := (hxy.pow_left a).pow_right b
  have hxz : Nat.Coprime x z := by
    rw [← Nat.coprime_pow_left_iff (show 0 < a by omega),
      ← Nat.coprime_pow_right_iff (show 0 < c by omega), ← he, Nat.coprime_self_add_right]
    exact cp
  have hyz : Nat.Coprime y z := by
    rw [← Nat.coprime_pow_left_iff (show 0 < b by omega),
      ← Nat.coprime_pow_right_iff (show 0 < c by omega), ← he, Nat.coprime_add_self_right]
    exact cp.symm
  rcases hs with rfl | rfl | rfl
  · rcases le_total b c with hk | hk
    · have bound := ordered b c hb hk (by nlinarith only [h]) x y z hx hy hz hxy hxz hyz (by omega)
      omega
    · have bound := ordered c b hc hk (by nlinarith only [h]) x z y hx hz hy hxz hxy hyz.symm (by omega)
      omega
  · rcases le_total a c with hk | hk
    · have bound := ordered a c ha hk (by nlinarith only [h]) y x z hy hx hz hxy.symm hyz hxz (by omega)
      omega
    · have bound := ordered c a hc hk (by nlinarith only [h]) y z x hy hz hx hyz hxy.symm hxz.symm (by omega)
      omega
  · rcases le_total a b with hk | hk
    · have bound := ordered a b ha hk (by nlinarith only [h]) z x y hz hx hy hxz.symm hyz.symm hxy (by omega)
      omega
    · have bound := ordered b a hb hk (by nlinarith only [h]) z y x hz hy hx hyz.symm hxz.symm hxy.symm (by omega)
      omega


end CombinedBound
