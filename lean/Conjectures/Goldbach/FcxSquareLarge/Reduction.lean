import Conjectures.Goldbach.FcxSquareLarge.PowerSum
import Conjectures.Goldbach.FctCube8
import Conjectures.Goldbach.FctCube10
import Conjectures.Goldbach.FctCube12
import Conjectures.Goldbach.FcxSquareLarge.FifteenQuintic
import Conjectures.Goldbach.FctLargepair
import Conjectures.Goldbach.FcxSquareSmall.Solution
import Conjectures.Goldbach.FcxSquareSmall.Fullp
import Conjectures.Goldbach.FcxSquareSmall.ZeroFullp

/-
SPDX-License-Identifier: Apache-2.0
Reduction of the larger-square case to signed cubes with a smaller high power.
-/

namespace SquareLarge
open Conjectures.Goldbach SquareSmall

private def Cut (j k : ℕ) : Prop :=
  ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
    (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
    max (x^2) (max (y^j) (z^k)) ≤ SquareSmall.top

def Remaining : Prop :=
  ∀ p : ℕ, 11 ≤ p → (p.Prime ∨ p = 25) →
    ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z →
    x.Coprime y → x.Coprime z → y.Coprime z →
    x^2 + z^p = y^3 → z^p ≤ x^2 → y^3 ≤ SquareSmall.top

private def Driven (neg : Bool) (x y z n : ℕ) : Prop :=
  if neg then x^2+z^n=y^3 ∧ z^n ≤ x^2 else x^2+y^3=z^n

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

variable (hRem : Remaining)
include hRem

private theorem selected {neg : Bool} {k : ℕ} (hk : good k)
    {x y z : ℕ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (he : Driven neg x y z k) : max (x^2) (max (y^3) (z^k)) ≤ top := by
  have hh : x^2+y^3=z^k ∨ x^2+z^k=y^3 ∨ y^3+z^k=x^2 := by
    unfold Driven at he
    split at he <;> omega
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|⟨hp,hk⟩
  · exact FctCube7 x y z hx hy hz hxy hxz hyz hh
  · exact FctCube8 x y z hx hy hz hxy hxz hyz hh
  · exact FctCube9 x y z hx hy hz hxy hxz hyz hh
  · exact FctCube10 x y z hx hy hz hxy hxz hyz hh
  · exact FctCube12 x y z hx hy hz hxy hxz hyz hh
  · exact SquareLarge.fifteen x y z hx hy hz hxy hxz hyz hh
  unfold Driven at he
  split at he
  · have h := hRem k hp hk x y z hx hy hz hxy hxz hyz he.1 he.2
    omega
  have h := powerSum (SquareSmall.Verify.clear_all SquareSmall.Verify.pdone SquareSmall.Verify.pzero) he hp hk hx hy hz hxy hxz hyz
  omega

private theorem cube {neg : Bool} {n : ℕ} (hn : 7 ≤ n)
    {x y z : ℕ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (he : Driven neg x y z n) : max (x^2) (max (y^3) (z^n)) ≤ top := by
  obtain ⟨k,⟨d,hd⟩,hk⟩ := divisor n hn
  have hd' : d ≠ 0 := by rintro rfl; simp at hd; omega
  unfold Driven at he
  rw [hd,Nat.mul_comm k d,pow_mul] at he ⊢
  exact selected hRem (neg:=neg) hk hx hy (Nat.one_lt_pow hd' hz) hxy
    (hxz.pow_right d) (hyz.pow_right d) he

theorem bound
    {x y z b c : ℕ} (hx : 1 < x) (hy : 1 < y) (hz₀ : 0 < z) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (ht : 2*b+b*c+c*2 < 2*b*c) (hxy : x.Coprime y)
    (hl : y^b ≤ x^2) (he : x^2+y^b = z^c) : z^c ≤ top := by
  have hx' : 1 < x^2 := Nat.one_lt_pow (by decide) hx
  have hz : 1 < z := by
    by_contra! h₀
    rw [show z = 1 by omega,one_pow] at he
    omega
  have cp : Nat.Coprime (x^2) (y^b) := (hxy.pow_left _).pow_right _
  have hxz : Nat.Coprime x z := by
    rw [← Nat.coprime_pow_left_iff (show 0 < 2 by decide),
      ← Nat.coprime_pow_right_iff (show 0 < c by omega),← he,Nat.coprime_self_add_right]
    exact cp
  have hyz : Nat.Coprime y z := by
    rw [← Nat.coprime_pow_left_iff (show 0 < b by omega),
      ← Nat.coprime_pow_right_iff (show 0 < c by omega),← he,Nat.coprime_add_self_right]
    exact cp.symm
  by_cases h : b = 3
  · subst b
    have h₁ := cube hRem (neg:=false) (n:=c) (by omega) hx hy hz hxy hxz hyz he
    omega
  by_cases h' : c = 3
  · subst c
    have h₁ := cube hRem (neg:=true) (n:=b) (by omega) hx hz hy hxz hxy hyz.symm ⟨he,hl⟩
    omega
  have ordered (j k : ℕ) (hj : 2 ≤ j) (hj' : j ≠ 3) (hk : j ≤ k)
      (ht' : 2*j+j*k+2*k < 2*j*k) : Cut j k := by
    by_cases h₂ : j = 2
    · subst j; omega
    by_cases h₄ : j = 4
    · subst j; exact LargePairReview.quarticBound k (by omega)
    exact FctLargepair j k (by omega) hk
  rcases le_total b c with hk|hk
  · have hh := ordered b c hb h hk (by nlinarith only [ht]) x y z hx hy hz hxy hxz hyz (.inl he)
    omega
  have hh := ordered c b hc h' hk (by nlinarith only [ht]) x z y hx hz hy hxz hxy hyz.symm
    (.inr (.inl he))
  omega

end SquareLarge
