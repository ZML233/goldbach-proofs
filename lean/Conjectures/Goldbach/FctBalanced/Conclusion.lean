import Conjectures.Goldbach.FctBalanced.LargePowerSum
import Conjectures.Goldbach.FctBalanced.ShortCombine
import Conjectures.Goldbach.FctBalanced.GridApply
import Conjectures.Goldbach.FctCube10
import Conjectures.Goldbach.FctCube12
import Conjectures.Goldbach.FctCube15
import Conjectures.Goldbach.FctCube8
import Conjectures.Goldbach.FctLargepair
import Conjectures.Goldbach.FcxSquareSmall.Fulln
import Conjectures.Goldbach.FcxSquareSmall.Fullp
import Conjectures.Goldbach.FcxSquareSmall.Solution
import Conjectures.Goldbach.FcxSquareSmall.ZeroFulln
import Conjectures.Goldbach.FcxSquareSmall.ZeroFullp
import Conjectures.Goldbach.FctBalanced.BConjecture

/-
SPDX-License-Identifier: Apache-2.0
Combining the three orientations of the cube and the other exponents.
The general exponent arguments adapt FctClose and FcxSquareSmall.Finish.
-/

namespace Imbalanced
open Conjectures.Goldbach SquareSmall

private theorem allForms : ∀ neg g, SquareSmall.Clear neg g := by
  intro neg
  cases neg
  · exact SquareSmall.Verify.clear_all SquareSmall.Verify.pdone SquareSmall.Verify.pzero
  exact SquareSmall.Verify.clear_all SquareSmall.Verify.ndone SquareSmall.Verify.nzero

private def Cut (j k : ℕ) : Prop :=
  ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
    (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
    max (x^2) (max (y^j) (z^k)) ≤ SquareSmall.top

private def Pair (u v w : ℕ) := u+v=w ∧ 16*(min u v)^4 < w^3

private theorem Pair.symm {u v w : ℕ} (h : Pair u v w) : Pair v u w := by
  unfold Pair
  rwa [Nat.add_comm,min_comm]

private def Boundary (j k : ℕ) : Prop :=
  ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → x.Coprime y → x.Coprime z → y.Coprime z →
    (Pair (x^2) (y^j) (z^k) ∨ Pair (x^2) (z^k) (y^j) ∨ Pair (y^j) (z^k) (x^2)) →
    max (x^2) (max (y^j) (z^k)) ≤ 902576261010649

private theorem ofCut {j k : ℕ} (h : Cut j k) : Boundary j k := by
  intro x y z hx hy hz hxy hxz hyz he
  apply h x y z hx hy hz hxy hxz hyz
  rcases he with h₁|h₁|h₁
  · exact .inl h₁.1
  · exact .inr (.inl h₁.1)
  exact .inr (.inr h₁.1)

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

variable (hAll : ∀ neg g, HighGrid.Clear neg g)
variable (hShort : ∀ g, ShortGrid.Clear false g)
include hAll hShort

private theorem selected {k : ℕ} (hk : good k) : Boundary 3 k := by
  intro x y z hx hy hz hxy hxz hyz he
  have hh : x^2+y^3=z^k ∨ x^2+z^k=y^3 ∨ y^3+z^k=x^2 := by
    rcases he with h₁|h₁|h₁
    · exact .inl h₁.1
    · exact .inr (.inl h₁.1)
    exact .inr (.inr h₁.1)
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|⟨hp,hk⟩
  · exact FctCube7 x y z hx hy hz hxy hxz hyz hh
  · exact FctCube8 x y z hx hy hz hxy hxz hyz hh
  · exact FctCube9 x y z hx hy hz hxy hxz hyz hh
  · exact FctCube10 x y z hx hy hz hxy hxz hyz hh
  · exact FctCube12 x y z hx hy hz hxy hxz hyz hh
  · exact FctCube15 x y z hx hy hz hxy hxz hyz hh
  rcases he with ⟨h,_⟩|⟨h,hs⟩|⟨h,hs⟩
  · have h₁ := SquareLarge.powerSum (allForms false) h hp hk hx hy hz hxy hxz hyz
    unfold top at h₁
    omega
  · rcases le_total (x^2) (z^k) with hle|hle
    · exact SquareSmall.high allForms (neg:=true) hp hk hx hy hz hxy hxz hyz ⟨h,hle⟩
    rw [min_eq_right hle] at hs
    have h₁ := HighGrid.high hAll (neg:=true) hp hk hx hy hz hxy hxz hyz h
      (by omega) (by omega) (by omega) hs
    omega
  rcases le_total (y^3) (z^k) with hle|hle
  · rw [min_eq_left hle] at hs
    have h₁ := ShortGrid.shortDominant hShort h hle hs hp hk hx hy hz hxy hxz hyz
    unfold ShortGrid.top at h₁
    omega
  rw [min_eq_right hle] at hs
  have h₁ := HighGrid.high hAll (neg:=false) hp hk hx hy hz hxy hxz hyz h
    (by omega) (by omega) hle hs
  omega

private theorem cube {n : ℕ} (hn : 7 ≤ n) : Boundary 3 n := by
  intro x y z hx hy hz hxy hxz hyz he
  obtain ⟨k,⟨d,hd⟩,hk⟩ := divisor n hn
  have hd' : d ≠ 0 := by rintro rfl; simp at hd; omega
  rw [hd,Nat.mul_comm k d,pow_mul] at he ⊢
  exact selected hAll hShort hk x y (z^d) hx hy (Nat.one_lt_pow hd' hz) hxy
    (hxz.pow_right d) (hyz.pow_right d) he

theorem finish (x a y b z c : ℕ) (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (h : a*b+b*c+c*a < a*b*c)
    (hxy : Nat.Coprime x y) (hle : x^a ≤ y^b) (he : x^a+y^b = z^c)
    (hl : 902576261010649 < z^c) (hsmall : 16*(x^a)^4 < (z^c)^3) : False := by
  have hs : a = 2 ∨ b = 2 ∨ c = 2 := by
    by_contra! ho
    obtain ⟨p,hp,hpx,hpy,_⟩ := OAI.NumberTheory.Beal.imbalanced_beal x y z a b c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) he
    have hd := Nat.dvd_gcd hpx hpy
    rw [hxy.gcd_eq_one] at hd
    exact hp.ne_one (Nat.eq_one_of_dvd_one hd)
  have ordered (j k : ℕ) (hj : 2 ≤ j) (hk : j ≤ k) (ht : 2*j+j*k+2*k < 2*j*k) : Boundary j k := by
    by_cases e : j = 2
    · subst j; omega
    by_cases f : j = 3
    · subst j; exact cube hAll hShort (by omega)
    by_cases g : j = 4
    · subst j
      exact ofCut (LargePairReview.quarticBound k (by omega))
    exact ofCut (FctLargepair j k (by omega) hk)
  have cp : Nat.Coprime (x^a) (y^b) := (hxy.pow_left a).pow_right b
  have hxz : Nat.Coprime x z := by
    rw [← Nat.coprime_pow_left_iff (show 0 < a by omega),
      ← Nat.coprime_pow_right_iff (show 0 < c by omega), ← he, Nat.coprime_self_add_right]
    exact cp
  have hyz : Nat.Coprime y z := by
    rw [← Nat.coprime_pow_left_iff (show 0 < b by omega),
      ← Nat.coprime_pow_right_iff (show 0 < c by omega), ← he, Nat.coprime_add_self_right]
    exact cp.symm
  have pair : Pair (x^a) (y^b) (z^c) := ⟨he,by rw [min_eq_left hle]; exact hsmall⟩
  rcases hs with rfl | rfl | rfl
  · rcases le_total b c with hk | hk
    · have bound := ordered b c hb hk (by nlinarith only [h]) x y z hx hy hz hxy hxz hyz (.inl pair)
      omega
    · have bound := ordered c b hc hk (by nlinarith only [h]) x z y hx hz hy hxz hxy hyz.symm (.inr (.inl pair))
      omega
  · rcases le_total a c with hk | hk
    · have bound := ordered a c ha hk (by nlinarith only [h]) y x z hy hx hz hxy.symm hyz hxz (.inl pair.symm)
      omega
    · have bound := ordered c a hc hk (by nlinarith only [h]) y z x hy hz hx hyz hxy.symm hxz.symm (.inr (.inl pair.symm))
      omega
  · rcases le_total a b with hk | hk
    · have bound := ordered a b ha hk (by nlinarith only [h]) z x y hz hx hy hxz.symm hyz.symm hxy (.inr (.inr pair))
      omega
    · have bound := ordered b a hb hk (by nlinarith only [h]) z y x hz hy hx hyz.symm hxz.symm hxy.symm (.inr (.inr pair.symm))
      omega


end Imbalanced
