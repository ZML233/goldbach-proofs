import Conjectures.Goldbach.FcxSquareSum.PositiveApply
import Conjectures.Goldbach.FcxSquareSum.Builtp
import Conjectures.Goldbach.FcxSquareSum.FifteenQuintic
import Conjectures.Goldbach.FctCube8
import Conjectures.Goldbach.FctCube10
import Conjectures.Goldbach.FctCube12
import Conjectures.Goldbach.FctLargepair

/-
SPDX-License-Identifier: Apache-2.0
Reduction of the square on the right to cubes and reduced high powers.
-/
namespace SquareSum
open Conjectures.Goldbach SquareSmall

private def Cut (j k : ℕ) : Prop :=
  ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
    (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
    max (x^2) (max (y^j) (z^k)) ≤ SquareSmall.top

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

private theorem selected {k : ℕ} (hk : good k)
    {x y z : ℕ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (he : y^3+z^k=x^2) : max (x^2) (max (y^3) (z^k)) ≤ top := by
  have hh : x^2+y^3=z^k ∨ x^2+z^k=y^3 ∨ y^3+z^k=x^2 := by
      exact .inr (.inr he)
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|⟨hp,hk⟩
  · exact FctCube7 x y z hx hy hz hxy hxz hyz hh
  · exact FctCube8 x y z hx hy hz hxy hxz hyz hh
  · exact FctCube9 x y z hx hy hz hxy hxz hyz hh
  · exact FctCube10 x y z hx hy hz hxy hxz hyz hh
  · exact FctCube12 x y z hx hy hz hxy hxz hyz hh
  · exact SquareSum.fifteen x y z hx hy hz hxy hxz hyz hh
  have h : x^2 ≤ top := PositiveGrid.sum
    (PositiveGrid.Verify.clear_all PositiveGrid.Verify.pdone PositiveGrid.Verify.pzero)
    hp hk hx hy hz hxy hxz hyz he
  omega

private theorem cube {n : ℕ} (hn : 7 ≤ n)
    {x y z : ℕ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (he : y^3+z^n=x^2) : max (x^2) (max (y^3) (z^n)) ≤ top := by
  obtain ⟨k,⟨d,hd⟩,hk⟩ := divisor n hn
  have hd' : d ≠ 0 := by rintro rfl; simp at hd; omega
  rw [hd,Nat.mul_comm k d,pow_mul] at he ⊢
  exact selected hk hx hy (Nat.one_lt_pow hd' hz) hxy
    (hxz.pow_right d) (hyz.pow_right d) he

theorem bound
    {x y z b c : ℕ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (ht : 2*b+b*c+c*2 < 2*b*c)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (he : y^b+z^c = x^2) : x^2 ≤ top := by
  by_cases h : b = 3
  · subst b
    have h₁ := cube (n:=c) (by omega) hx hy hz hxy hxz hyz he
    omega
  by_cases h' : c = 3
  · subst c
    have h₁ := cube (n:=b) (by omega) hx hz hy hxz hxy hyz.symm
      ((Nat.add_comm _ _).trans he)
    omega
  have ordered (j k : ℕ) (hj : 2 ≤ j) (hj' : j ≠ 3) (hk : j ≤ k)
      (ht' : 2*j+j*k+2*k < 2*j*k) : Cut j k := by
    by_cases h₂ : j = 2
    · subst j; omega
    by_cases h₄ : j = 4
    · subst j; exact LargePairReview.quarticBound k (by omega)
    exact FctLargepair j k (by omega) hk
  rcases le_total b c with hk|hk
  · have hh := ordered b c hb h hk (by nlinarith only [ht]) x y z hx hy hz hxy hxz hyz (.inr (.inr he))
    omega
  have hh := ordered c b hc h' hk (by nlinarith only [ht]) x z y hx hz hy hxz hxy hyz.symm
    (.inr (.inr ((Nat.add_comm _ _).trans he)))
  omega

end SquareSum
