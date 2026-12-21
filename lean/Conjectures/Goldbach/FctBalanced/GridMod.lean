import Conjectures.Goldbach.FctBalanced.GridForm

/-
SPDX-License-Identifier: Apache-2.0
Congruences on a second column. The modular argument uses
FcxSquareSmall.Direction, with an extra branch for discriminant three.
-/
namespace HighGrid
open SquareSmall

def Legal (neg : Bool) (z D n F H : ℤ) : Prop :=
  Modular z D n F H ∨
  (neg = false ∧ z = 3 ∧ 3*n ∣ D ∧ 3*n ∣ F ∧ IsCoprime n H)

def Witness (neg : Bool) (z D n : ℤ) (g : Form) (u v : ℤ) :=
  IsCoprime u v ∧ |g.F u v| ≠ D ∧ Legal neg z D n (g.F u v) (g.H u v)

namespace Input
variable {neg : Bool} {z D n u v : ℤ} {f : Form}

lemma congruence (hi : Input neg z D f) (hn : n ∣ D) (hF : n ∣ f.F u v) :
    n ∣ v*(3*f.A*f.H u v + 4*f.disc*v^2) := by
  rw [← Form.T_eq]
  apply (hi.cpJ.of_isCoprime_of_dvd_left hn).dvd_of_dvd_mul_left
  have ha : n ∣ f.a := hi.ha.symm ▸ hn
  apply (dvd_add_right (dvd_mul_of_dvd_left ha (f.S u v))).mp
  rw [← Form.cubic hi.good]
  exact dvd_mul_of_dvd_right hF _

lemma divide (hi : Input neg z D f) (h : Modular z D n (f.F u v) (f.H u v)) :
    n ∣ v := by
  obtain ⟨k,hk,_⟩ := hi.pow
  have hd : D ∣ f.disc^k := by
    rw [hk,hi.hd]
    split
    · exact pow_dvd_pow_of_dvd (dvd_neg.mpr (dvd_refl _)) _
    exact dvd_refl _
  rcases h with ⟨hn,hF,hc⟩|⟨h₉,hn,hF,hc⟩
  · apply IsCoprime.dvd_of_dvd_mul_right _ (hi.congruence hn hF)
    have h₁ := (hi.cpA.of_isCoprime_of_dvd_left hn).mul_right hc
    convert coprime_add_power h₁ (hn.trans hd) (4*v^2) using 1
    ring
  have ht : n ∣ D := (dvd_mul_left _ _).trans hn
  have h₀ : (9:ℤ) ∣ f.disc := by rw [hi.hd]; split <;> simp [h₉]
  obtain ⟨b,hb⟩ := h₀
  have hx : n ∣ (3*b)^(2*k) := by
    rw [pow_mul]
    exact (ht.trans hd).trans (pow_dvd_pow_of_dvd ⟨b,by rw [hb]; ring⟩ _)
  have h₁ := (hi.cpA.of_isCoprime_of_dvd_left ht).mul_right hc
  have hh := hi.congruence hn hF
  rw [hb,show v*(3*f.A*f.H u v + 4*(9*b)*v^2) =
    3*(v*(f.A*f.H u v + 3*b*(4*v^2))) by ring] at hh
  exact (coprime_add_power h₁ hx (4*v^2)).dvd_of_dvd_mul_right
    ((mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)).mp hh)

private lemma square_mod (a : ℤ) : a^2 % 3 = 0 ∨ a^2 % 3 = 1 := by
  rw [sq,Int.mul_emod]
  rcases (show a % 3=0 ∨ a % 3=1 ∨ a % 3=2 by omega) with h|h|h <;> rw [h] <;> decide

lemma divide_three (hi : Input false 3 D f) (hn : 3*n ∣ D)
    (hf : 3*n ∣ f.F u v) (hc : IsCoprime n (f.H u v)) : n ∣ v := by
  have h := hi.congruence hn hf
  have hd : f.disc = 3 := hi.hd
  have hh := f.hess u v
  rw [hd] at hh h
  rw [show v*(3*f.A*f.H u v+4*3*v^2)=3*(v*(f.A*f.H u v + 4*v^2)) by ring] at h
  have hv := (mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)).mp h
  apply IsCoprime.dvd_of_dvd_mul_right _ hv
  have ht : n ∣ D := (dvd_mul_left n 3).trans hn
  have hA := (hi.cpA.of_isCoprime_of_dvd_left ht).mul_right hc
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd
  intro p hp hp₁ hp₂
  obtain ⟨k,hk,_⟩ := hi.pow
  have hd' := Int.natCast_dvd.mp ((Int.natCast_dvd.mpr hp₁).trans ht)
  rw [hk,Int.natAbs_pow] at hd'
  have hp₃ : p ∣ 3 := hp.dvd_of_dvd_pow hd'
  have hp' := (Nat.dvd_prime Nat.prime_three).mp hp₃
  have hp₄ := hp'.resolve_left hp.ne_one
  have hn' := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hp₁
    (Int.isCoprime_iff_nat_coprime.mp hA))
  subst p
  have hn'' : ¬(3:ℤ) ∣ f.A*f.H u v := fun h => hn' (Int.natCast_dvd.mp h)
  have ht' := Int.natCast_dvd.mpr hp₂
  norm_num at ht'
  have hq := square_mod (f.h u v)
  have hv' := square_mod v
  omega

lemma denominator (hi : Input neg z D f) (hw : Witness neg z D n f u v) :
    n ∣ v ∧ v ≠ 0 := by
  obtain ⟨hc,hne,hm⟩ := hw
  constructor
  · rcases hm with hm|⟨rfl,rfl,hn,hf,hh⟩
    · exact hi.divide hm
    exact hi.divide_three hn hf hh
  rintro rfl
  have hu := Int.isUnit_iff.mp (hc.isUnit_of_dvd (dvd_zero _))
  have hD := hi.hD
  rcases hu with h|h <;> simp [Form.F,h,hi.ha,abs_of_pos hD] at hne

end Input
end HighGrid
