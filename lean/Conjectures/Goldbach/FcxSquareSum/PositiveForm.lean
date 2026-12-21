import Conjectures.Goldbach.FcxSquareLarge.PowerSum
import Conjectures.Goldbach.FcxSquareLarge.EndLedger

/-
SPDX-License-Identifier: Apache-2.0
A common input for a square plus a cube and a square minus a cube.
Adapted from FcxSquareLarge.EndForm and EndMod.
-/
namespace PositiveGrid
open SquareSmall SquareLarge

structure Input (z D : ℤ) (f : Form) : Prop where
  good : f.good
  hd : f.disc = z
  ha : f.a = D
  hz : 0 < z
  hD : 0 < D
  hA : f.A ≠ 0
  cop : IsCoprime f.A f.disc
  cpA : IsCoprime D f.A
  cpJ : IsCoprime D f.J
  pow : ∃ k : ℕ, D = z^k ∧ 0 < k
  heights : ∃ M : ℤ, f.A^3 ≤ M ∧ z*D^2 ≤ M ∧ M ≤ 2^210 ∧ M^3 ≤ 16*(z*D^2)^4
  nine : 3 ∣ z → 9 ∣ D

def Solves (z D : ℤ) (g : Form) : Prop :=
  ∃ (f : Form) (u v r s : ℤ), Input z D f ∧ (u*s-v*r)^2 = 1 ∧ g = f.move u v r s

namespace Input
variable {z D n u v : ℤ} {f : Form}

lemma active_three (hi : Input z D f) (ht : 3 ∣ z) (u v : ℤ) : 3 ∣ f.F u v := by
  have hd : 3 ∣ f.disc := hi.hd.symm ▸ ht
  obtain ⟨k,hk,hp⟩ := hi.pow
  have hD : 3 ∣ f.a := by rw [hi.ha,hk]; exact dvd_pow ht hp.ne'
  have hc := hi.cop.symm.of_isCoprime_of_dvd_left hd
  apply (hc.pow_right (n:=3)).dvd_of_dvd_mul_left
  rw [Form.cubic hi.good]
  refine dvd_add (dvd_mul_of_dvd_left hD _) (dvd_mul_of_dvd_right ?_ _)
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hd _)) _

lemma congruence (hi : Input z D f) (hn : n ∣ D) (hF : n ∣ f.F u v) :
    n ∣ v*(3*f.A*f.H u v + 4*f.disc*v^2) := by
  rw [← Form.T_eq]
  apply (hi.cpJ.of_isCoprime_of_dvd_left hn).dvd_of_dvd_mul_left
  have ha : n ∣ f.a := hi.ha.symm ▸ hn
  apply (dvd_add_right (dvd_mul_of_dvd_left ha (f.S u v))).mp
  rw [← Form.cubic hi.good]
  exact dvd_mul_of_dvd_right hF _

lemma divide (hi : Input z D f) (h : Modular z D n (f.F u v) (f.H u v)) :
    n ∣ v := by
  obtain ⟨k,hk,_⟩ := hi.pow
  have hd : D ∣ f.disc^k := by
    rw [hk,hi.hd]

  rcases h with ⟨hn,hF,hc⟩|⟨h₉,hn,hF,hc⟩
  · apply IsCoprime.dvd_of_dvd_mul_right _ (hi.congruence hn hF)
    have h₁ := (hi.cpA.of_isCoprime_of_dvd_left hn).mul_right hc
    convert coprime_add_power h₁ (hn.trans hd) (4*v^2) using 1
    ring
  have ht : n ∣ D := (dvd_mul_left _ _).trans hn
  have h₀ : (9:ℤ) ∣ f.disc := by rwa [hi.hd]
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


lemma track (hi : Input z D f) (hz : 3 ∣ z) (hv : 3 ∣ v)
    (hn : 3*n ∣ D) (hF : 3*n ∣ f.F u v) (hc : IsCoprime n (f.H u v)) : n ∣ v := by
  have ht : n ∣ D := (dvd_mul_left _ _).trans hn
  have h₀ : 3 ∣ f.disc := by rwa [hi.hd]
  obtain ⟨b,hb⟩ := h₀
  obtain ⟨k,hk,_⟩ := hi.pow
  have hd : n ∣ f.disc^k := ht.trans (hk.dvd.trans (pow_dvd_pow_of_dvd (by
    rw [hi.hd]) _))
  have hx : n ∣ (b*v)^k := hd.trans (pow_dvd_pow_of_dvd (by
    obtain ⟨t,rfl⟩ := hv
    exact ⟨t,by rw [hb]; ring⟩) _)
  have h₁ := (hi.cpA.of_isCoprime_of_dvd_left ht).mul_right hc
  have hh := hi.congruence hn hF
  rw [hb,show v*(3*f.A*f.H u v + 4*(3*b)*v^2) =
    3*(v*(f.A*f.H u v + b*v*(4*v))) by ring] at hh
  exact (coprime_add_power h₁ hx (4*v)).dvd_of_dvd_mul_right
    ((mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)).mp hh)

end Input
end PositiveGrid
