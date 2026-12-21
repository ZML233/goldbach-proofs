import Conjectures.Goldbach.FcxSquareSmall.Constituents
import Conjectures.Goldbach.FctCube9.APBase
import Conjectures.Goldbach.FctCube9.AP3Strict

/-
SPDX-License-Identifier: Apache-2.0
Parametrization and descent in the exceptional quadratic class.
The parity and coprimality steps adapt Conjectures.Goldbach.FctCube9.APBase
and Conjectures.Goldbach.FctCube9.APBranches.
-/

namespace OrderTriple.SplitCase
open OAI.NumberTheory.Beal

variable {x y z k p w : ℕ}

private lemma opposite {a b c : ℤ} (hc : IsCoprime a b)
    (he : a^2 + 3*b^2 = c^3) : (a+b) % 2 = 1 := by
  by_contra hn
  have h : a % 2 = 1 ∧ b % 2 = 1 := by
    by_contra hno
    have hu : IsUnit (2:ℤ) := hc.isUnit_of_dvd' (by omega) (by omega)
    exact (by decide : ¬IsUnit (2:ℤ)) hu
  have ha : a^2 % 8 = 1 := by
    rw [sq,Int.mul_emod]
    rcases (show a % 8=1 ∨ a % 8=3 ∨ a % 8=5 ∨ a % 8=7 by omega) with e|e|e|e <;> rw [e] <;> decide
  have hb : b^2 % 8 = 1 := by
    rw [sq,Int.mul_emod]
    rcases (show b % 8=1 ∨ b % 8=3 ∨ b % 8=5 ∨ b % 8=7 by omega) with e|e|e|e <;> rw [e] <;> decide
  have hef : c^3 % 8 = 4 := by omega
  obtain ⟨d,rfl⟩ := Int.prime_two.dvd_of_dvd_pow (n:=3) (by omega : (2:ℤ) ∣ c^3)
  rw [mul_pow] at hef
  norm_num at hef

private lemma coprime_parts {r s : ℤ} (hc : IsCoprime r s) (ho : (r+s) % 2 = 1) :
    IsCoprime (r-s) (r+s) ∧ IsCoprime (r-s) (2*s) ∧ IsCoprime (r+s) (2*s) := by
  have h₁ : IsCoprime (r-s) s := by
    convert hc.add_mul_left_left (-1) using 1; ring
  have h₂ : IsCoprime (r+s) s := by
    convert hc.add_mul_left_left 1 using 1; ring
  have hd : IsCoprime (r-s) 2 :=
    (Int.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have ha : IsCoprime (r+s) 2 :=
    (Int.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  refine ⟨?_,hd.mul_right h₁,ha.mul_right h₂⟩
  convert (hd.mul_right h₁).add_mul_left_right 1 using 1; ring

private theorem finish {r s : ℤ} (hk : 4 ≤ k)
    (hr : r ≠ 0) (hs : s ≠ 0) (hc : IsCoprime r s) (ho : (r+s) % 2 = 1)
    (ht : (r-s).natAbs * (r+s).natAbs * s.natAbs = 3^k * w^(2*k+3)) : False := by
  let a := (r-s).natAbs
  let b := (r+s).natAbs
  let c := s.natAbs
  obtain ⟨hab,hac,hbc⟩ := coprime_parts hc ho
  have h₁ : a.Coprime b := Int.isCoprime_iff_nat_coprime.mp hab
  have h₂ : a.Coprime (2*c) := by
    simpa [a,c,Int.natAbs_mul] using Int.isCoprime_iff_nat_coprime.mp hac
  have h₃ : b.Coprime (2*c) := by
    simpa [b,c,Int.natAbs_mul] using Int.isCoprime_iff_nat_coprime.mp hbc
  have ha : a.Coprime c := h₂.coprime_dvd_right (dvd_mul_left _ _)
  have hb : b.Coprime c := h₃.coprime_dvd_right (dvd_mul_left _ _)
  have he : PrimitiveSum a b (2*c) := by
    refine ⟨?_,?_,?_,h₁,h₃,h₂,?_⟩ <;> dsimp only [a,b,c] <;> omega
  change a * b * c = _ at ht
  apply no_triple hk _ _ _ he (by unfold a b; omega)
  · exact constituent he.a_pos (h₁.mul_right ha) (by rwa [← mul_assoc])
  · exact constituent he.b_pos (h₁.symm.mul_right hb) (by rwa [← mul_assoc,mul_comm b a])
  exact constituent (Nat.pos_of_mul_pos_left he.c_pos) (ha.symm.mul_right hb.symm)
    (by rwa [mul_comm c])

private theorem with_three (hk : 4 ≤ k) (hx : 0 < x) (hw : 0 < w)
    (hc : x.Coprime (3*w^2)) (he : x^2+(3*w^2)^(2*k+3)=y^3) : False := by
  let b := 3^(k+1)*w^(2*k+3)
  have hb : 0 < b := by unfold b; positivity
  have h₃ : x.Coprime 3 := hc.coprime_dvd_right (dvd_mul_right _ _)
  have h₀ : x.Coprime w := hc.coprime_dvd_right
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) _)
  have hc' : IsCoprime (x:ℤ) b := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
    exact (h₃.pow_right _).mul_right (h₀.pow_right _)
  have he' : (x:ℤ)^2+3*(b:ℤ)^2=(y:ℤ)^3 := by
    have hzb : (3*w^2)^(2*k+3)=3*b^2 := by
      unfold b
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
      ring
    rw [hzb] at he
    exact_mod_cast he
  have hn : ¬ (3:ℤ) ∣ x := by
    exact_mod_cast Nat.prime_three.coprime_iff_not_dvd.mp h₃.symm
  obtain ⟨r,s,hr,hs,hc'',ho⟩ := FctCube9.AP.param FctCube9.norm_cube_param
    (opposite hc' he') hc' hn he'
  have hr' : r ≠ 0 := by intro h; rw [h,zero_mul] at hr; omega
  have hs' : s ≠ 0 := by intro h; rw [h,mul_zero,zero_mul] at hs; omega
  apply finish (w:=w) hk hr' hs' hc'' ho
  have hd : (b:ℤ)=3*((r-s)*(r+s)*s) := by rw [hs]; ring
  have hmul := congrArg Int.natAbs hd
  rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at hmul
  change 3^(k+1)*w^(2*k+3) = 3*((r-s).natAbs * (r+s).natAbs * s.natAbs) at hmul
  rw [pow_succ',mul_assoc] at hmul
  exact Nat.eq_of_mul_eq_mul_left (by decide) hmul.symm

private theorem identify (hx : 0 < x) (hz : 0 < z)
    (hs : IsSquare (3*x^2*z^(2*k+3))) : ∃ w, z = 3*w^2 := by
  obtain ⟨d,hd⟩ := hs
  let a := x*z^(k+1)
  have ha : 0 < a := by unfold a; positivity
  have he : a^2 * (3*z) = d^2 := by
    rw [sq d,← hd]
    unfold a
    ring
  have hdv : a ∣ d := (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp ⟨_,he.symm⟩
  obtain ⟨g,rfl⟩ := hdv
  rw [mul_pow a] at he
  have hg := Nat.eq_of_mul_eq_mul_left (pow_pos ha 2) he
  obtain ⟨w,rfl⟩ := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ g^2 from ⟨_,hg.symm⟩)
  exact ⟨w, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (hg.trans (by ring))⟩

theorem nonsquare (hp : 11 ≤ p) (ho : Odd p) (hx : 0 < x) (hz : 0 < z)
    (hc : x.Coprime z) (he : x^2+z^p=y^3) : ¬ IsSquare (3*x^2*z^p) := by
  let k := (p-3)/2
  have hk : 4 ≤ k := by unfold k; omega
  have hpk : p=2*k+3 := by obtain ⟨t,ht⟩ := ho; unfold k; omega
  rw [hpk] at he ⊢
  intro hs
  obtain ⟨w,rfl⟩ := identify hx hz hs
  exact with_three hk hx (by by_contra! h; have : w = 0 := by omega
                             rw [this] at hz; norm_num at hz) hc he

end OrderTriple.SplitCase
