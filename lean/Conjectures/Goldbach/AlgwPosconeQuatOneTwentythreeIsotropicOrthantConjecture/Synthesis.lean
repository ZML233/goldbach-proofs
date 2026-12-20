import Conjectures.Goldbach.AlgwPosconeQuatOneTwentythreeIsotropicOrthantConjecture.Bounds
import Conjectures.Goldbach.AlgwPosconeQuatOneTwentythreeIsotropicOrthantConjecture.LocalSeries

-- SPDX-License-Identifier: Apache-2.0
-- Adapted for coefficients (1,1,23,23) from the Goldbach community proof
-- AlgwPosconeQuatOneFifteenIsotropicOrthantConjecture by lishuchen0625-cyber
-- (goldbach-proofs, ee91412df). The original attribution also applies below.

namespace Pos23Scale
open Pos15Scale
open Pos23Factor Pos23Count Pos15Model Finset
noncomputable section
variable {b m K C : ℝ} {M X n R w x y z J T : ℕ}

lemma Target.volume (t : Target X w x y z) :
    (X:ℝ)^4 / 16 ≤ ((cells w x y z).card:ℝ) := by
  have h (a : ℕ) (ha : X ≤ a) : (X:ℝ)/2 ≤ ((Icc 1 (a-1)).card:ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    have := t.hx
    exact_mod_cast (show X ≤ (Icc 1 (a-1)).card * 2 by rw [Nat.card_Icc]; omega)
  simp only [cells,card_product,Nat.cast_mul]
  rw [show (X:ℝ)^4 / 16 = (X/2:ℝ)*(X/2*(X/2*(X/2))) by ring]
  exact mul_le_mul (h w t.lw) (mul_le_mul (h x t.lx)
    (mul_le_mul (h y t.ly) (h z t.lz) (by positivity) (by positivity))
    (by positivity) (by positivity)) (by positivity) (by positivity)

variable (s : Setup b m K C M X n R w x y z J T)
include s

lemma Setup.truncated (he : balancedParity (w,x,y,z)) (hl : 128 ≤ densityFloor*b)
    (hc : costLimit ≤ b) :
    127/b ≤ Pos23Factor.truncated (w,x,y,z) R := by
  have hb := s.base.pb
  have hw := s.lw
  have hx := s.hx
  have hw' := s.uw
  have hw0 : 0 < w := by omega
  have hd := (s.slow_le (show 0 < 2*w by omega)
    (show 2*w ≤ n by rw [s.en]; nlinarith)).2
  have er : rt R = b^3750 := by
    rw [rt,s.eR,← Real.rpow_natCast_mul hb.le]
    rw [show (↑(15000:ℕ):ℝ)*(1/4:ℝ) = ↑(3750:ℕ) by norm_num,Real.rpow_natCast]
  have hq : costLimit * ((2*w).divisors.card:ℝ)^2 / rt R ≤ 1/b := by
    rw [er,div_le_div_iff₀ (by positivity) hb,one_mul]
    calc
      _ ≤ b*b^2*b := by gcongr
      _ = b^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ s.base.hb (by decide)
  have ha : 128/b ≤ densityFloor := (div_le_iff₀ hb).mpr hl
  refine le_trans ?_ (main_lower (w,x,y,z) he hw0 s.rp)
  change 127 / b ≤ densityFloor - costLimit * ((2*w).divisors.card:ℝ)^2 / rt R
  simp only [div_eq_mul_inv] at hq ha ⊢
  linarith

lemma Setup.boundary : 8*(R:ℝ)^4*(2*X)^3 ≤ (X:ℝ)^4/b := by
  have hb := s.base.pb
  have hx := s.xp
  rw [le_div_iff₀ hb,s.eR,← pow_mul]
  have h : 64*b^(15000*4)*b ≤ (X:ℝ) := by
    calc
      _ ≤ b*b^(15000*4)*b := by gcongr; exact le_trans (by norm_num) s.hb
      _ = b^60002 := by rw [← pow_succ',← pow_succ]
      _ ≤ _ := (pow_le_pow_right₀ s.base.hb (by decide : 60002 ≤ 100000)).trans s.xlo
  have ht (r x : ℝ) : 8*r*(2*x)^3*b = 64*r*b*x^3 := by ring
  rw [ht,pow_succ' (X:ℝ) 3]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem Setup.positive {k : ℕ} (hk : k ≤ 799950) (he : balancedParity (w,x,y,z)) (hl : 128 ≤ densityFloor*b)
    (hc : costLimit ≤ b) :
    b^k*m^2 < ‖count w x y z (weight R) (weight R)‖ * (M:ℝ)^2 := by
  have hb := s.base.pb
  have hx := s.xp
  have hm := s.base.pm
  have ht := s.box
  have ha := (abs_le.mp (count_approx (by positivity : 0 ≤ 2*(X:ℝ))
    ht.1.2 ht.2.1.2 ht.2.2.1.2 ht.2.2.2.2 R)).1
  have hmain := mul_le_mul s.volume (s.truncated he hl hc) (by positivity) (by positivity)
  have hc' : (X:ℝ)^4/b < ‖count w x y z (weight R) (weight R)‖ := by
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    have hpos : 0 < (X:ℝ)^4/b := by positivity
    have hbound := s.boundary
    simp only [div_eq_mul_inv] at hmain hbound hpos ⊢
    linarith only [ha,hmain,hbound,hpos]
  rw [s.eM]
  have hp := mul_lt_mul_of_pos_right hc' (by positivity : 0 < ((X:ℝ)^2*m)^2)
  have hs : b^k*m^2 ≤ (X:ℝ)^4/b*((X:ℝ)^2*m)^2 := by
    have heq (a : ℝ) : a^4/b*(a^2*m)^2 = a^8/b*m^2 := by ring
    rw [heq]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [le_div_iff₀ hb,← pow_succ]
    exact (pow_le_pow_right₀ s.base.hb (show k+1 ≤ 100000*8 by omega)).trans
      (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) s.xlo _)
  exact hs.trans_lt hp

end
end Pos23Scale


namespace Pos23Scale
open Pos15Scale
open Pos23Factor Pos23Count Pos23Block Pos23Arc SpBWA.FrontierTwist
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
noncomputable section

def solves (w x y z : ℕ) := ∃ v ∈ cells w x y z, 3 ≤ value v ∧ (value v).Prime ∧
      3 ≤ value (rest w x y z v) ∧ (value (rest w x y z v)).Prime

theorem fixed {B X w x y z : ℕ} {K C : ℝ} (h : Ready B K C)
    (hk : uniformMass K) (hc : farMass C) (ht : Target X w x y z)
    (he : balancedParity (w,x,y,z)) (hlo : B^100000 ≤ X) (hhi : X ≤ B^100001)
    (hl : 128 ≤ densityFloor*B) (ha : costLimit ≤ B) : solves w x y z := by
  let n := 192*X^2
  let m := 193*n.factorial
  let M := X^2*m
  let R := B^15000
  let J := B^2400*m
  let T := B^800*m
  have s : Setup B m K C M X n R w x y z J T := by
    refine ⟨h,ht,?_,by exact_mod_cast hlo,by exact_mod_cast hhi,rfl,?_,?_,?_,?_⟩
    · exact_mod_cast (show 193 ≤ m from Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
    · simp only [M,Nat.cast_mul,Nat.cast_pow]
    · simp only [R,Nat.cast_pow]
    · simp only [J,Nat.cast_mul,Nat.cast_pow]
    · simp only [T,Nat.cast_mul,Nat.cast_pow]
  have hd (d : ℕ) (hp : 0 < d) (hd : d ≤ n) : d ∣ M :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.dvd_factorial hp hd) 193) _
  let _ : NeZero M := ⟨(s.np.trans s.nm).ne'⟩
  have htr := s.transfer hk hc hd
  obtain ⟨k,hk',heq⟩ : ∃ k : ℕ, k ≤ 799950 ∧ 799950 = k := ⟨_,le_rfl,rfl⟩
  rw [heq] at htr
  exact extract (criterion s.nm ht.range.2 R _ htr (s.positive hk' he hl ha))

theorem uniform : ∃ N : ℕ, 2 ≤ N ∧ ∀ X w x y z : ℕ, N ≤ X →
    Target X w x y z → balancedParity (w,x,y,z) → solves w x y z := by
  obtain ⟨K,hk,hK⟩ := uniform_mass
  obtain ⟨C,hc,hC⟩ := far_mass
  obtain ⟨H,hH⟩ := slow_eventually
  let D := max 4096 (max K (max C (max (Real.log 2)⁻¹ (max (4+98*primTwistedConst)
    (max H (max (128/densityFloor) costLimit))))))
  obtain ⟨r,hr⟩ := exists_nat_gt D
  let a := max (2^100000) r
  refine ⟨max 2 (a^100000),le_max_left _ _,?_⟩
  intro X w x y z hX ht he
  obtain ⟨B,hB,hl,hu⟩ := near_power 100000 (by decide) a (le_max_left _ _) X
    ((le_max_right _ _).trans hX)
  have hd : D ≤ B := hr.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hB))
  simp only [D,max_le_iff] at hd
  obtain ⟨hb,h1,h2,h3,h4,h5,h6,h7⟩ := hd
  have hh : 128 ≤ densityFloor*B := by
    rw [mul_comm]
    exact (div_le_iff₀ (show 0 < densityFloor from Real.exp_pos _)).mp h6
  exact fixed ⟨hb,hk,hc,h1,h2,h3,h4,hH B h5⟩ hK hC ht he hl hu hh h7

end
end Pos23Scale
