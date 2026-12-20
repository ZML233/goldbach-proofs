import Conjectures.Goldbach.AlgwPosconeQuatOneFifteenIsotropicOrthantConjecture.Kernel

-- SPDX-License-Identifier: Apache-2.0
-- Adapted for coefficients (1,3,13,39) from the Goldbach community proof
-- AlgwPosconeQuatOneFifteenIsotropicOrthantConjecture by lishuchen0625-cyber
-- (goldbach-proofs, ee91412df). The original attribution also applies below.

namespace Pos39Quad
open Pos15Quad hiding uniform envelope total
open Finset
noncomputable section
theorem uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : ℝ) (N : ℕ) (a b : ℝ),
    1 ≤ X → 1 ≤ N → (N:ℝ) ≤ 2*X → |a| * X ≤ 39 →
    ‖S N a b‖ * Real.sqrt (1 + |a| * X^2) ≤ K*X := by
  obtain ⟨C,hC,h⟩ := second
  refine ⟨4+157*C, by positivity, ?_⟩
  intro X N a b hX hN hn ha
  have hxp : 0 < X := by linarith
  by_cases hsmall : |a| * X^2 ≤ 1
  · have hs : Real.sqrt (1+|a| * X^2) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      constructor <;> linarith
    exact (mul_le_mul ((trivial N a b).trans hn) hs (by positivity) (by positivity)).trans
      (by nlinarith)
  have hne : a ≠ 0 := by intro e; simp [e] at hsmall
  have h2 : |2*a|=2*|a| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hroot : 0 < Real.sqrt |2*a| := Real.sqrt_pos.2 (abs_pos.mpr (by positivity))
  have hs : Real.sqrt (1+|a| * X^2) ≤ Real.sqrt |2*a| * X := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (abs_nonneg _), h2]
    exact ⟨by positivity, by linarith⟩
  have hc : (N:ℝ)*|2*a| ≤ 156 := by
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_right hn (abs_nonneg a)]
  have hb : ‖S N a b‖ * Real.sqrt |2*a| ≤ C*157 := by
    refine (mul_le_mul_of_nonneg_right (h N a b hN hne) hroot.le).trans ?_
    rw [mul_assoc, add_mul, div_mul_cancel₀ _ hroot.ne', mul_assoc,
      ← sq, Real.sq_sqrt (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  refine (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) hxp.le

theorem envelope :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : ℝ) (N q i : ℕ) (a u : ℝ),
    1 ≤ X → 1 ≤ N → (N:ℝ) ≤ 2*X → i < q → |a| * X*q ≤ 39 →
    (q:ℝ) ≤ X → 0 ≤ u → u ≤ 1 →
    ‖S N a (((i:ℝ)-u)/q)‖ * Real.sqrt (1 + |a| * X^2) ≤ K*X*(rank q i)⁻¹ := by
  obtain ⟨C,hC,h⟩ := uniform
  obtain ⟨B,hB,g⟩ := far
  refine ⟨1024*C+80*B,by positivity,?_⟩
  intro X N q i a u hX hN hn hi ha hq hu hu'
  have hp : 0 < X := by linarith
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqp : 0 < (q:ℝ) := by linarith
  have hr := rank_pos hi
  rw [← div_eq_mul_inv,le_div_iff₀ hr]
  by_cases hm : rank q i ≤ 1024
  · have hs : |a| * X ≤ 39 :=
      (le_mul_of_one_le_right (by positivity) hq1).trans ha
    refine (mul_le_mul (h X N _ _ hX hN hn hs) hm hr.le (by positivity)).trans ?_
    nlinarith
  have hd : 4*|a| * N ≤ rank q i / (2*q) := by
    rw [le_div_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left hn (show 0 ≤ |a| * q by positivity)
    linarith
  have hg := g N a _ _ hN (by positivity) (separated hi hu hu' (by linarith)) hd
  have hh : ‖S N a (((i:ℝ)-u)/q)‖ * rank q i ≤ 2*B*q := by
    rw [div_div_eq_mul_div, le_div_iff₀ hr] at hg
    linarith
  have hr' : (q:ℝ)*Real.sqrt (1+|a| * X^2) ≤ 40*X := by
    have hle : Real.sqrt (1+|a| * X^2) ≤ 1+|a| * X^2 :=
      by
        have hh : 1 ≤ 1+|a| * X^2 := by simp; positivity
        exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    refine (mul_le_mul_of_nonneg_left hle hqp.le).trans ?_
    linarith [mul_le_mul_of_nonneg_right ha hp.le]
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_left hr' hB.le, mul_pos hC hp]

theorem total :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : ℝ) (N q : ℕ) [NeZero q] (a t : ℝ),
    1 ≤ X → 1 ≤ N → (N:ℝ) ≤ 2*X → |a| * X*q ≤ 39 → (q:ℝ) ≤ X →
    (∑ h : ZMod q, ‖S N a (h.val/(q:ℝ)-t)‖) * Real.sqrt (1 + |a| * X^2)
      ≤ K*X*(1 + Real.log q) := by
  obtain ⟨C,hC,h⟩ := envelope
  refine ⟨2*C,by positivity,?_⟩
  intro X N q _ a t hX hN hn ha hq
  have hx : 0 < X := by linarith
  rw [shift_sum,sum_mul]
  calc
    _ ≤ ∑ i ∈ range q, C*X*(rank q i)⁻¹ := by
      apply sum_le_sum
      intro i hi
      exact h X N q i a _ hX hN hn (mem_range.mp hi) ha hq (Int.fract_nonneg _)
        (Int.fract_lt_one _).le
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (rankSum q) (by positivity : 0 ≤ C*X)).trans_eq
        (by ring)

end
end Pos39Quad

namespace Pos39Gauss
open Pos15Gauss hiding amp amp_bound form four four_eval complete_bound
open Finset Pos15Moment
noncomputable section
variable {m : ℕ} [NeZero m]

def amp (a h k r s : ZMod m) : ℂ :=
  G (1*a) (-h) * G (3*a) (-k) * G (13*a) (-r) * G (39*a) (-s)

lemma amp_bound (a u h k r s : ZMod m) (hu : a*u=1) :
    ‖amp a h k r s‖ ≤ 156*(m:ℝ)^2 := by
  have h1 := boundG 1 (by decide) a u h hu
  have h2 := boundG 3 (by decide) a u k hu
  have h3 := boundG 13 (by decide) a u r hu
  have h4 := boundG 39 (by decide) a u s hu
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3 h4
  apply le_of_sq_le_sq _ (by positivity)
  unfold amp
  simp only [norm_mul, mul_pow]
  refine le_trans (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (sq_nonneg _) (by positivity))
    h3 (sq_nonneg _) (by positivity)) h4 (sq_nonneg _) (by positivity)) ?_
  exact le_of_eq (by ring)

def form (w x y z : ZMod m) := w^2+3*x^2+13*y^2+39*z^2
def four (w x y z h k r s a j : ZMod m) : ℂ :=
  H 1 w a j h * H 3 x a j k * H 13 y a j r * H 39 z a j s

lemma four_eval (w x y z h k r s a j u : ZMod m) (hu : a*u=1) :
    four w x y z h k r s a j =
      amp a h k r s * E (-(form w x y z)*j^2*u + (-(dot w x y z h k r s))*j*u) *
      E (j*form w x y z) := by
  have he (a b : ZMod m) : E a * E b = E (a+b) :=
    (ZMod.stdAddChar.map_add_eq_mul _ _).symm
  have aux (l t p q : ZMod m) (a b c d : ℂ) :
      E l*a*(E t*b)*(E p*c)*(E q*d) = a*b*c*d*(E l*E t*E p*E q) := by ring
  unfold four amp
  rw [complete_shift _ _ _ _ _ u hu,complete_shift _ _ _ _ _ u hu,
      complete_shift _ _ _ _ _ u hu,complete_shift _ _ _ _ _ u hu,aux,
      mul_assoc (_ * _ * _ * _ : ℂ) (E _) (E _)]
  simp only [he]
  congr 2
  unfold form dot
  ring

theorem complete_bound (w x y z h k r s : ZMod m) (cut : ZMod m → ℂ)
    (hc : ∀ a, ‖cut a‖ ≤ 1) (hs : ∀ a, cut a ≠ 0 → IsUnit a)
    (a b : ZMod m → ℂ) :
    ‖∑ i, a i * ∑ j, cut (i+j) * four w x y z h k r s (i+j) j * b j‖^8 ≤
      (156*(m:ℝ)^2)^8 * ((energy a)^4 * (energy b)^4 *
        (4 * (m:ℝ)^7 * (m.divisors.card : ℝ)^3 * (zeros (-(form w x y z)) : ℝ))) := by
  let L : ℝ := 156*(m:ℝ)^2
  have hm := NeZero.pos m
  have hL : 0 < L := by unfold L; positivity
  let u := fun t : ZMod m => t⁻¹
  let c := fun t : ZMod m => cut t * amp t h k r s / (L:ℂ)
  let A := -(form w x y z)
  let B := -(dot w x y z h k r s)
  let v := fun j : ZMod m => E (j*form w x y z) * b j
  have hunit (t : ZMod m) (hn : cut t ≠ 0) : t * u t = 1 :=
    ZMod.mul_inv_of_unit t (hs t hn)
  have hsup (t : ZMod m) : ‖c t‖ ≤ 1 := by
    by_cases ht : cut t = 0
    · simp [c,ht]
    unfold c
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, div_le_iff₀ hL,
      norm_mul, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc t)).trans
      (amp_bound _ _ _ _ _ _ (hunit t ht))
  have he (j t : ZMod m) : cut t * four w x y z h k r s t j * b j =
      L * (entry c u A B j t * v j) := by
    by_cases ht : cut t = 0
    · simp [ht,entry,c]
    rw [four_eval _ _ _ _ _ _ _ _ _ _ _ (hunit t ht)]
    unfold entry c v A B
    rw [add_mul (-(form w x y z) * j^2)]
    have hl : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  have hh : ∑ i, a i * ∑ j, cut (i+j) * four w x y z h k r s (i+j) j * b j =
      (L:ℂ) * ∑ i, a i * ∑ j, entry c u A B j (i+j) * v j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [he, ← mul_sum]
    ring
  rw [hh, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le, mul_pow]
  have hv : energy v = energy b := by simp only [energy,v,norm_mul,unitE,one_mul]
  have hb := bilinear_eighth c u A B hsup (fun t ht =>
    hunit t (fun h0 => ht (by simp [c,h0]))) a v
  rw [hv] at hb
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end
end Pos39Gauss

namespace Pos39Block
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
open Finset Pos39Gauss Pos39Quad Pos15Moment
open Pos15Quad hiding uniform envelope total
open Pos15Gauss hiding amp amp_bound form four four_eval complete_bound
noncomputable section
variable {q : ℕ} [NeZero q]

def kernel (w x y z : ℕ) (α β : ℝ) :=
  block 1 w α β * block 3 x α β * block 13 y α β * block 39 z α β

def residual4 (w x y z : ℕ) (δ u : ℝ) (r : Four q) :=
  tensor (residual 1 w δ u) (residual 3 x δ u) (residual 13 y δ u) (residual 39 z δ u) r

def constant4 (w x y z : ℕ) (u : ℝ) :=
  phase0 1 w u * phase0 3 x u * phase0 13 y u * phase0 39 z u

lemma const_norm (w x y z : ℕ) (u : ℝ) : ‖constant4 w x y z u‖ = 1 := by
  have hn (t : ℝ) : ‖exp1 t‖ = 1 := by rw [exp1,Complex.norm_exp]; simp
  simp [constant4,phase0,hn]

def full (w x y z : ℕ) (r : Four q) (i j : ZMod q) :=
  four w x y z r.1 r.2.1 r.2.2.1 r.2.2.2 (i+j) j

lemma expand (w x y z : ℕ) (i j : ZMod q) (δ u : ℝ) :
    kernel w x y z (i.val/(q:ℝ)+δ-u) (j.val/(q:ℝ)+u) * (q:ℂ)^4 =
      constant4 w x y z u *
        ∑ r : Four q, residual4 w x y z δ u r * full w x y z r i j := by
  have regroup (a b c d e : ℂ) : a*b*c*d*e^4 = (a*e)*(b*e)*(c*e)*(d*e) := by ring
  have regroup' (a b c d e f g h : ℂ) :
      (a*e)*(b*f)*(c*g)*(d*h) = (a*b*c*d)*(e*f*g*h) := by ring
  rw [kernel,regroup,completion,completion,completion,completion,regroup',tensor_sum]
  refine congrArg (fun p : ℂ => constant4 w x y z u * p) ?_
  apply sum_congr rfl
  intro r _
  simp only [tensor,residual4,full,four,Nat.cast_one,Nat.cast_ofNat]
  rw [regroup',mul_comm]

def shiftedKernel (w x y z : ℕ) (δ u : ℝ) (i j : ZMod q) :=
  kernel w x y z (i.val/(q:ℝ)+δ-u) (j.val/(q:ℝ)+u)

def productMass (q : ℕ) [NeZero q] (w x y z : ℕ) (δ u : ℝ) :=
  mass (q:=q) (residual 1 w δ u) * mass (q:=q) (residual 3 x δ u) *
  mass (q:=q) (residual 13 y δ u) * mass (q:=q) (residual 39 z δ u)

theorem transfer (w x y z : ℕ) (δ u : ℝ) (a b cut : ZMod q → ℂ)
    (B : ℝ) (h : ∀ r : Four q, ‖bil a b cut (full w x y z r)‖ ≤ B) :
    ‖bil a b cut (shiftedKernel w x y z δ u)‖ * (q:ℝ)^4 ≤
      productMass q w x y z δ u * B := by
  have he := bil_expansion a b cut (shiftedKernel w x y z δ u) ((q:ℂ)^4)
    (constant4 w x y z u) (residual4 w x y z δ u) (full w x y z)
    (fun i j => expand w x y z i j δ u)
  rw [← Complex.norm_natCast q,← norm_pow,← norm_mul,he,norm_mul,const_norm,one_mul]
  apply (norm_sum_le ..).trans
  unfold productMass
  rw [← tensor_norm,sum_mul]
  apply sum_le_sum
  intro r _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h r) (norm_nonneg _)

end
end Pos39Block


namespace Pos39Block
open Pos15Block (block exp_add rational inverse residual phase0 expand_term residual_term completion Four tensor tensor_sum mass tensor_norm bil bil_expansion)
open Finset Pos39Gauss Pos15Moment
open Pos15Gauss hiding amp amp_bound form four four_eval complete_bound
noncomputable section
variable {q : ℕ} [NeZero q]

def Q (w x y z : ℕ) : ℕ := w^2+3*x^2+13*y^2+39*z^2

lemma count_gcd (q : ℕ) [NeZero q] (w x y z : ℕ) :
    zeros (-form (w:ZMod q) x y z) ≤ q.gcd (Q w x y z) := by
  have h : -form (w:ZMod q) x y z = -((Q w x y z : ℕ):ZMod q) := by
    simp [form,Q]
  have he (a : ZMod q) : zeros (-a) = zeros a := by simp [zeros]
  rw [h,he]
  exact zeros_cast _

lemma full_bound (w x y z : ℕ) (r : Four q) (i j : ZMod q) (ha : IsUnit (i+j)) :
    ‖full w x y z r i j‖ ≤ 156 * (q:ℝ)^2 := by
  have he := ZMod.mul_inv_of_unit _ ha
  unfold full
  rw [four_eval _ _ _ _ _ _ _ _ _ _ _ he,norm_mul,norm_mul,unitE,unitE,mul_one,mul_one]
  exact amp_bound _ _ _ _ _ _ he

theorem pointwise (w x y z : ℕ) (δ u : ℝ) (i j : ZMod q) (ha : IsUnit (i+j)) :
    ‖shiftedKernel w x y z δ u i j‖ * (q:ℝ)^2 ≤ 156 * productMass q w x y z δ u := by
  have he := congrArg Norm.norm (expand w x y z i j δ u)
  rw [norm_mul,norm_pow,Complex.norm_natCast,norm_mul,const_norm,one_mul] at he
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hq)
  unfold shiftedKernel
  rw [mul_assoc,← pow_add,show 2+2=4 from rfl,he]
  apply (norm_sum_le ..).trans
  rw [mul_comm 156,mul_assoc]
  unfold productMass
  rw [← tensor_norm,sum_mul]
  apply sum_le_sum
  intro r _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (full_bound w x y z r i j ha) (norm_nonneg _)

theorem bilinear (w x y z : ℕ) (δ u : ℝ) (a b cut : ZMod q → ℂ)
    (hc : ∀ v, ‖cut v‖ ≤ 1) (hs : ∀ v, cut v ≠ 0 → IsUnit v) :
    (‖bil a b cut (shiftedKernel w x y z δ u)‖ * (q:ℝ)^2)^8 ≤
      (156*productMass q w x y z δ u)^8 * ((energy a)^4 * (energy b)^4 *
        (4*(q:ℝ)^7*(q.divisors.card:ℝ)^3*(q.gcd (Q w x y z):ℝ))) := by
  let F := fun r : Four q => ‖bil a b cut (full w x y z r)‖
  obtain ⟨r,_,hr⟩ := exists_max_image univ F univ_nonempty
  have h := transfer w x y z δ u a b cut (F r) (fun p => hr p (mem_univ _))
  have hc' := complete_bound (w:ZMod q) x y z r.1 r.2.1 r.2.2.1 r.2.2.2 cut hc hs a b
  change (F r)^8 ≤ _ at hc'
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  apply le_of_mul_le_mul_right _ (show 0 < ((q:ℝ)^2)^8 by positivity)
  rw [← mul_pow,mul_assoc _ ((q:ℝ)^2),← pow_add,show 2+2=4 from rfl]
  refine (pow_le_pow_left₀ (by positivity) h 8).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hc' (by positivity)).trans ?_
  have hg := count_gcd q w x y z
  rw [show ((productMass q w x y z δ u)^8 * ((156*(q:ℝ)^2)^8 *
      (energy a ^ 4 * energy b ^ 4 * (4*(q:ℝ)^7*(q.divisors.card:ℝ)^3*
        (zeros (-form (w:ZMod q) x y z):ℝ))))) =
      (156*productMass q w x y z δ u)^8 * (energy a ^ 4 * energy b ^ 4 *
        (4*(q:ℝ)^7*(q.divisors.card:ℝ)^3*(zeros (-form (w:ZMod q) x y z):ℝ))) *
        ((q:ℝ)^2)^8 by ring]
  gcongr

end
end Pos39Block
