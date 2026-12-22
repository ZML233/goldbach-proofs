import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/- The phase parameter runs from 0 to a/r with its orientation.
   Its derivative produces an absolutely integrable kernel on the
   product domain, including when a is negative. Author 郎海成. -/
noncomputable section
namespace SineBase
open MeasureTheory
open Complex (I)

def wave (r a x : ℝ) : ℂ :=
  (Real.exp (-r*x) : ℂ)*(Complex.exp (I*((a*x : ℝ):ℂ))-1)/(x:ℂ)

private def phase (r t : ℝ) : ℂ := -(r:ℂ) + I*r*t

private def kernel (r t x : ℝ) : ℂ :=
  I*r*Complex.exp (phase r t*x)

private theorem product (r b : ℝ) (hr : 0 < r) :
    Integrable (Function.uncurry (kernel r))
      ((volume.restrict (Set.uIoc 0 b)).prod (volume.restrict (Set.Ioi (0:ℝ)))) := by
  refine (integrable_norm_iff ?_).mp ?_
  · apply Continuous.aestronglyMeasurable
    unfold Function.uncurry kernel phase
    fun_prop
  · have e : Integrable (fun x : ℝ => Real.exp (-r*x)) (volume.restrict (Set.Ioi 0)) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0
    have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 b)) := Real.isFiniteMeasure_restrict_Ioc _ _
    have h := (e.comp_snd (volume.restrict (Set.uIoc 0 b))).const_mul ‖I*(r:ℂ)‖
    simpa [Function.uncurry,kernel,phase,Complex.norm_exp] using h

private theorem by_parameter (r a x : ℝ) (hr : 0 < r) (hx : 0 < x) :
    (∫ t in (0:ℝ)..a/r, kernel r t x) = wave r a x := by
  have rn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne.symm
  have xn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne.symm
  have c : I*(r:ℂ)*x ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero rn) xn
  have g : (fun t => kernel r t x) = (fun t : ℝ =>
      (I*(r:ℂ)*(Real.exp (-r*x):ℂ)) * Complex.exp (I*r*x*t)) := by
    funext t
    rw [kernel,phase,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
      mul_assoc (I*(r:ℂ)),← Complex.exp_add]
    congr 2
    ring
  have h : I*(r:ℂ)*x*((a/r:ℝ):ℂ) = I*((a*x:ℝ):ℂ) := by
    push_cast
    field_simp
  rw [g,intervalIntegral.integral_const_mul,integral_exp_mul_complex c,
    h,Complex.ofReal_zero,mul_zero,Complex.exp_zero,wave]
  field_simp [Complex.I_ne_zero]

private def diff (t : ℝ) : ℂ := (I-(t:ℂ))/((1+t^2:ℝ):ℂ)
private def value (t : ℝ) : ℂ :=
  I*(Real.arctan t:ℂ) - (Real.log (1+t^2):ℂ)/2

private theorem denom (t : ℝ) : ((1+t^2:ℝ):ℂ) ≠ 0 := by
  exact_mod_cast (show (1:ℝ)+t^2 ≠ 0 by positivity)

private theorem by_space (r : ℝ) (hr : 0 < r) (t : ℝ) :
    (∫ x in Set.Ioi (0:ℝ), kernel r t x) = diff t := by
  have p : (phase r t).re < 0 := by simpa [phase] using hr
  have pn : phase r t ≠ 0 := by
    intro h
    rw [h,Complex.zero_re] at p
    exact lt_irrefl _ p
  unfold kernel diff
  rw [integral_const_mul,integral_exp_mul_complex_Ioi p,Complex.ofReal_zero,
    mul_zero,Complex.exp_zero,← mul_div_assoc,div_eq_div_iff pn (denom t),phase]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem derivative (t : ℝ) : HasDerivAt value (diff t) t := by
  have q : HasDerivAt (fun y : ℝ => 1+y^2) (2*t) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_add 1
  have h := (q.log (by positivity)).ofReal_comp
  have e : diff t = I * ((1/(1+t^2):ℝ):ℂ) - ((2*t/(1+t^2):ℝ):ℂ)/2 := by
    unfold diff
    push_cast
    ring
  rw [e]
  exact ((Real.hasDerivAt_arctan t).ofReal_comp.const_mul I).sub (h.div_const 2)

private theorem primitive (b : ℝ) : (∫ t in (0:ℝ)..b, diff t) = value b := by
  have hc : Continuous diff :=
    (continuous_const.sub Complex.continuous_ofReal).div (by fun_prop) denom
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => derivative t)
    (hc.intervalIntegrable _ _)]
  simp [value]

theorem base (r a : ℝ) (hr : 0<r) :
    IntegrableOn (wave r a) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi (0:ℝ), wave r a x) =
      Complex.I*(Real.arctan (a/r):ℂ) - (Real.log (1+(a/r)^2):ℂ)/2 := by
  have h := product r (a/r) hr
  have e : (fun x => ∫ t in (0:ℝ)..a/r, kernel r t x) =ᵐ[volume.restrict (Set.Ioi 0)]
      wave r a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact by_parameter r a x hr hx
  constructor
  · refine Integrable.congr ?_ e
    simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    exact h.integral_prod_right.smul _
  · rw [← integral_congr_ae e,← intervalIntegral_integral_swap (f:=kernel r) h]
    simp_rw [by_space r hr]
    exact primitive (a/r)

end SineBase
end

/-
Copyright (c) 2026 郎海成. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 郎海成
-/




noncomputable section
namespace SineExpand
open Finset Complex

def twist (x a : ℝ) : ℂ := Complex.exp (I * ((a * x : ℝ) : ℂ))

lemma twist_prod {k : ℕ} (a : Fin k → ℝ) (x : ℝ) (s : Finset (Fin k)) :
    (∏ i ∈ s, twist x (a i)) = twist x (∑ i ∈ s, a i) := by
  simp only [twist, Finset.sum_mul, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

lemma twist_add (x a b : ℝ) :
    twist x a * twist x b = twist x (a+b) := by
  simp only [twist, add_mul, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma factor (x a : ℝ) :
    ((2 * Real.sin (a*x) : ℝ) : ℂ) =
      -I * ((-1 : ℂ) * twist x (-a) + twist x a) := by
  unfold twist
  rw [neg_mul a x, mul_comm I ((-(a*x) : ℝ) : ℂ), Complex.exp_ofReal_mul_I,
    mul_comm I ((a*x : ℝ) : ℂ), Complex.exp_ofReal_mul_I,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  calc
    _ = (-I * I) * (2 * (Real.sin (a*x) : ℂ)) := by simp
    _ = _ := by ring

def freq {k : ℕ} (a : Fin k → ℝ) (t : Finset (Fin k)) :=
  (∑ i, a i) - 2 * ∑ i ∈ t, a i

lemma product {k : ℕ} (a : Fin k → ℝ) (x : ℝ) :
    ((∏ i, 2 * Real.sin (a i * x) : ℝ) : ℂ) =
      (-I)^k * ∑ t ∈ (univ : Finset (Fin k)).powerset, (-1 : ℂ)^t.card * twist x (freq a t) := by
  rw [Complex.ofReal_prod]
  simp_rw [factor]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Finset.prod_add (fun i => (-1 : ℂ) * twist x (-a i)) (fun i => twist x (a i))]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [prod_mul_distrib, prod_const, twist_prod (fun i => -a i), twist_prod a,
    mul_assoc, twist_add, sum_neg_distrib, sum_sdiff_eq_sub (subset_univ t)]
  unfold freq
  congr 2
  ring

lemma cancel {k : ℕ} (hk : 1 ≤ k) :
    (∑ t ∈ (univ : Finset (Fin k)).powerset, (-1 : ℂ)^t.card) = 0 := by
  have h := Finset.prod_add (fun _ : Fin k => (-1 : ℂ)) (fun _ => (1 : ℂ)) univ
  simpa [prod_const, zero_pow (Nat.ne_of_gt hk)] using h.symm

lemma damped {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ℝ) (r x : ℝ) :
    ((Real.exp (-r * x) * (∏ i, 2 * Real.sin (a i * x)) / x : ℝ) : ℂ) =
      (-I)^k * ∑ t ∈ (univ : Finset (Fin k)).powerset,
        (-1 : ℂ)^t.card * ((Real.exp (-r*x) : ℂ) * (twist x (freq a t) - 1) / (x : ℂ)) := by
  rw [Complex.ofReal_div, Complex.ofReal_mul, product]
  calc
    _ = (-I)^k * ((Real.exp (-r*x) : ℂ) *
        (∑ t ∈ (univ : Finset (Fin k)).powerset,
          (-1 : ℂ)^t.card * (twist x (freq a t) - 1)) / (x : ℂ)) := by
        simp only [mul_sub, mul_one, sum_sub_distrib, cancel hk, sub_zero]
        ring
    _ = _ := by
      rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
      congr 1
      refine sum_congr rfl fun t _ => ?_
      ring

end SineExpand

/-
Copyright (c) 2026 郎海成. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 郎海成
-/



noncomputable section
namespace SineExpand
open Finset MeasureTheory SineBase
open Complex (I)

def primitive (u : ℝ) : ℂ :=
  I * (Real.arctan u : ℂ) - (Real.log (1 + u^2) : ℂ) / 2

theorem many (r : ℝ) (hr : 0 < r) (k : ℕ) (a : Fin k → ℝ) (hk : 1 ≤ k) :
    let f := fun x : ℝ => Real.exp (-r * x) * (∏ i, 2 * Real.sin (a i * x)) / x
    IntegrableOn f (Set.Ioi 0) ∧
    (∫ x in Set.Ioi (0 : ℝ), f x) =
      Complex.re ((-I)^k * ∑ t ∈ (univ : Finset (Fin k)).powerset,
        (-1 : ℂ)^t.card * primitive (freq a t / r)) := by
  intro f
  let P := (univ : Finset (Fin k)).powerset
  let g := fun (t : Finset (Fin k)) (x : ℝ) => (-1 : ℂ)^t.card * wave r (freq a t) x
  have hg : ∀ t ∈ P, Integrable (g t) (volume.restrict (Set.Ioi 0)) := by
    intro t _
    have h : Integrable (wave r (freq a t)) (volume.restrict (Set.Ioi 0)) :=
      (base r (freq a t) hr).1
    exact h.const_mul _
  have he : (fun x => (f x : ℂ)) = (fun x => (-I)^k * ∑ t ∈ P, g t x) :=
    funext (damped hk a r)
  constructor
  · apply (Integrable.iff_ofReal (𝕜 := ℂ)).mpr
    change Integrable (fun x => (f x : ℂ)) (volume.restrict (Set.Ioi 0))
    rw [he]
    exact (integrable_finsetSum P hg).const_mul _
  · calc
      _ = Complex.re (∫ x in Set.Ioi (0 : ℝ), (f x : ℂ)) := by
        rw [integral_complex_ofReal, Complex.ofReal_re]
      _ = _ := by
        rw [he, integral_const_mul, integral_finsetSum P hg]
        congr 2
        refine sum_congr rfl fun t _ => ?_
        unfold g
        rw [integral_const_mul, (base r (freq a t) hr).2]
        rfl

private theorem real_wave (r a : ℝ) (hr : 0 < r) :
    Integrable (fun x => (wave r a x).re) (volume.restrict (Set.Ioi 0)) ∧
    (∫ x in Set.Ioi (0 : ℝ), (wave r a x).re) = -(Real.log (1+(a/r)^2) / 2) := by
  have h : Integrable (wave r a) (volume.restrict (Set.Ioi 0)) := (base r a hr).1
  refine ⟨h.re, ?_⟩
  have e : (∫ x in Set.Ioi (0 : ℝ), (wave r a x).re) =
      Complex.re (∫ x in Set.Ioi (0 : ℝ), wave r a x) := integral_re h
  rw [e, (base r a hr).2]
  simp [Complex.div_ofNat_re]

-- Combine opposite frequencies before integration in the two-factor case.
private theorem pair_eq (r s t x : ℝ) :
    Real.exp (-r * x) * (4 * Real.sin (s*x) * Real.sin (t*x)) / x =
      2 * ((wave r (s-t) x).re - (wave r (s+t) x).re) := by
  unfold wave
  rw [Complex.div_ofReal_re, Complex.div_ofReal_re, Complex.mul_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re, Complex.one_re]
  rw [mul_comm I, Complex.exp_ofReal_mul_I_re, mul_comm I, Complex.exp_ofReal_mul_I_re,
    sub_mul, add_mul, Real.cos_sub, Real.cos_add]
  ring

theorem two (r : ℝ) (hr : 0 < r) (s t : ℝ) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-r * x) *
      (4 * Real.sin (s*x) * Real.sin (t*x)) / x) =
        Real.log ((r^2 + (s+t)^2) / (r^2 + (s-t)^2)) := by
  have hm := real_wave r (s-t) hr
  have hp := real_wave r (s+t) hr
  simp_rw [pair_eq]
  rw [integral_const_mul, integral_sub hm.1 hp.1, hm.2, hp.2]
  have e : (r^2 + (s+t)^2) / (r^2 + (s-t)^2) =
      (1 + ((s+t)/r)^2) / (1 + ((s-t)/r)^2) := by
    field_simp
  rw [e, Real.log_div (by positivity) (by positivity)]
  ring

end SineExpand
end

theorem Conjectures.Goldbach.RoughDampedSineProductsAndTheLogarithmicKernel : (by
  classical
  exact
    ∀ r : ℝ, 0 < r →
    let B := fun u : ℝ =>
      Complex.I * (Real.arctan u : ℂ) - (Real.log (1 + u^2) : ℂ) / 2
    (∀ (k : ℕ) (a : Fin k → ℝ), 1 ≤ k →
      let f := fun x : ℝ => Real.exp (-r * x) * (∏ i, 2 * Real.sin (a i * x)) / x
      let u := fun S : Finset (Fin k) => ((∑ i, a i) - 2 * ∑ i ∈ S, a i) / r
      MeasureTheory.IntegrableOn f (Set.Ioi 0) ∧
      (∫ x in Set.Ioi (0 : ℝ), f x) =
        Complex.re ((-Complex.I)^k *
          ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℂ)^S.card * B (u S))) ∧
    (∀ s t : ℝ,
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-r * x) *
          (4 * Real.sin (s*x) * Real.sin (t*x)) / x) =
        Real.log ((r^2 + (s+t)^2) / (r^2 + (s-t)^2)))) := by
  intro r hr
  exact ⟨SineExpand.many r hr, SineExpand.two r hr⟩
