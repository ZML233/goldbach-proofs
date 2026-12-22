import Mathlib
import Conjectures.Erdos.P436.A02PublicData

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- AffineElliott.TwistedMean
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {x y : ℝ} {f g h : ℕ → ℂ}

def tmean (t x : ℝ) (f : ℕ → ℂ) : ℂ :=
  (∑ n ∈ Ioc 0 ⌊x⌋₊, f n * arch t n) / x

theorem tmean_zero (x : ℝ) (f : ℕ → ℂ) :
    tmean 0 x f = (∑ n ∈ Ioc 0 ⌊x⌋₊, f n) / x := by simp [tmean,arch]

theorem tmean_bound (t : ℝ) (hx : 0 < x) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) :
    ‖tmean t x f‖ ≤ 1 := by
  rw [tmean,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,div_le_iff₀ hx,one_mul]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ 1 ?_).trans
  · simpa using Nat.floor_le hx.le
  intro n hn
  have h := (mem_Ioc.mp hn).1
  rw [norm_mul,(arch_phase _).2 _ h,mul_one]
  exact hf _ h

theorem tmean_congr (t x : ℝ) (h : ∀ n, 0 < n → f n = g n) :
    tmean t x f = tmean t x g := by
  unfold tmean
  congr 1
  exact sum_congr rfl fun n hn => by rw [h n (mem_Ioc.mp hn).1]

theorem tmean_sub (t x : ℝ) (z : ℂ) (f g : ℕ → ℂ) :
    tmean t x (fun n => f n - z*g n) = tmean t x f - z*tmean t x g := by
  simp only [tmean,sub_mul,sum_sub_distrib,sub_div,mul_assoc,← mul_sum,mul_div_assoc]

theorem tmean_one (t : ℝ) (hx : 1 ≤ x) :
    ‖tmean t x (fun _ => 1) - waveAverage t x‖ ≤ (3+|t| * log x)/x := by
  have h := zero_lt_one.trans_le hx
  have he : (x:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [tmean,one_mul]
  rw [div_sub' he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
  exact div_le_div_of_nonneg_right (power_sum t hx) h.le

def Convolves (g h f : ℕ → ℂ) : Prop :=
  ∀ n, 0 < n → f n = ∑ d ∈ n.divisors, g d * h (n/d)

theorem tmean_convolution (t : ℝ) (hx : 0 < x) (e : Convolves g h f) :
    tmean t x f =
      ∑ d ∈ Ioc 0 ⌊x⌋₊, (g d / d) * arch t d * tmean t (x/d) h := by
  let F := fun d n : ℕ => g d * arch t d * (h n * arch t n)
  have he : ∑ n ∈ Ioc 0 ⌊x⌋₊, f n * arch t n =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ n.divisors, F d (n/d) := by
    refine sum_congr rfl fun n hn => ?_
    have hn' := (mem_Ioc.mp hn).1
    rw [e n hn',sum_mul]
    refine sum_congr rfl fun d hd => ?_
    have hd' := Nat.pos_of_mem_divisors hd
    have dd := (Nat.mem_divisors.mp hd).1
    have ha := (arch_phase t).1.2.2 _ _ hd' (Nat.div_pos (Nat.le_of_dvd hn' dd) hd')
    rw [Nat.mul_div_cancel' dd] at ha
    rw [ha]
    unfold F
    ring
  rw [tmean,he,hyperbola,sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (mem_Ioc.mp hd).1
  have hz : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hw : (d:ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  rw [tmean,Nat.floor_div_natCast,Complex.ofReal_div,Complex.ofReal_natCast]
  unfold F
  rw [← mul_sum]
  field_simp

theorem marked_tmean (t : ℝ) (hx : 0 < x) (y : ℝ) (f B : ℕ → ℂ) :
    tmean t x (marked y f B) =
      ∑ d ∈ largeParts y ⌊x⌋₊, (B d / d) * arch t d *
      tmean t (x/d) (fun n => if smooth y n = n then f n else 0) := by
  rw [tmean,group_marked _ _ _ _ _ (arch_phase t).1.2.2,sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (mem_large.mp hd).1.1
  have hz : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hw : (d:ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  simp only [tmean,Nat.floor_div_natCast,Complex.ofReal_div,Complex.ofReal_natCast,
    ite_mul,zero_mul,← sum_filter,smallParts]
  field_simp

end
end AffineElliott
end

-- AffineElliott.Moebius
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ArithmeticFunction (moebius abs_moebius_le_one)

def muC (d : ℕ) : ℂ := moebius d

def roughMu (y : ℝ) (d : ℕ) := if smooth y d = 1 then muC d else 0

theorem mu_norm (d : ℕ) : ‖muC d‖ ≤ 1 := by
  simpa [muC] using (show |(moebius d:ℝ)| ≤ 1 by exact_mod_cast
    (show |moebius d| ≤ 1 from abs_moebius_le_one))

theorem mu_sum (n : ℕ) : ∑ d ∈ n.divisors, muC d = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R:=ℂ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply,muC] using h

theorem rough_divisors (y : ℝ) {n : ℕ} (hn : 0 < n) :
    n.divisors.filter (fun d => smooth y d = 1) = (rough y n).divisors := by
  ext d
  have hr := (parts_pos y hn).2
  rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd,_⟩,h⟩
    have hp := Nat.pos_of_dvd_of_pos hd hn
    have he := rough_mul y hp (Nat.div_pos (Nat.le_of_dvd hn hd) hp)
    rw [Nat.mul_div_cancel' hd,rough_of_large hp h] at he
    exact ⟨⟨_,he⟩,hr.ne'⟩
  · rintro ⟨h,_⟩
    have hp := Nat.pos_of_dvd_of_pos h hr
    have e := smooth_mul_eq_one (y:=y) hp (Nat.div_pos (Nat.le_of_dvd hr h) hp)
    rw [Nat.mul_div_cancel' h] at e
    exact ⟨⟨dvd_trans h ⟨_,(parts_mul y hn).symm.trans (mul_comm _ _)⟩,hn.ne'⟩,
      (e.mp (smooth_rough y hn)).1⟩

def smoothTest (y : ℝ) (n : ℕ) : ℂ := if smooth y n = n then 1 else 0

theorem smooth_convolution (y : ℝ) : Convolves (roughMu y) (fun _ => 1) (smoothTest y) := by
  intro n hn
  have h : smooth y n = n ↔ rough y n = 1 :=
    ⟨rough_of_small hn,fun e => by simpa [e] using parts_mul y hn⟩
  simp only [roughMu,mul_one,← sum_filter,rough_divisors y hn,mu_sum,smoothTest,h]

theorem smooth_mean (t y : ℝ) {x : ℝ} (hx : 0 < x) :
    tmean t x (smoothTest y) =
      ∑ d ∈ largeParts y ⌊x⌋₊, (muC d / d) * arch t d * tmean t (x/d) (fun _ => 1) := by
  rw [tmean_convolution t hx (smooth_convolution y),largeParts,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : smooth y d = 1 <;> simp [roughMu,h]

theorem smooth_size (t x y : ℝ) (hx : 0 < x) :
    ‖tmean t x (smoothTest y)‖ ≤ ((smallParts y ⌊x⌋₊).card:ℝ)/x := by
  simp only [tmean,smoothTest,ite_mul,one_mul,zero_mul,← sum_filter,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hx,smallParts]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) hx.le
  exact (sum_le_card_nsmul _ _ 1 (fun n hn =>
    ((arch_phase t).2 n (mem_Ioc.mp (mem_filter.mp hn).1).1).le)).trans_eq (by simp)

end
end AffineElliott
end

-- AffineElliott.DirichletDiff
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ArithmeticFunction (moebius zeta)
variable {f : ℕ → ℂ} {n p d a : ℕ}

def arithmetic (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨positivePart f,by simp [positivePart]⟩

theorem arithmetic_pos (f : ℕ → ℂ) (hn : 0 < n) : arithmetic f n = f n := by
  change positivePart f n = _
  simp [positivePart,hn.ne']

theorem arithmetic_mult (hf : MultiplicativeDisk f) : (arithmetic f).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨(arithmetic_pos f one_pos).trans hf.1,?_⟩
  intro m n hm hn e
  have hm' := Nat.pos_of_ne_zero hm
  have hn' := Nat.pos_of_ne_zero hn
  rw [arithmetic_pos f (Nat.mul_pos hm' hn'),arithmetic_pos f hm',arithmetic_pos f hn',
    hf.2.2 _ _ hm' hn' e]

def diffFun (f : ℕ → ℂ) := arithmetic f * (moebius : ArithmeticFunction ℂ)

def diffCoeff (f : ℕ → ℂ) (n : ℕ) : ℂ := diffFun f n

theorem diff_mult (hf : MultiplicativeDisk f) : (diffFun f).IsMultiplicative :=
  (arithmetic_mult hf).mul ArithmeticFunction.isMultiplicative_moebius.intCast

theorem diff_sum (f : ℕ → ℂ) (hn : 0 < n) : ∑ d ∈ n.divisors, diffCoeff f d = f n := by
  unfold diffCoeff diffFun
  rw [← ArithmeticFunction.coe_mul_zeta_apply,mul_assoc,ArithmeticFunction.coe_moebius_mul_coe_zeta,
    mul_one,arithmetic_pos f hn]

theorem diff_one (hf : MultiplicativeDisk f) : diffCoeff f 1 = 1 := (diff_mult hf).map_one

theorem diff_prime_pow (f : ℕ → ℂ) (hp : p.Prime) (a : ℕ) :
    diffCoeff f (p^(a+1)) = f (p^(a+1)) - f (p^a) := by
  have h := diff_sum f (pow_pos hp.pos (a+1))
  have g := diff_sum f (pow_pos hp.pos a)
  rw [Nat.sum_divisors_prime_pow hp,sum_range_succ] at h
  rw [Nat.sum_divisors_prime_pow hp] at g
  rw [g] at h
  exact eq_sub_of_add_eq (by rwa [add_comm])

theorem diff_prime_norm (hf : Phase f) (hp : p.Prime) (ha : 0 < a) :
    ‖diffCoeff f (p^a)‖ = ‖f p - 1‖ := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [diff_prime_pow _ hp,pow_succ,hf.1.2.2 _ _ (pow_pos hp.pos _) hp.pos,
    ← mul_sub_one,norm_mul,hf.2 _ (pow_pos hp.pos _),one_mul]

theorem mult_product {R : Type*} [CommMonoidWithZero R] {F : ArithmeticFunction R}
    (hf : F.IsMultiplicative) (hn : 0 < n) :
    F n = ∏ p ∈ n.primeFactors, F (p^n.factorization p) := by
  simpa only [Finsupp.prod,Nat.support_factorization] using hf.multiplicative_factorization F hn.ne'

theorem prime_power_pos (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))

theorem diff_product (hf : MultiplicativeDisk f) (hn : 0 < n) :
    diffCoeff f n = ∏ p ∈ n.primeFactors, diffCoeff f (p^n.factorization p) :=
  mult_product (diff_mult hf) hn

theorem diff_norm (hf : Phase f) (hn : 0 < n) :
    ‖diffCoeff f n‖ = ∏ p ∈ n.primeFactors, ‖f p - 1‖ := by
  rw [diff_product hf.1.disk hn,norm_prod]
  exact prod_congr rfl fun p hp =>
    diff_prime_norm hf (Nat.mem_primeFactors.mp hp).1 (prime_power_pos hp)

theorem diff_support (hf : Phase f) (hn : 0 < n)
    (h : diffCoeff f n ≠ 0) (hp : p ∈ n.primeFactors) : f p ≠ 1 := by
  have e := (norm_ne_zero_iff.mpr h)
  rw [diff_norm hf hn] at e
  intro hh
  exact e (prod_eq_zero hp (by simp [hh]))

theorem diff_abs_bound (hf : MultiplicativeDisk f) (hn : 0 < n) :
    ‖diffCoeff f n‖ ≤ 2^n.primeFactors.card := by
  rw [diff_product hf hn,norm_prod,← prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  have pr := (Nat.mem_primeFactors.mp hp).1
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (prime_power_pos hp).ne'
  rw [ha,diff_prime_pow _ pr]
  exact (norm_sub_le _ _).trans ((add_le_add (hf.2.1 _ (pow_pos pr.pos _))
    (hf.2.1 _ (pow_pos pr.pos _))).trans_eq (by norm_num))

end
end AffineElliott
end

-- AffineElliott.MeanCompare
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {x x' y t ε δ : ℝ} {g h : ℕ → ℂ} {S T : Finset ℕ}

def outerTerm (g h : ℕ → ℂ) (t x : ℝ) (d : ℕ) :=
  g d / d * arch t d * tmean t (x/d) h

theorem outer_norm (g h : ℕ → ℂ) (t x : ℝ) {d : ℕ} (hd : 0 < d) :
    ‖outerTerm g h t x d‖ = ‖g d‖/d * ‖tmean t (x/d) h‖ := by
  rw [outerTerm,norm_mul,norm_mul,norm_div,Complex.norm_natCast,(arch_phase _).2 d hd,mul_one]

theorem outer_bound (t : ℝ) (hx : 0 < x) {d : ℕ} (hd : 0 < d)
    (hh : ∀ n, 0 < n → ‖h n‖ ≤ 1) :
    ‖outerTerm g h t x d‖ ≤ ‖g d‖/d := by
  rw [outer_norm _ _ _ _ hd]
  exact mul_le_of_le_one_right (by positivity) (tmean_bound _ (by positivity) hh)

theorem outer_drift (hx : 0 < x) {d : ℕ} (hd : 0 < d)
    (he : ‖tmean t (x/d) h - waveAverage t (x/d) * tmean 0 (x'/d) h‖ ≤ ε) :
    ‖outerTerm g h t x d - waveAverage t x * outerTerm g h 0 x' d‖ ≤ ‖g d‖/d * ε := by
  have e : outerTerm g h t x d - waveAverage t x * outerTerm g h 0 x' d =
      (g d / d * arch t d) *
      (tmean t (x/d) h - waveAverage t (x/d) * tmean 0 (x'/d) h) := by
    simp only [outerTerm,show arch 0 d = 1 by simp [arch],mul_one,mul_sub]
    rw [← mul_assoc _ (waveAverage t (x/d)),mul_assoc _ (arch t d) (waveAverage t (x/d)),wave_scale _ hd hx]
    ring
  rw [e,norm_mul,norm_mul,norm_div,Complex.norm_natCast,(arch_phase _).2 _ hd,mul_one]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem compare_main (hx : 0 < x)
    (he : ∀ d ∈ T, 0 < d ∧ ‖tmean t (x/d) h - waveAverage t (x/d) * tmean 0 (x'/d) h‖ ≤ ε) :
    ‖(∑ d ∈ T, outerTerm g h t x d) - waveAverage t x * ∑ d ∈ T, outerTerm g h 0 x' d‖ ≤
      (∑ d ∈ T, ‖g d‖/d) * ε := by
  rw [mul_sum,← sum_sub_distrib,sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun d hd => outer_drift hx (he d hd).1 (he d hd).2)

theorem sum_restrict {f : ℕ → ℂ} (h : T ⊆ S) :
    ‖(∑ d ∈ S, f d) - ∑ d ∈ T, f d‖ ≤ ∑ d ∈ S \ T, ‖f d‖ := by
  rw [← sum_sdiff_eq_sub h]
  exact norm_sum_le _ _

theorem compare_three {a b c d z : ℂ} {δ' : ℝ} (hz : ‖z‖ ≤ 1)
    (ha : ‖a-b‖ ≤ δ) (hb : ‖b-z*c‖ ≤ ε) (hc : ‖d-c‖ ≤ δ') :
    ‖a-z*d‖ ≤ δ + ε + δ' := by
  have hd : ‖z*c-z*d‖ ≤ δ' := by
    rw [← mul_sub,norm_mul,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hc
  rw [show a-z*d = (a-b)+(b-z*c)+(z*c-z*d) by ring]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hd)

theorem sum_rough_late {R : ℝ} (hy : 1 ≤ y) (hl : 1 ≤ log y) (hx : 1 ≤ x)
    (hR : 0 ≤ R) (h : ∀ d ∈ T, d ∈ largeParts y ⌊x⌋₊ ∧ d ≠ 1 ∧ log x - log d ≤ R) :
    ∑ d ∈ T, 1/(d:ℝ) ≤ 64*(1+R)/log y := by
  have h₁ := Nat.floor_pos.mpr hx
  refine rough_band hy hl h₁ hR fun d hd => ?_
  obtain ⟨e,k,l⟩ := h d hd
  exact ⟨mem_erase.mpr ⟨k,e⟩, by
    linarith [log_le_log (Nat.cast_pos.mpr h₁) (Nat.floor_le (zero_le_one.trans hx))]⟩

theorem log_floor_iff {d : ℕ} (hd : 0 < d) (hx : 0 < x) :
    d ≤ ⌊x⌋₊ ↔ log d ≤ log x := by
  rw [log_le_log_iff (Nat.cast_pos.mpr hd) hx,Nat.le_floor_iff hx.le]

end
end AffineElliott
end

-- AffineElliott.PhaseFactor
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {f g : ℕ → ℂ} {n p : ℕ}

theorem Phase.mul (hf : Phase f) (hg : Phase g) : Phase (fun n => f n * g n) :=
  ⟨hf.1.mul hg.1,fun n hn => by rw [norm_mul,hf.2 _ hn,hg.2 _ hn,one_mul]⟩

theorem Phase.bar (hf : Phase f) : Phase (fun n => conj (f n)) := by
  refine ⟨⟨by simp [hf.1.1],fun n hn => ?_,fun m n hm hn => ?_⟩,fun n hn => ?_⟩
  · rw [Complex.norm_conj,hf.2 _ hn]
  · simp only [hf.1.2.2 _ _ hm hn,map_mul]
  rw [Complex.norm_conj,hf.2 _ hn]

theorem Phase.cancel (hf : Phase f) (hn : 0 < n) : f n * conj (f n) = 1 := by
  simp [Complex.mul_conj',hf.2 _ hn]

theorem CompleteDisk.pow (hf : CompleteDisk f) (hn : 0 < n) (a : ℕ) :
    f (n^a) = (f n)^a := by
  induction a with
  | zero => simp [hf.1]
  | succ a ih => rw [pow_succ,hf.2.2 _ _ (pow_pos hn _) hn,ih,pow_succ]

def fromPrimes (f : ℕ → ℂ) (n : ℕ) : ℂ := n.factorization.prod fun p e => f p ^ e

theorem fromPrimes_prime (f : ℕ → ℂ) (hp : p.Prime) : fromPrimes f p = f p := by
  simp [fromPrimes,Finsupp.prod,Nat.support_factorization,hp.primeFactors,hp.factorization_self]

theorem fromPrimes_mul (f : ℕ → ℂ) {m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    fromPrimes f (n*m) = fromPrimes f n * fromPrimes f m := by
  simp only [fromPrimes,Nat.factorization_mul hn.ne' hm.ne']
  exact Finsupp.prod_add_index' (fun p => pow_zero _) (fun p i j => pow_add _ i j)

theorem fromPrimes_phase (h : ∀ p : ℕ, p.Prime → ‖f p‖ = 1) : Phase (fromPrimes f) := by
  have he (n : ℕ) : ‖fromPrimes f n‖ = 1 := by
    rw [fromPrimes,Finsupp.prod,Nat.support_factorization,norm_prod]
    exact prod_eq_one fun p hp => by rw [norm_pow,h p (Nat.mem_primeFactors.mp hp).1,one_pow]
  exact ⟨⟨by simp [fromPrimes],fun n _ => (he n).le,fun _ _ => fromPrimes_mul f⟩,fun n _ => he n⟩

theorem CompleteDisk.product (hf : CompleteDisk f) (hn : 0 < n) :
    f n = fromPrimes f n := by
  rw [← arithmetic_pos f hn,mult_product (arithmetic_mult hf.disk) hn,
    fromPrimes,Finsupp.prod,Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  have h := (Nat.mem_primeFactors.mp hp).1.pos
  rw [arithmetic_pos _ (pow_pos h _),hf.pow h]

theorem CompleteDisk.agree (hf : CompleteDisk f) (hg : CompleteDisk g) (hn : 0 < n)
    (h : ∀ p ∈ n.primeFactors, f p = g p) : f n = g n := by
  rw [hf.product hn,hg.product hn]
  simp only [fromPrimes,Finsupp.prod,Nat.support_factorization]
  exact prod_congr rfl fun p hp => by rw [h _ hp]

theorem arch_add (s t : ℝ) (n : ℕ) : arch (s+t) n = arch s n * arch t n := by
  simp [arch,add_mul,Complex.exp_add]

end
end AffineElliott
end

-- AffineElliott.EulerCost
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {f : ℕ → ℂ} {Y : ℝ}

theorem factorial_majorant {F : ArithmeticFunction ℝ} (hf : F.IsMultiplicative)
    (hpos : ∀ n, 0 ≤ F n) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, F n ≤
      ∏ p ∈ N.factorial.primeFactors,
        ∑ i ∈ range (N.factorial.factorization p + 1), F (p^i) := by
  have hm := hf.mul (ArithmeticFunction.isMultiplicative_zeta.natCast (R:=ℝ))
  have h := mult_product hm (Nat.factorial_pos N)
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  calc
    _ ≤ ∑ n ∈ N.factorial.divisors, F n := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ => hpos d
      exact fun n hn => Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2,
        (Nat.factorial_pos _).ne'⟩
    _ = _ := h.trans (prod_congr rfl (fun p hp => by
      rw [ArithmeticFunction.coe_mul_zeta_apply,Nat.sum_divisors_prime_pow (Nat.mem_primeFactors.mp hp).1]))

theorem prefix_product {F : ArithmeticFunction ℝ} (hf : F.IsMultiplicative)
    (hpos : ∀ n, 0 ≤ F n) {G : ℕ → ℝ} (hg : ∀ p : ℕ, p.Prime → 0 ≤ G p)
    (hl : ∀ p : ℕ, p.Prime → ∀ a : ℕ, ∑ i ∈ range (a+1), F (p^i) ≤ exp (G p))
    (hs : ∀ p : ℕ, p.Prime → Y < p → G p = 0) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, F n ≤ exp (∑ p ∈ primes Y, G p) := by
  apply (factorial_majorant hf hpos N).trans
  calc
    _ ≤ ∏ p ∈ N.factorial.primeFactors, exp (G p) :=
      Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => hpos _)
        (fun p hp => hl p (Nat.mem_primeFactors.mp hp).1 _)
    _ ≤ _ := by
      rw [← Real.exp_sum,exp_le_exp]
      let S := N.factorial.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ Y)
      have e : ∑ p ∈ S, G p = ∑ p ∈ N.factorial.primeFactors, G p := by
        refine sum_subset (filter_subset _ _) ?_
        exact fun p hp h => hs p (Nat.mem_primeFactors.mp hp).1
          (lt_of_not_ge fun h₁ => h (mem_filter.mpr ⟨hp,h₁⟩))
      rw [← e]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => hg p (mem_filter.mp hp).2
      intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      exact (primes_mem ((Nat.cast_nonneg _).trans b)).mpr ⟨(Nat.mem_primeFactors.mp a).1,b⟩

theorem geometric_half {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/2) (n : ℕ) :
    ∑ i ∈ range n, r^i ≤ 2 := by
  have h : 0 ≤ ∑ i ∈ range n, r^i := by positivity
  linarith [geom_sum_mul r n,pow_nonneg hr n,mul_le_mul_of_nonneg_left hu h]

theorem geom_reciprocal {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ∑ i ∈ range a, 1/((p:ℝ)^(i+1)) ≤ 2/(p:ℝ) := by
  have e : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : (0:ℝ) < p := by linarith
  have k := geometric_half (show 0 ≤ 1/(p:ℝ) by positivity)
    (one_div_le_one_div_of_le (by norm_num) e) a
  simp only [pow_succ,← div_div,← sum_div]
  refine div_le_div_of_nonneg_right ?_ h.le
  simpa [div_pow] using k

def diffWeight (f : ℕ → ℂ) : ArithmeticFunction ℝ :=
  ⟨fun d => ‖diffCoeff f d‖/(d:ℝ),by simp⟩

theorem diffWeight_mult (hf : MultiplicativeDisk f) : (diffWeight f).IsMultiplicative := by
  refine ⟨show ‖diffCoeff f 1‖/(↑(1:ℕ):ℝ) = 1 by simp [diff_one hf],?_⟩
  intro n m h
  change ‖diffFun f (n*m)‖/(↑(n*m):ℝ) = ‖diffFun f n‖/n * (‖diffFun f m‖/m)
  rw [(diff_mult hf).map_mul_of_coprime h,norm_mul,Nat.cast_mul,div_mul_div_comm]

theorem diff_local (hf : Phase f) (p : ℕ) (hp : p.Prime) (a : ℕ) :
    ∑ i ∈ range (a+1), diffWeight f (p^i) ≤ exp (2 * ‖f p - 1‖ / p) := by
  rw [sum_range_succ',pow_zero,(diffWeight_mult hf.1.disk).map_one]
  apply le_trans _ (add_one_le_exp _)
  apply add_le_add_left
  calc
    _ = ‖f p - 1‖ * ∑ i ∈ range a, 1/(p:ℝ)^(i+1) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      change ‖diffCoeff f (p^(i+1))‖/((p^(i+1):ℕ):ℝ) = _
      rw [diff_prime_norm hf hp (by omega),Nat.cast_pow,← mul_div_assoc,mul_one]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (geom_reciprocal hp a) (norm_nonneg _)).trans_eq (by ring)

theorem diff_mass (hf : Phase f) (hs : ∀ p : ℕ, p.Prime → Y < p → f p = 1) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, ‖diffCoeff f d‖/d ≤ exp (∑ p ∈ primes Y, 2*‖f p - 1‖/p) := by
  refine prefix_product (diffWeight_mult hf.1.disk)
    (fun n => show 0 ≤ ‖diffCoeff f n‖/n by positivity)
    (G:=fun p => 2*‖f p - 1‖/p) (fun p _ => by positivity) (diff_local hf) ?_ N
  exact fun p hp h => by simp [hs p hp h]

end
end AffineElliott
end

-- AffineElliott.FullTwist
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open DirichletCharacter
variable {n p q b : ℕ} {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}

def extendedChar (χ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  fromPrimes fun p : ℕ => if p ∣ q then 1 else χ p

def fullTwist (χ : DirichletCharacter ℂ q) (s : ℝ) (n : ℕ) : ℂ :=
  extendedChar χ n * arch s n

theorem extendedChar_prime (χ : DirichletCharacter ℂ q) (hp : p.Prime) :
    extendedChar χ p = if p ∣ q then 1 else χ p := fromPrimes_prime _ hp

theorem char_unit [NeZero q] (χ : DirichletCharacter ℂ q) (hn : n.Coprime q) :
    ‖χ n‖ = 1 := χ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime _ _).mpr hn).unit

theorem extendedChar_phase [NeZero q] (χ : DirichletCharacter ℂ q) :
    Phase (extendedChar χ) := by
  refine fromPrimes_phase (fun p hp => ?_)
  split
  · exact norm_one
  · rename_i h
    exact char_unit χ (hp.coprime_iff_not_dvd.mpr h)

theorem fullTwist_phase [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℝ) :
    Phase (fullTwist χ s) := (extendedChar_phase χ).mul (arch_phase s)

theorem extendedChar_unit [NeZero q] (χ : DirichletCharacter ℂ q) (hn : 0 < n)
    (hc : n.Coprime q) : extendedChar χ n = χ n := by
  have hh : CompleteDisk (fun d : ℕ => χ d) := by
    exact ⟨by simp,fun _ _ => χ.norm_le_one _,fun _ _ _ _ => by simp⟩
  refine (extendedChar_phase χ).1.agree hh hn (fun p hp => ?_)
  obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hp
  exact (extendedChar_prime χ pr).trans (ite_eq_right
    (pr.coprime_iff_not_dvd.mp (hc.of_dvd_left dvd)))

theorem fullTwist_unit [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hn : 0 < n) (hc : n.Coprime q) : fullTwist χ t n = twist χ t n := by
  rw [fullTwist,extendedChar_unit χ hn hc,twist,arch_eq hn]

theorem fullTwist_pair [NeZero q] [NeZero b] (hχ : χ.IsPrimitive)
    (ha : Aligned χ (ψ.ringHomComp (starRingEnd ℂ))) (s t : ℝ) (hn : 0 < n) :
    fullTwist χ t n * twist ψ s n = if n.Coprime b then arch (t+s) n else 0 := by
  obtain ⟨hd,he⟩ := ha.descend hχ
  by_cases h : n.Coprime b
  · have e : χ n = conj (ψ n) := (changed_value χ hd h).symm.trans (by rw [he]; rfl)
    rw [ite_eq_left h,fullTwist,extendedChar_unit χ hn (h.of_dvd_right hd),e,twist,
      ← arch_eq hn,arch_add,mul_mul_mul_comm,Complex.conj_mul',char_unit ψ h]
    simp
  · have hz := ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime n b).mp h)
    simp [twist,hz,h]

end
end AffineElliott
end

-- AffineElliott.SmoothDrift
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {K x x' y t L : ℝ}

def smoothDensity (y L : ℝ) :=
  ∑ d ∈ largeParts y ⌊exp L⌋₊, muC d / (d:ℂ)

theorem smooth_inner (hl' : 0 ≤ L) (hx : 0 < x) (hL : L ≤ log x) (t y : ℝ) :
    ‖(∑ d ∈ largeParts y ⌊exp L⌋₊, outerTerm muC (fun _ => 1) t x d) -
      waveAverage t x * smoothDensity y L‖ ≤
    exp L * ((3+|t| * log x)/x) := by
  have h₀ : exp L ≤ x := (le_log_iff_exp_le hx).mp hL
  have hl : 0 ≤ log x := hl'.trans hL
  rw [smoothDensity,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((3+|t| * log x)/x) ?_).trans ?_)
  · intro d hd
    obtain ⟨⟨h,l⟩,_⟩ := mem_large.mp hd
    have hd₀ : (0:ℝ) < d := by positivity
    have hx' : 1 ≤ x / d := (one_le_div hd₀).mpr
      (((Nat.le_floor_iff (exp_pos L).le).mp l).trans h₀)
    have e : outerTerm muC (fun _ => 1) t x d - waveAverage t x * (muC d / d) =
        (muC d / d * arch t d) * (tmean t (x/d) (fun _ => 1) - waveAverage t (x/d)) := by
      rw [outerTerm,mul_sub,mul_assoc _ (arch t d) (waveAverage _ _),wave_scale _ h hx]
      ring
    rw [e,norm_mul,norm_mul,norm_div,Complex.norm_natCast,(arch_phase _).2 d h,mul_one]
    calc
      _ ≤ 1/(d:ℝ) * ((3 + |t| * log x)/(x/d)) := by
        refine mul_le_mul (div_le_div_of_nonneg_right (mu_norm _) hd₀.le)
          ((tmean_one t hx').trans ?_) (norm_nonneg _) (by positivity)
        gcongr
        exact div_le_self hx.le (by exact_mod_cast h)
      _ = _ := by field_simp
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_trans ?_ (Nat.floor_le (exp_pos L).le)
    exact_mod_cast (card_le_card (show largeParts y ⌊exp L⌋₊ ⊆ Ioc 0 ⌊exp L⌋₊ from
      filter_subset _ _)).trans (by simp)

theorem smooth_approx (hy : 1 ≤ y) (hly : 1 ≤ log y) (hk : 1 ≤ K)
    (hx : 0 < x) (hl : 0 ≤ L) (h₁ : L + K ≤ log x) (h₂ : log x ≤ L+2*K)
    (ht : (3+|t| * log x)*log y ≤ exp K) :
    ‖tmean t x (smoothTest y) - waveAverage t x * smoothDensity y L‖ ≤
      200*K/log y := by
  let S := largeParts y ⌊x⌋₊
  let T := largeParts y ⌊exp L⌋₊
  let a := outerTerm muC (fun _ => 1) t x
  have h₀ : 1 ≤ x := (log_nonneg_iff hx).mp (by linarith)
  have hl₁ : L ≤ log x := by linarith
  have h₃ := (le_log_iff_exp_le hx).mp hl₁
  have hsub : T ⊆ S := filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono h₃))
  have hb : ∑ d ∈ S \ T, 1/(d:ℝ) ≤ 64*(1+2*K)/log y := by
    refine sum_rough_late hy hly h₀ (by linarith) fun d hd => ?_
    obtain ⟨h,h'⟩ := mem_sdiff.mp hd
    obtain ⟨⟨g,_⟩,l⟩ := mem_large.mp h
    have hv : exp L < d := lt_of_not_ge fun u => h' (mem_large.mpr ⟨⟨g,Nat.le_floor u⟩,l⟩)
    have hw := log_lt_log (exp_pos _) hv
    rw [log_exp] at hw
    refine ⟨h,?_,by linarith⟩
    rintro rfl
    simp at hw
    linarith
  have hv : ‖tmean t x (smoothTest y) - ∑ d ∈ T, a d‖ ≤ 64*(1+2*K)/log y := by
    rw [smooth_mean _ _ hx]
    refine (sum_restrict (f:=a) hsub).trans (le_trans (sum_le_sum fun d hd => ?_) hb)
    exact (outer_bound t hx (mem_large.mp (mem_sdiff.mp hd).1).1.1
      (h:=fun _ => 1) (fun _ _ => by simp)).trans
        (div_le_div_of_nonneg_right (mu_norm _) (by positivity))
  have hc : exp L * ((3+|t| * log x)/x) ≤ 1/log y := by
    have he := (exp_le_exp.mpr h₁)
    rw [exp_add,exp_log hx] at he
    rw [← mul_div_assoc,div_le_div_iff₀ hx (by linarith : 0 < log y),one_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ht (exp_pos L).le).trans he
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ d ∈ T, a d) _).trans
  refine (add_le_add hv ((smooth_inner hl hx hl₁ t y).trans hc)).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem smooth_drift (hy : 1 ≤ y) (hly : 1 ≤ log y) (hk : 1 ≤ K)
    (hx : 0 < x) (hx' : 0 < x') (h₁ : 2*K ≤ log x') (h₂ : |log x-log x'| ≤ K)
    (ht : (3+|t| * log x)*log y ≤ exp K) :
    ‖tmean t x (smoothTest y) - waveAverage t x * tmean 0 x' (smoothTest y)‖ ≤
      400*K/log y := by
  let L := min (log x) (log x') - K
  rw [abs_le] at h₂
  have hl : 0 ≤ L := sub_nonneg.mpr (le_min (by linarith) (by linarith))
  have h : L + K ≤ log x ∧ L + K ≤ log x' ∧ log x ≤ L+2*K ∧ log x' ≤ L+2*K := by
    unfold L
    rcases le_total (log x) (log x') with e|e
    · rw [min_eq_left e]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
    rw [min_eq_right e]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have a := smooth_approx hy hly hk hx hl h.1 h.2.2.1 ht
  have h₃ : (3+|(0:ℝ)| * log x')*log y ≤ exp K := by
    rw [abs_zero,zero_mul,add_zero]
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg (abs_nonneg t) (show 0 ≤ log x by linarith))) (show 0 ≤ log y by linarith)) ht
  have b := smooth_approx hy hly hk hx' hl h.2.1 h.2.2.2 h₃
  rw [wave_zero hx',one_mul] at b
  exact (compare_three (wave_average_bound t hx) a (show ‖waveAverage t x * smoothDensity y L - waveAverage t x * smoothDensity y L‖ ≤ 0 by simp)
    b).trans_eq (by ring)

end
end AffineElliott
end

-- AffineElliott.DiffBand
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_nonneg)
variable {f : ℕ → ℂ} {N a d : ℕ} {B L R : ℝ}

def MassBound (f : ℕ → ℂ) (B : ℝ) : Prop :=
  ∀ N : ℕ, ∑ n ∈ Ioc 0 N, ‖diffCoeff f n‖/n ≤ B

theorem diff_remove_pow (hf : Phase f) (ha : 0 < a) {p i : ℕ} (hp : p.Prime) (hi : 0 < i) :
    ‖diffCoeff f (a*p^i)‖ ≤ 2*‖diffCoeff f a‖ := by
  rw [diff_norm hf (Nat.mul_pos ha (pow_pos hp.pos _)),Nat.primeFactors_mul ha.ne'
    (pow_pos hp.pos _).ne',Nat.primeFactors_prime_pow hi.ne' hp,union_singleton,
    diff_norm hf ha]
  by_cases h : p ∈ a.primeFactors
  · rw [insert_eq_of_mem h]; linarith [show 0 ≤ ∏ r ∈ a.primeFactors, ‖f r-1‖ by positivity]
  rw [prod_insert h]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (norm_sub_le _ _).trans (by rw [hf.2 _ hp.pos,norm_one]; norm_num)

theorem diff_remove (hf : Phase f) (ha : 0 < a) (d : ℕ) :
    ‖diffCoeff f (a*d)‖ * vonMangoldt d ≤ 2*‖diffCoeff f a‖ * vonMangoldt d := by
  by_cases h : IsPrimePow d
  · obtain ⟨p,i,hp,hi,rfl⟩ := h
    exact mul_le_mul_of_nonneg_right (diff_remove_pow hf ha (Nat.prime_iff.mpr hp) hi)
      vonMangoldt_nonneg
  simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]

theorem log_hyperbola (F : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, F n * log n =
      ∑ a ∈ Ioc 0 N, ∑ d ∈ Ioc 0 (N/a), F (a*d) * vonMangoldt d := by
  rw [← hyperbola N (fun a d => F (a*d) * vonMangoldt d)]
  refine sum_congr rfl fun n _ => ?_
  rw [← vonMangoldt_sum,← Nat.sum_div_divisors,mul_sum]
  exact sum_congr rfl fun d hd => by rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]

theorem diff_total_log (hf : Phase f) (hb : MassBound f B) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖diffCoeff f n‖ * log n ≤ 16*B*N := by
  rw [log_hyperbola]
  calc
    _ ≤ 16 * (∑ n ∈ Ioc 0 N, ‖diffCoeff f n‖/n) * N := by
      rw [mul_sum,sum_mul]
      refine sum_le_sum fun a ha => ?_
      have h := Chebyshev.psi_le_const_mul_self (show 0 ≤ (N:ℝ)/a by positivity)
      rw [Chebyshev.psi,Nat.floor_div_natCast,Nat.floor_natCast] at h
      have h₀ := (log_le_self (show (0:ℝ) ≤ 4 by norm_num))
      have he := h.trans (mul_le_mul_of_nonneg_right (by linarith : log 4 + 4 ≤ 8)
        (by positivity))
      refine (sum_le_sum (fun d _ => diff_remove hf (mem_Ioc.mp ha).1 d)).trans ?_
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)
    _ ≤ _ := by gcongr; exact hb N

theorem diff_band {T : Finset ℕ} (hf : Phase f) (hb : MassBound f B)
    (hB : 0 ≤ B) (hL : 0 < L) (hR : 0 ≤ R) (hN : 0 < N)
    (ht : ∀ d ∈ T, d ∈ Ioc 0 N ∧ L/2 ≤ log d ∧ log N - log d ≤ R) :
    ∑ d ∈ T, ‖diffCoeff f d‖/d ≤ 2*(32*B/L)*(1+R) := by
  refine band_cost (f:=fun d => ‖diffCoeff f d‖) hN hR (by positivity)
    (fun d hd => ⟨(mem_Ioc.mp (ht d hd).1).1,(mem_Ioc.mp (ht d hd).1).2,
      (ht d hd).2.2,norm_nonneg _⟩) ?_
  intro u
  apply le_of_mul_le_mul_right _ (half_pos hL)
  rw [sum_mul]
  calc
    _ ≤ ∑ d ∈ T with d ≤ u, ‖diffCoeff f d‖*log d :=
      sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (ht d (mem_filter.mp hd).1).2.1 (norm_nonneg _)
    _ ≤ ∑ d ∈ Ioc 0 u, ‖diffCoeff f d‖*log d := by
      refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun d hd _ => ?_
      · obtain ⟨e,h⟩ := mem_filter.mp hd
        exact mem_Ioc.mpr ⟨(mem_Ioc.mp (ht d e).1).1,h⟩
      · exact mul_nonneg (norm_nonneg _) (log_nonneg (by exact_mod_cast (mem_Ioc.mp hd).1))
    _ ≤ _ := (diff_total_log hf hb u).trans_eq (by field_simp; ring)

end
end AffineElliott
end

-- AffineElliott.DiffTail
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
variable {f : ℕ → ℂ} {N a d : ℕ} {B z R : ℝ}

theorem prime_power_majorant {F : ℕ → ℝ} (h₀ : ∀ d, 0 ≤ F d)
    (hs : ∀ d, 0 < d → F d ≠ 0 → ∃ p ∈ primes z, ∃ i : ℕ, p^(i+1) = d) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, F d ≤ ∑ p ∈ primes z, ∑ i ∈ range N, F (p^(i+1)) := by
  let S := (Ioc 0 N).filter (fun d => F d ≠ 0)
  have he : ∑ d ∈ S, F d = ∑ d ∈ Ioc 0 N, F d := by
    refine sum_subset (filter_subset _ _) fun d hd h => ?_
    exact by_contra fun e => h (mem_filter.mpr ⟨hd,e⟩)
  let e (u : ℕ × ℕ) := u.1 ^ (u.2 + 1)
  have h : S ⊆ ((primes z) ×ˢ range N).image e := by
    intro d hd
    obtain ⟨hd,hf⟩ := mem_filter.mp hd
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hd
    obtain ⟨p,hp,i,rfl⟩ := hs d ha hf
    have k : i+1 < p^(i+1) := Nat.lt_pow_self (mem_filter.mp hp).2.one_lt
    exact mem_image.mpr ⟨(p,i),mem_product.mpr ⟨hp,mem_range.mpr (by dsimp; omega)⟩,rfl⟩
  rw [← he,← sum_product']
  refine (sum_le_sum_of_subset_of_nonneg h (fun d _ _ => h₀ d)).trans ?_
  exact sum_image_le_of_nonneg (fun _ _ => h₀ _)

theorem diff_prime_sum (hf : Phase f) (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1)
    (hz : 1 ≤ z) (ha : 0 < a) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, ‖diffCoeff f (a*d)‖/((a*d:ℕ):ℝ) * vonMangoldt d ≤
      ‖diffCoeff f a‖/a * (8 * log z) := by
  let F (d : ℕ) := ‖diffCoeff f (a*d)‖/((a*d:ℕ):ℝ) * vonMangoldt d
  have h₀ (d : ℕ) : 0 ≤ F d := mul_nonneg (by positivity) vonMangoldt_nonneg
  have h₁ (d : ℕ) (hd : 0 < d) (h : F d ≠ 0) : ∃ p ∈ primes z, ∃ i : ℕ, p^(i+1) = d := by
    have h' : IsPrimePow d := by
      by_contra e
      exact h (by simp [F,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr e])
    obtain ⟨p,i,hp,hi,rfl⟩ := h'
    have pr := Nat.prime_iff.mpr hp
    have h₂ : diffCoeff f (a*p^i) ≠ 0 := fun e => h (by simp [F,e])
    have hh : p ∈ (a*p^i).primeFactors := Nat.mem_primeFactors.mpr
      ⟨pr,dvd_mul_of_dvd_right (dvd_pow_self _ hi.ne') _,(Nat.mul_pos ha hd).ne'⟩
    have e : (p:ℝ) ≤ z := le_of_not_gt (fun e =>
      diff_support hf (Nat.mul_pos ha hd) h₂ hh (hs p pr e))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact ⟨p,(primes_mem (zero_le_one.trans hz)).mpr ⟨pr,e⟩,j,rfl⟩
  apply (prime_power_majorant h₀ h₁ N).trans
  calc
    _ ≤ 4 * (‖diffCoeff f a‖/a) * ∑ p ∈ primes z, log p / p := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have pr := (mem_filter.mp hp).2
      have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast pr.one_le)
      calc
        _ ≤ ∑ i ∈ range N, (2 * ‖diffCoeff f a‖/a * log p) * (1/(p:ℝ)^(i+1)) := by
          refine sum_le_sum fun i _ => ?_
          unfold F
          rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
            ArithmeticFunction.vonMangoldt_apply_prime pr,Nat.cast_mul,Nat.cast_pow]
          exact (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (diff_remove_pow hf ha pr (Nat.succ_pos i)) (by positivity))
            hl).trans_eq (by ring)
        _ ≤ _ := by
          rw [← mul_sum]
          exact (mul_le_mul_of_nonneg_left (geom_reciprocal pr N) (by positivity)).trans_eq (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (log_prime_budget hz) (by positivity)).trans_eq (by ring)

theorem diff_moment (hf : Phase f) (hb : MassBound f B) (hz : 1 ≤ z)
    (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖diffCoeff f n‖/n * log n ≤ B * (8 * log z) := by
  rw [log_hyperbola]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hb N) (mul_nonneg (by norm_num) (log_nonneg hz)))
  rw [sum_mul]
  exact sum_le_sum fun a ha => diff_prime_sum hf hs hz (mem_Ioc.mp ha).1 _

theorem diff_tail {T : Finset ℕ} (hf : Phase f) (hb : MassBound f B) (hz : 1 ≤ z)
    (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1) (hr : 0 < R)
    (ht : ∀ d ∈ T, d ∈ Ioc 0 N ∧ R ≤ log d) :
    ∑ n ∈ T, ‖diffCoeff f n‖/n ≤ B * (8 * log z) / R := by
  rw [le_div_iff₀ hr,sum_mul]
  apply le_trans _ (diff_moment hf hb hz hs N)
  exact (sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (ht d hd).2 (by positivity)).trans
    (sum_le_sum_of_subset_of_nonneg (fun d hd => (ht d hd).1) (fun d hd _ =>
      mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast (mem_Ioc.mp hd).1))))

end
end AffineElliott
end

-- AffineElliott.Central
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {N : ℕ} {y U : ℝ} {f B w : ℕ → ℂ}

theorem smallParts_le (N : ℕ) (y : ℝ) : ((smallParts y N).card:ℝ) ≤ N := by
  exact_mod_cast (card_le_card (show smallParts y N ⊆ Ioc 0 N from filter_subset _ _)).trans
    (by simp)

theorem div_log_lower {d : ℕ} (hd : 0 < d) (hn : d ≤ N) :
    log N - log d - 1 ≤ log (N/d : ℕ) := by
  have h₀ : (0:ℝ) < N := Nat.cast_pos.mpr (hd.trans_le hn)
  have h₁ : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have h₂ : (0:ℝ) < ↑(N/d : ℕ) := Nat.cast_pos.mpr (Nat.div_pos hn hd)
  have he : N ≤ 2 * d * (N/d) := by
    apply (Nat.lt_mul_div_succ N hd).le.trans
    rw [mul_assoc,mul_left_comm]
    exact Nat.mul_le_mul_left d (by have := Nat.div_pos hn hd; omega)
  have h := log_le_log h₀ (show (N:ℝ) ≤ 2 * d * ↑(N/d : ℕ) by exact_mod_cast he)
  rw [log_mul (by positivity) h₂.ne',log_mul (by positivity) h₁.ne'] at h
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem short_mass {T : Finset ℕ} (hN : 0 < N) (hy : 1 ≤ y) (hU : 2 ≤ U)
    (hs : U ≤ log y) (hL : log y / U ≤ log N)
    (h : ∀ d ∈ T, d ∈ largeParts y N ∧ log N - log d < log y / U) :
    ∑ d ∈ T, ((smallParts y (N/d)).card:ℝ) ≤ 128/U * N := by
  have hu : 0 < U := by linarith
  have hl := hu.trans_le hs
  have he : ∑ d ∈ T, 1/(d:ℝ) ≤ 64 * (1+log y/U) / log y := by
    refine rough_band hy (by linarith) hN (by positivity) ?_
    intro d hd
    obtain ⟨e,r⟩ := h d hd
    refine ⟨mem_erase.mpr ⟨?_,e⟩,r.le⟩
    rintro rfl
    rw [Nat.cast_one,log_one,sub_zero] at r
    exact r.not_ge hL
  have hk : 64 * (1+log y/U) / log y ≤ 128/U := by
    field_simp
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (he.trans hk) (Nat.cast_nonneg N))
  rw [sum_mul]
  exact sum_le_sum fun d _ => (smallParts_le _ _).trans
    ((nat_div_cast_le N d).trans_eq (by ring))

theorem middle_mass {T : Finset ℕ} (hN : 0 < N) (hy : 1 ≤ y) (hU : 2 ≤ U)
    (hs : U ≤ log y) (h : ∀ d ∈ T, d ∈ largeParts y N ∧ log N - log d ≤ U * log y) :
    ∑ d ∈ T, ((N/d:ℕ):ℝ) ≤ 130 * U * N := by
  have hu : 0 < U := by linarith
  have hl := hu.trans_le hs
  have he := rough_window hy (by linarith) hN (show 0 ≤ U * log y by positivity) h
  have hk : 1 + 64 * (1+U*log y)/log y ≤ 130*U := by
    field_simp
    nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (he.trans hk) (Nat.cast_nonneg N))
  rw [sum_mul]
  exact sum_le_sum fun d _ => (nat_div_cast_le N d).trans_eq (by ring)

theorem central_charge {g : ℕ → ℝ}
    (hN : 0 < N) (hy : 1 ≤ y) (hU : 2 ≤ U)
    (hs : U ≤ log y) (hL : log y / U ≤ log N)
    (h : ∀ d ∈ largeParts y N, g d ≤ (smallParts y (N/d)).card)
    (hc : ∀ d ∈ largeParts y N, log y / U ≤ log N - log d →
      log N - log d < U * log y → g d ≤ (↑(N/d:ℕ):ℝ) / U^2) :
    ∑ d ∈ largeParts y N, g d ≤ 264 / U * N := by
  have hu : 0 < U := by linarith
  let T := (largeParts y N).filter fun d : ℕ => ¬ log N - log d < log y / U
  let E := (largeParts y N).filter fun d : ℕ => log N - log d < log y / U
  let C := T.filter fun d : ℕ => log N - log d < U*log y
  let D := T.filter fun d : ℕ => ¬ log N - log d < U*log y
  have h₁ : ∑ d ∈ E, g d ≤ 128/U*N :=
    (sum_le_sum fun d hd => h d (mem_filter.mp hd).1).trans
      (short_mass hN hy hU hs hL fun _ hd => mem_filter.mp hd)
  have h₂ : ∑ d ∈ D, g d ≤ 6/U*N := by
    refine (sum_le_sum fun d hd => h d (mem_filter.mp (mem_filter.mp hd).1).1).trans
      (long_tail hN hy (by linarith) hu ?_)
    intro d hd
    obtain ⟨e,k⟩ := mem_filter.mp hd
    exact ⟨(mem_filter.mp e).1,le_of_not_gt k⟩
  have h₃ : ∑ d ∈ C, g d ≤ 130/U*N := by
    calc
      _ ≤ ∑ d ∈ C, (↑(N/d:ℕ):ℝ)/U^2 := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨e,k⟩ := mem_filter.mp hd
        have l := mem_filter.mp e
        exact hc d l.1 (le_of_not_gt l.2) k
      _ ≤ 130*U*N/U^2 := by
        rw [← sum_div]
        exact div_le_div_of_nonneg_right (middle_mass hN hy hU hs (fun _ hd =>
          ⟨(mem_filter.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2.le⟩)) (by positivity)
      _ = _ := by field_simp
  have ht : ∑ d ∈ largeParts y N, g d =
      (∑ d ∈ E, g d) + ((∑ d ∈ C, g d) + ∑ d ∈ D, g d) := by
    unfold C D
    rw [sum_filter_add_sum_filter_not]
    unfold E T
    rw [sum_filter_add_sum_filter_not]
  rw [ht]
  exact (add_le_add h₁ (add_le_add h₃ h₂)).trans_eq (by ring)

theorem central_smooth (hN : 0 < N) (hy : 1 ≤ y) (hU : 2 ≤ U)
    (hs : U ≤ log y) (hL : log y / U ≤ log N)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) (hw : CompleteDisk w)
    (hl : 264 / U * N < ‖∑ n ∈ Ioc 0 N, marked y f B n * w n‖) :
    ∃ v : ℕ, 0 < v ∧ v ≤ N ∧ log y / U - 1 ≤ log v ∧
      (v:ℝ) / U^2 < ‖∑ n ∈ smallParts y v, f n * w n‖ := by
  rw [group_marked _ _ _ _ _ hw.2.2] at hl
  by_contra! h
  apply hl.not_ge
  apply le_trans (norm_sum_le _ _)
  refine le_trans (sum_le_sum (g:=fun d => ‖∑ u ∈ smallParts y (N/d), f u * w u‖)
    (fun d hd => ?_)) (central_charge hN hy hU hs hL ?_ ?_)
  · have hd' := (mem_large.mp hd).1.1
    rw [norm_mul,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_right (norm_nonneg _) (hw.2.1 d hd')).trans (hB d hd'))
  · intro d _
    apply le_trans (norm_sum_le _ _)
    apply sum_le_card_nsmul _ _ 1 (fun n hn => ?_) |>.trans
    · simp
    have hn' := (mem_small.mp hn).1.1
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw.2.1 n hn')).trans (hf n hn')
  · intro d hd e _
    obtain ⟨⟨r,t⟩,_⟩ := mem_large.mp hd
    exact h _ (Nat.div_pos t r) (Nat.div_le_self _ _) (by linarith [div_log_lower r t])

end
end AffineElliott
end

-- AffineElliott.SingleInverse
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {U y : ℝ}

theorem log_ratio_small (hu : 0 < U) {x : ℝ} (hx : U^6 ≤ x) :
    log x / x ≤ 2/U^3 := by
  have h : 0 < x := (by positivity : 0 < U^6).trans_le hx
  have hp := sqrt_pos_of_pos h
  have hl : U^3 ≤ √x := (le_sqrt (by positivity) h.le).mpr (by linarith)
  have he : log x ≤ 2*√x := by
    have e := log_pow (√x) 2
    rw [sq_sqrt h.le,Nat.cast_ofNat] at e
    linarith [log_le_self hp.le]
  rw [div_le_div_iff₀ h (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ U^3 by positivity),
    mul_le_mul_of_nonneg_left hl hp.le,sq_sqrt h.le]

theorem cost_halasz {C x : ℝ} (hC : 0 < C) (hUC : 7*C ≤ U) (hu : 2 ≤ U)
    (hx : U^6 ≤ x) :
    C * ((4*log U + 1)*exp (-(4*log U)) + log x / x) ≤ 1/U^2 := by
  have hu₀ : 0 < U := by linarith
  have h : exp (-(4*log U)) = 1/U^4 := by
    rw [exp_neg,← show exp (log U)^4 = U^4 from by rw [exp_log hu₀],← exp_nat_mul]
    norm_num
  have h₁ : (4*log U + 1)*exp (-(4*log U)) ≤ 5/U^3 := by
    rw [h]
    field_simp
    linarith [log_le_self hu₀.le]
  calc
    _ ≤ C * (5/U^3 + 2/U^3) := mul_le_mul_of_nonneg_left (add_le_add h₁ (log_ratio_small hu₀ hx)) hC.le
    _ ≤ _ := by rw [← add_div]; field_simp; linarith

theorem large_smooth_inverse : ∀ᶠ U : ℝ in atTop, ∀ v : ℕ, U^6 ≤ log v →
    ∀ a, CompleteDisk a → (v:ℝ)/U^2 < ‖∑ n ∈ Ioc 0 v, a n‖ →
    ∃ t : ℝ, |t| ≤ (log v)^8 ∧ distSq a (arch t) v < 4 * log U := by
  obtain ⟨C,v₀,hC,h⟩ := complete_halasz
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (7*C),
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).eventually_ge_atTop v₀]
    with U hu hg ht
  intro v hv a ha hl
  have hf : v₀ ≤ v := (ht.trans hv).trans (log_le_self (Nat.cast_nonneg _))
  by_contra! hn
  have he := h v hf a ha (4*log U) (by have := log_nonneg (show 1 ≤ U by linarith); positivity) hn
  apply hl.not_ge
  exact he.trans (by
    convert mul_le_mul_of_nonneg_left (cost_halasz hC hg hu hv) (Nat.cast_nonneg (α:=ℝ) v) using 1 <;> ring)

theorem inverse_window (hu : 2 ≤ U) (hs : U^8 ≤ log y) :
    2*U ≤ log y ∧ U^6 ≤ log y / U - 1 := by
  have hU : 0 < U := by linarith
  have h₁ : 1 ≤ U := by linarith
  have h₂ : 1 ≤ U^6 := one_le_pow₀ h₁
  have he : U^6 + 1 ≤ U^7 := by rw [pow_succ]; nlinarith
  have hg : U^7 ≤ log y / U := (le_div_iff₀ hU).mpr (by simpa [pow_succ] using hs)
  constructor
  · exact (le_div_iff₀ hU).mp (show 2 ≤ log y / U by linarith)
  linarith

theorem single_inverse : ∀ᶠ U : ℝ in atTop, ∀ (y : ℝ) (N : ℕ), 1 ≤ y → U^8 ≤ log y →
    0 < N → log y / U ≤ log N → ∀ f B : ℕ → ℂ, CompleteDisk f →
    (∀ n, 0 < n → ‖B n‖ ≤ 1) → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℝ),
    264 / U * N < ‖∑ n ∈ Ioc 0 N, marked y f B n * twist χ s n‖ →
    ∃ t : ℝ, |t| ≤ (log N)^8 ∧
      distSq f (twist (χ.ringHomComp (starRingEnd ℂ)) (t-s)) y ≤ 7*log U := by
  obtain ⟨C,_,hc⟩ := truncate_cost
  filter_upwards [large_smooth_inverse,eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop C]
    with U he hu hC
  intro y N hy hs hN hL f B hf hB q χ s h
  obtain ⟨h₁,h₂⟩ := inverse_window hu hs
  obtain ⟨v,hv,hvN,hv₁,hv₂⟩ := central_smooth hN hy hu (by linarith) hL
    hf.2.1 hB (twist_disk χ s) h
  have hg : (v:ℝ)/U^2 < ‖∑ n ∈ Ioc 0 v, truncateAt y f n * twist χ s n‖ := by
    rw [sum_truncate]
    exact hv₂
  obtain ⟨t,ht,hd⟩ := he v (h₂.trans hv₁) _ ((complete_truncate y hf).mul (twist_disk χ s)) hg
  refine ⟨t,ht.trans (pow_le_pow_left₀ (log_nonneg (by exact_mod_cast hv))
    (log_le_log (Nat.cast_pos.mpr hv) (Nat.cast_le.mpr hvN)) 8),?_⟩
  exact (hc U y hu hy h₁ v hv₁ f hf q χ s t).trans (by linarith)

end
end AffineElliott
end

-- AffineElliott.Separation
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH Chowla.PrimeTwist

variable {A γ : ℝ}

theorem loglog_little (hγ : 0 < γ) (C : ℝ) :
    ∀ᶠ r : ℝ in atTop, log r + C < γ*r := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).def
    (show 0 < γ/2 by positivity)
  filter_upwards [h,eventually_gt_atTop (2*C/γ),eventually_ge_atTop 0] with r h₁ h₂ h₃
  change ‖log r‖ ≤ γ/2 * ‖r ^ (1:ℝ)‖ at h₁
  rw [rpow_one,norm_of_nonneg h₃] at h₁
  linarith [(div_lt_iff₀ hγ).mp h₂,Real.le_norm_self (log r)]

theorem loglog_grows : Tendsto (fun x => log (log x)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_log_atTop

theorem log_power_grows (hγ : 0 < γ) : Tendsto (fun x => (log x)^γ) atTop atTop :=
  (tendsto_rpow_atTop hγ).comp tendsto_log_atTop

theorem high_supply (hγ : 0 < γ) (hA : 0 < A) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^γ) ≤ y →
    γ/2 * log (log X) + 3 < ∑ p ∈ highPrimes ((log X)^A) y, 1/(p:ℝ) := by
  obtain ⟨C,hC,h⟩ := high_mass
  filter_upwards [(log_power_grows hA).eventually_ge_atTop 2,
    loglog_grows.eventually (loglog_little (show 0 < γ/2 by positivity) (log A + C + 3)),
    loglog_grows.eventually_gt_atTop 0,tendsto_log_atTop.eventually_gt_atTop 0] with X hp he hr hx
  intro y hy
  have hl := log_le_log (exp_pos _) hy
  rw [log_exp] at hl
  have hl' := log_le_log (rpow_pos_of_pos hx _) hl
  rw [log_rpow hx] at hl'
  have e : log (log ((log X)^A)) = log A + log (log (log X)) := by
    rw [log_rpow hx,log_mul hA.ne' (by exact ne_of_gt hr)]
  have hP : (log X)^A ≤ y := by
    have h₁ : log (log ((log X)^A)) ≤ log (log y) := by linarith [mul_pos hγ hr]
    exact (log_le_log_iff (by linarith : 0 < (log X)^A) ((exp_pos _).trans_le hy)).mp
      ((log_le_log_iff (log_pos (by linarith)) ((rpow_pos_of_pos hx _).trans_le hl)).mp h₁)
  exact lt_of_lt_of_le (by linarith) (h _ _ hp hP)

theorem logarithm_box (hA : 1 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ q b : ℕ, (q:ℝ) ≤ (log X)^A → (b:ℝ) ≤ (log X)^A →
    (↑(q*b):ℝ) ≤ X^(A+A) ∧ (↑(q*b):ℝ) < (log X)^(2*A+44) := by
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1,eventually_gt_atTop 1] with X h hx
  intro q b hq hb
  have hp : 0 < X := by linarith
  have hn : 0 ≤ log X := by linarith
  have hk : (↑(q*b):ℝ) ≤ (log X)^(A+A) := by
    rw [Nat.cast_mul,rpow_add (by linarith : 0 < log X)]
    gcongr
  exact ⟨hk.trans (rpow_le_rpow hn (log_le_self hp.le) (by linarith)),
    hk.trans_lt (rpow_lt_rpow_of_exponent_lt h (by linarith))⟩

theorem difference_box {X s t : ℝ} (hX : 2 ≤ X) (hA : 1 ≤ A)
    (hs : |s| ≤ X^A) (ht : |t| ≤ X^A) : |s-t| ≤ X^(A+A) := by
  have hx : 0 < X := by linarith
  have he : 2 ≤ X^A := hX.trans (self_le_rpow_of_one_le (by linarith) hA)
  rw [rpow_add hx]
  exact (abs_sub _ _).trans (by nlinarith)

theorem separate_twists (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 1 ≤ A) (hγ : 0 < γ) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^γ) ≤ y → y ≤ X →
    ∀ f g : ℕ → ℂ, CompleteDisk f → CompleteDisk g → (∀ p ∈ primes y, f p = g p) →
    ∀ (q b : ℕ) [NeZero q] [NeZero b], (q:ℝ) ≤ (log X)^A → (b:ℝ) ≤ (log X)^A →
    ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ b) (s t : ℝ),
    |s| ≤ X^A → |t| ≤ X^A →
    distSq f (twist χ s) y + distSq g (twist ψ t) y ≤ γ/16 * log (log X) →
    Aligned χ ψ ∧ |s-t| < 400 := by
  let E := 2*A+44
  have he : 44 ≤ E := by unfold E; linarith
  filter_upwards [eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop 1,
    high_supply hγ (show 0 < E by linarith),logarithm_box hA,
    dyadic_small hGRH (show 0 ≤ A+A by linarith)] with X hx hl h high hdyad
  intro y hy hyX f g hf hg hag q b hq hb h₁ h₂ χ ψ s t hs ht hd
  by_contra! hbad
  have hor : quotientChar χ ψ ≠ 1 ∨ 400 ≤ |s-t| := by
    by_cases hχ : quotientChar χ ψ = 1
    · exact Or.inr (hbad (quotient_principal.mp hχ))
    exact Or.inl hχ
  obtain ⟨hm,hP⟩ := high q b h₁ h₂
  let P := (log X)^E
  have hy₀ := ((exp_pos _).trans_le hy).le
  have hc : 1 ≤ P := one_le_rpow hl (by linarith)
  have hu : (log X)^44 ≤ P := by
    rw [← rpow_natCast]
    norm_num only [Nat.cast_ofNat]
    exact rpow_le_rpow_of_exponent_le hl he
  have rep := high_repel hc hy₀ (twist_disk χ s) (twist_disk ψ t) (by
    intro D hd hD
    have hd' : D ≤ X := by linarith
    have hw := hdyad D (hu.trans hd) hd' (q*b) hm (quotientChar χ ψ) (s-t)
      (difference_box hx hA hs ht) hor
    refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) (sum_congr rfl ?_))) hw
    intro p hp
    obtain ⟨l,_,pr⟩ := mem_dyadicPrimes.mp hp
    have e : (q*b:ℕ) < p := by exact_mod_cast (hP.trans_le (hd.trans l))
    exact (twist_quotient χ ψ s t pr.pos (Nat.coprime_of_lt_prime (NeZero.ne _) e pr)).symm)
  have hv := high_difference (P:=P) hy₀ hf hg hag χ ψ s t
  have hm' := h y hy
  change γ/2 * log (log X) + 3 < ∑ p ∈ highPrimes P y, 1/(p:ℝ) at hm'
  linarith

end
end AffineElliott
end

-- AffineElliott.PrimitiveFit
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open DirichletCharacter
variable {q : ℕ} {A ε : ℝ} {f : ℕ → ℂ}

theorem prefix_mertens : ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    |(∑ p ∈ primes y, 1/(p:ℝ)) - log (log y)| ≤ C := by
  obtain ⟨C,h⟩ := OAI.TwoPointCorrelations.primeReciprocalInput
  exact ⟨C,fun y hy => by rw [primes_sieve]; exact h y hy⟩

theorem low_cost (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∑ p ∈ primes ((log X)^A), 1/(p:ℝ) ≤ ε*log (log X) := by
  obtain ⟨C,h⟩ := prefix_mertens
  filter_upwards [(log_power_grows hA).eventually_ge_atTop 2,loglog_grows.eventually_gt_atTop 0,
    loglog_grows.eventually (loglog_little hε (log A + C)),
    tendsto_log_atTop.eventually_gt_atTop 0] with X hx hr he hl
  have hv := (abs_le.mp (h _ hx)).2
  rw [log_rpow hl,log_mul hA.ne' hr.ne'] at hv
  linarith

theorem distance_edited {y Y : ℝ} (hY : 0 ≤ Y) (hf : CompleteDisk f)
    {g h : ℕ → ℂ} (hg : CompleteDisk g) (hh : CompleteDisk h)
    (he : ∀ p : ℕ, p.Prime → Y < p → g p = h p) :
    distSq f h y ≤ distSq f g y + 2 * ∑ p ∈ primes Y, 1/(p:ℝ) := by
  let T := (primes y).filter fun p : ℕ => (p:ℝ) ≤ Y
  have hs : T ⊆ primes Y := fun p hp =>
    (primes_mem hY).mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
  have hv := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ)) hs
    (fun p _ _ => by positivity)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hv
    (show (0:ℝ) ≤ 2 by norm_num)) _)
  unfold T
  rw [distSq,distSq,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have pr := (mem_filter.mp hp).2
  split
  · refine le_add_of_nonneg_of_le (charge_nonneg hf hg pr) ?_
    rw [← mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h₁ := Complex.abs_re_le_norm (f p * conj (h p))
    rw [norm_mul,Complex.norm_conj] at h₁
    have h₂ := h₁.trans ((mul_le_of_le_one_right (norm_nonneg _)
      (hh.2.1 p pr.pos)).trans (hf.2.1 p pr.pos))
    linarith [(abs_le.mp h₂).1]
  · rename_i l
    rw [he p pr (lt_of_not_ge l),mul_zero,add_zero]

theorem replace_primitive (hf : CompleteDisk f) [NeZero q] (χ : DirichletCharacter ℂ q)
    {Y : ℝ} (hq : (q:ℝ) ≤ Y) (t y : ℝ) :
    distSq f (twist χ.primitiveCharacter t) y ≤
      distSq f (twist χ t) y + 2 * ∑ p ∈ primes Y, 1/(p:ℝ) := by
  refine distance_edited ((Nat.cast_nonneg _).trans hq) hf (twist_disk _ _) (twist_disk _ _) ?_
  intro p hp h
  have e : q < p := by exact_mod_cast hq.trans_lt h
  rw [twist,twist,primitive_value χ (Nat.coprime_of_lt_prime (NeZero.ne q) e hp)]

def HasFit (f : ℕ → ℂ) (X y A ε : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ (log X)^A ∧ ∃ χ : DirichletCharacter ℂ q,
    χ.IsPrimitive ∧ ∃ t : ℝ, |t| ≤ X^A ∧ distSq f (twist χ t) y ≤ ε * log (log X)

theorem primitive_fit {y X t : ℝ} (hf : CompleteDisk f) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : (q:ℝ) ≤ (log X)^A) (ht : |t| ≤ X^A)
    (hd : distSq f (twist χ t) y + 2 * ∑ p ∈ primes ((log X)^A), 1/(p:ℝ) ≤ ε * log (log X)) :
    HasFit f X y A ε :=
  ⟨χ.conductor,Nat.pos_of_ne_zero χ.conductor_ne_zero,
    (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)).trans hq,
    χ.primitiveCharacter,χ.primitiveCharacter_isPrimitive,t,ht,
    (replace_primitive hf χ hq t y).trans hd⟩

end
end AffineElliott
end

-- AffineElliott.FitMass
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {q p : ℕ} {χ : DirichletCharacter ℂ q} {f g : ℕ → ℂ} {X y t κ : ℝ}

def ratio (f g : ℕ → ℂ) (n : ℕ) : ℂ := f n * conj (g n)

theorem ratio_phase (hf : Phase f) (hg : Phase g) : Phase (ratio f g) := hf.mul hg.bar

theorem ratio_mul (f : ℕ → ℂ) (hg : Phase g) {n : ℕ} (hn : 0 < n) :
    g n * ratio f g n = f n := by
  rw [ratio,mul_left_comm,hg.cancel hn,mul_one]

theorem unit_diff {w : ℂ} (h : ‖w‖ = 1) : ‖w-1‖^2 = 2*(1-w.re) := by
  have e := Complex.sq_norm w
  rw [h,Complex.normSq_apply] at e
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im]
  linarith

theorem ratio_charge [NeZero q] (hf : Phase f) (χ : DirichletCharacter ℂ q)
    (t : ℝ) (hp : 0 < p) :
    ‖ratio f (fullTwist χ t) p - 1‖^2 ≤ 4*(1 - (f p * conj (twist χ t p)).re) := by
  have h := (ratio_phase hf (fullTwist_phase χ t)).2 _ hp
  by_cases e : p.Coprime q
  · have he := unit_diff h
    unfold ratio at he
    rw [fullTwist_unit _ _ hp e] at he
    unfold ratio
    rw [fullTwist_unit _ _ hp e]
    linarith [sq_nonneg ‖f p * conj (twist χ t p) - 1‖]
  have hz := χ.map_nonunit (mt (ZMod.isUnit_iff_coprime p q).mp e)
  have hu := norm_sub_le (ratio f (fullTwist χ t) p) 1
  rw [h,norm_one] at hu
  simp only [twist,hz,zero_mul,map_zero,mul_zero,Complex.zero_re,sub_zero,mul_one]
  nlinarith [norm_nonneg (ratio f (fullTwist χ t) p - 1)]

theorem fit_exponent [NeZero q] (hf : Phase f) (hκ : 0 < κ)
    (hs : ∀ p : ℕ, p.Prime → g p = 1 ∨ g p = ratio f (fullTwist χ t) p)
    (hM : ∑ p ∈ primes y, 1/(p:ℝ) ≤ 2*log (log X))
    (hd : distSq f (twist χ t) y ≤ κ^2 * log (log X)) :
    ∑ p ∈ primes y, 2*‖g p - 1‖/p ≤ 6*κ*log (log X) := by
  apply le_of_mul_le_mul_left _ hκ
  calc
    _ ≤ κ^2 * (∑ p ∈ primes y, 1/(p:ℝ)) + 4*distSq f (twist χ t) y := by
      rw [distSq,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun p hp => ?_
      have pr := (mem_filter.mp hp).2
      have hu := ratio_charge hf χ t pr.pos
      have hl : ‖g p-1‖^2 ≤ ‖ratio f (fullTwist χ t) p - 1‖^2 := by
        rcases hs p pr with he|he
        · rw [he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
          positivity
        rw [he]
      rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith only [hu,hl,sq_nonneg (κ-‖g p-1‖)]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hM (sq_nonneg κ),hd]

theorem mertens_twice :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, y ≤ X → ∑ p ∈ primes y, 1/(p:ℝ) ≤ 2*log (log X) := by
  obtain ⟨C,h⟩ := prefix_mertens
  filter_upwards [eventually_ge_atTop 2,loglog_grows.eventually_ge_atTop C] with X hx hl
  intro y hy
  refine (sum_le_sum_of_subset_of_nonneg (primes_mono hy) (fun _ _ _ => by positivity)).trans ?_
  linarith [(abs_le.mp (h X hx)).2]

theorem fit_mass [NeZero q] (hf : Phase f) (hg : Phase g) (hκ : 0 < κ)
    (hs : ∀ p : ℕ, p.Prime → g p = 1 ∨ g p = ratio f (fullTwist χ t) p)
    (hz : ∀ p : ℕ, p.Prime → y < p → g p = 1)
    (hM : ∑ p ∈ primes y, 1/(p:ℝ) ≤ 2*log (log X))
    (hd : distSq f (twist χ t) y ≤ κ^2 * log (log X))
    {V : ℝ} (hv : exp (6*κ*log (log X)) ≤ V) : MassBound g V := by
  intro N
  exact (diff_mass hg hz N).trans ((exp_le_exp.mpr (fit_exponent hf hκ hs hM hd)).trans hv)

end
end AffineElliott
end

-- AffineElliott.Windows
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {α c A : ℝ}

theorem loglog_power (n : ℕ) (hα : 0 < α) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ X : ℝ in atTop, B*(log (log X))^n ≤ (log X)^α := by
  have h := (isLittleO_log_rpow_rpow_atTop (n:ℝ) hα).def (inv_pos.mpr hB)
  filter_upwards [tendsto_log_atTop.eventually h,tendsto_log_atTop.eventually_gt_atTop 0]
    with X he h
  change ‖log (log X) ^ (n : ℝ)‖ ≤ B⁻¹*‖(log X)^α‖ at he
  rw [rpow_natCast,norm_of_nonneg (rpow_nonneg h.le _),← div_eq_inv_mul] at he
  exact (mul_comm _ _).le.trans ((le_div_iff₀ hB).mp ((Real.le_norm_self _).trans he))

theorem log_floor_lower {u : ℝ} (hu : 1 ≤ u) :
    0 < ⌊u⌋₊ ∧ log u - 1 ≤ log ⌊u⌋₊ := by
  have e : 0 < ⌊u⌋₊ := Nat.floor_pos.mpr hu
  have g : (1:ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast e
  have h := log_le_log (zero_lt_one.trans_le hu) (show u ≤ 2*⌊u⌋₊ by linarith [Nat.lt_floor_add_one u])
  rw [log_mul (by norm_num) (by positivity)] at h
  exact ⟨e,by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]⟩

theorem wide_endpoints (hA : 1 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, 0 < u → |log u-log X| ≤ A*(log (log X))^2 →
      0 < ⌊u⌋₊ ∧ log X/2 ≤ log ⌊u⌋₊ ∧ log ⌊u⌋₊ ≤ 2*log X := by
  filter_upwards [loglog_power 2 (show (0:ℝ) < 1 by norm_num) (4*A) (by linarith),
    tendsto_log_atTop.eventually_ge_atTop 4] with X h hx
  rw [rpow_one] at h
  intro u hu hux
  rw [abs_le] at hux
  have hg := (log_nonneg_iff hu).mp (by linarith)
  have he := log_floor_lower hg
  exact ⟨he.1,by linarith [he.2],(log_le_log (Nat.cast_pos.mpr he.1)
    (Nat.floor_le hu.le)).trans (by linarith)⟩

theorem endpoint_growth :
    ∀ᶠ X : ℝ in atTop, (2*log X)^8 ≤ X := by
  have h := (isLittleO_log_rpow_rpow_atTop 8 (by norm_num : (0:ℝ) < 1)).def
    (show (0:ℝ) < (2^8)⁻¹ by positivity)
  filter_upwards [h,eventually_gt_atTop 1] with X hh hx
  change ‖log X ^ (8:ℝ)‖ ≤ (2^8:ℝ)⁻¹ * ‖X ^ (1:ℝ)‖ at hh
  rw [rpow_one,norm_of_nonneg (zero_le_one.trans hx.le),← div_eq_inv_mul,
    show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,rpow_natCast] at hh
  rw [mul_pow,mul_comm]
  exact (le_div_iff₀ (by positivity : (0:ℝ) < 2^8)).mp ((Real.le_norm_self _).trans hh)

theorem twist_witness (hA : 1 ≤ A) (hc : 0 < c) (hα : 8*c ≤ α) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^α) ≤ y → y ≤ X →
    ∀ f B : ℕ → ℂ, CompleteDisk f → (∀ n, 0 < n → ‖B n‖ ≤ 1) →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s u : ℝ),
    0 < u → |log u-log X| ≤ A*(log (log X))^2 →
    264*u/(log X)^c < ‖∑ n ∈ Ioc 0 ⌊u⌋₊, marked y f B n * twist χ s n‖ →
    ∃ t : ℝ, |t| ≤ (2*log X)^8 ∧
      distSq f (twist (χ.ringHomComp (starRingEnd ℂ)) (t-s)) y ≤ 7*c*log (log X) := by
  filter_upwards [wide_endpoints hA,(log_power_grows hc).eventually single_inverse,
    (log_power_grows hc).eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop 1]
    with X he hi hU hL
  intro y hy hyX f B hf hB q χ s u hu hus hl
  obtain ⟨hN,hℓ,hr⟩ := he u hu hus
  have hxp := zero_lt_one.trans_le hL
  have hy₁ : 1 ≤ y := (one_le_exp_iff.mpr (rpow_nonneg hxp.le _)).trans hy
  have hh : ((log X)^c)^8 ≤ log y := by
    have hw := log_le_log (exp_pos _) hy
    rw [log_exp] at hw
    rw [← rpow_mul_natCast hxp.le]
    exact (rpow_le_rpow_of_exponent_le hL (by norm_num; linarith)).trans hw
  have hg : log y / (log X)^c ≤ log ⌊u⌋₊ :=
    (div_le_div₀ hxp.le (log_le_log (zero_lt_one.trans_le hy₁) hyX) (by norm_num : (0:ℝ) < 2) hU).trans hℓ
  have ht : 264/(log X)^c * ⌊u⌋₊ < ‖∑ n ∈ Ioc 0 ⌊u⌋₊, marked y f B n * twist χ s n‖ := by
    rw [div_mul_eq_mul_div]
    exact lt_of_le_of_lt (by gcongr; exact Nat.floor_le hu.le) hl
  obtain ⟨t,ht',hd⟩ := hi y _ hy₁ hh hN hg f B hf hB q χ s ht
  rw [log_rpow hxp] at hd
  exact ⟨t,ht'.trans (pow_le_pow_left₀ (log_nonneg (by exact_mod_cast hN)) hr 8),by linarith⟩

theorem missing_estimate (hA : 1 ≤ A) (hc : 0 < c) (hα : 8*c ≤ α) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^α) ≤ y → y ≤ X →
    ∀ f B : ℕ → ℂ, CompleteDisk f → (∀ n, 0 < n → ‖B n‖ ≤ 1) →
    ¬HasFit f X y (A+A) (9*c) →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ (log X)^A → ∀ χ : DirichletCharacter ℂ q,
    ∀ s : ℝ, |s| ≤ X^A → ∀ u : ℝ, 0 < u → |log u-log X| ≤ A*(log (log X))^2 →
    ‖∑ n ∈ Ioc 0 ⌊u⌋₊, marked y f B n * twist χ s n‖ ≤ 264*u/(log X)^c := by
  filter_upwards [twist_witness hA hc hα,low_cost (show 0 < A+A by linarith) hc,
    endpoint_growth,eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop 1]
    with X hw hh he hx hl
  intro y hy hyX f B hf hB hm q hq hq' χ s hs u hu hus
  by_contra! h
  obtain ⟨t,ht,hd⟩ := hw y hy hyX f B hf hB q χ s u hu hus h
  have ht' : |t| ≤ X^A := (ht.trans he).trans (self_le_rpow_of_one_le (by linarith) hA)
  exact hm (primitive_fit hf (χ.ringHomComp (starRingEnd ℂ))
    (hq'.trans (rpow_le_rpow_of_exponent_le hl (by linarith : A ≤ A+A)))
    (difference_box hx hA ht' hs) (by linarith))

end
end AffineElliott
end
