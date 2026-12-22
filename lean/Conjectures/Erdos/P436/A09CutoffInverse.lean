import Mathlib
import Conjectures.Erdos.P436.A07PeriodicError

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

-- AffineElliott.CutoffInverse
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {y U δ : ℝ} {v : ℕ} {f w : ℕ → ℂ}

theorem smooth_height (hv : 0 < v) (hy : 1 ≤ y) (hl : 1 ≤ log y) (hu : 0 < U)
    (hf : CompleteDisk f) (hw : CompleteDisk w)
    (h : (v:ℝ)/U^2 < ‖∑ n ∈ smallParts y v, f n*w n‖) :
    log v < 6*U^2 * log y := by
  by_contra! he
  have h₁ := long_tail (T:={1}) hv hy hl (by positivity : 0 < 6*U^2) (by
    intro d hd
    obtain rfl := mem_singleton.mp hd
    exact ⟨mem_large.mpr ⟨⟨one_pos,hv⟩,smooth_one y⟩,by simpa⟩)
  rw [sum_singleton,Nat.div_one] at h₁
  apply h.not_ge
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ 1 ?_).trans
  · rw [nsmul_eq_mul,mul_one]
    exact h₁.trans_eq (by field_simp)
  intro n hn
  have h₀ := (mem_small.mp hn).1.1
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hw.2.1 n h₀)).trans (hf.2.1 n h₀)

theorem cutoff_inverse : ∀ᶠ U : ℝ in atTop, ∀ (y : ℝ) (N : ℕ), 1 ≤ y → U^8 ≤ log y →
    0 < N → log y / U ≤ log N → ∀ f B : ℕ → ℂ, CompleteDisk f →
    (∀ n, 0 < n → ‖B n‖ ≤ 1) → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℝ),
    264 / U * N < ‖∑ n ∈ Ioc 0 N, marked y f B n * twist χ s n‖ →
    ∃ t : ℝ, |t| ≤ (6*U^2*log y)^8 ∧
      distSq f (twist (χ.ringHomComp (starRingEnd ℂ)) (t-s)) y ≤ 7*log U := by
  obtain ⟨C,_,hc⟩ := truncate_cost
  filter_upwards [large_smooth_inverse,eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop C]
    with U he hu hC
  intro y N hy hs hN hL f B hf hB q χ s h
  obtain ⟨h₁,h₂⟩ := inverse_window hu hs
  obtain ⟨v,hv,_,hv₁,hv₂⟩ := central_smooth hN hy hu (by linarith) hL
    hf.2.1 hB (twist_disk χ s) h
  have hh := smooth_height hv hy (by linarith) (by linarith) hf (twist_disk χ s) hv₂
  have hg : (v:ℝ)/U^2 < ‖∑ n ∈ Ioc 0 v, truncateAt y f n * twist χ s n‖ := by
    rw [sum_truncate]
    exact hv₂
  obtain ⟨t,ht,hd⟩ := he v (h₂.trans hv₁) _ ((complete_truncate y hf).mul (twist_disk χ s)) hg
  exact ⟨t,ht.trans (pow_le_pow_left₀ (log_nonneg (by exact_mod_cast hv)) hh.le _),
    (hc U y hu hy h₁ v hv₁ f hf q χ s t).trans (by linarith)⟩

theorem cutoff_polylog (U : ℝ) : ∀ᶠ y : ℝ in atTop, (6*U^2*log y)^8 ≤ y := by
  have h := (isLittleO_log_rpow_rpow_atTop 8 (by norm_num : (0:ℝ) < 1)).def
    (by positivity : 0 < 1/((6*U^2)^8+1))
  filter_upwards [h,eventually_ge_atTop 0,tendsto_log_atTop.eventually_ge_atTop 0] with y he hy hl
  change ‖log y ^ (8:ℝ)‖ ≤ 1/((6*U^2)^8+1) * ‖y^(1:ℝ)‖ at he
  rw [rpow_one,norm_of_nonneg hy,show (8:ℝ) = ↑(8:ℕ) by norm_num,rpow_natCast,
    norm_of_nonneg (by positivity),one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at he
  rw [mul_pow]
  linarith [show 0 ≤ log y ^ 8 by positivity]

end
end AffineElliott
end

-- AffineElliott.CharExpansion
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ArithmeticFunction (moebius)
variable {q n d : ℕ} {f : ℕ → ℂ} {z : ℝ}

def charFun (χ : DirichletCharacter ℂ q) := arithmetic fun n => χ n

def charInv (χ : DirichletCharacter ℂ q) :=
  (moebius : ArithmeticFunction ℂ).pmul (charFun χ)

def charCoeff (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) := arithmetic f * charInv χ

theorem conv_at (F G : ArithmeticFunction ℂ) (n : ℕ) :
    (F * G) n = ∑ d ∈ n.divisors, F d * G (n/d) :=
  ArithmeticFunction.mul_apply.trans (Nat.sum_divisorsAntidiagonal (fun x y => F x * G y))

theorem div_pos_mem (hd : d ∈ n.divisors) : 0 < n/d :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    (Nat.mem_divisors.mp hd).1) (Nat.pos_of_mem_divisors hd)

theorem charFun_pos (χ : DirichletCharacter ℂ q) (hn : 0 < n) : charFun χ n = χ n :=
  arithmetic_pos _ hn

theorem charFun_mult (χ : DirichletCharacter ℂ q) : (charFun χ).IsMultiplicative :=
  arithmetic_mult (CompleteDisk.disk
    ⟨by simp, fun _ _ => χ.norm_le_one _,fun _ _ _ _ => by simp⟩)

theorem charCoeff_mult (χ : DirichletCharacter ℂ q) (hf : MultiplicativeDisk f) :
    (charCoeff χ f).IsMultiplicative :=
  (arithmetic_mult hf).mul (ArithmeticFunction.isMultiplicative_moebius.intCast.pmul
    (charFun_mult χ))

theorem charInv_mul (χ : DirichletCharacter ℂ q) : charInv χ * charFun χ = 1 := by
  ext n
  rw [conv_at]
  have e : (∑ d ∈ n.divisors, charInv χ d * charFun χ (n/d)) =
      (∑ d ∈ n.divisors, muC d) * χ n := by
    rw [sum_mul]
    refine sum_congr rfl fun d hd => ?_
    rw [charInv,ArithmeticFunction.pmul_apply,ArithmeticFunction.intCoe_apply,
      charFun_pos _ (Nat.pos_of_mem_divisors hd),charFun_pos _ (div_pos_mem hd),
      mul_assoc,← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    rfl
  rw [e,mu_sum,ArithmeticFunction.one_apply]
  split <;> simp_all

theorem char_expand (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, charCoeff χ f d * χ (n/d : ℕ) = f n := by
  have he : charCoeff χ f * charFun χ = arithmetic f := by
    rw [charCoeff,mul_assoc,charInv_mul,mul_one]
  rw [← arithmetic_pos f hn,← he,conv_at]
  exact sum_congr rfl fun _ hd => by rw [charFun_pos _ (div_pos_mem hd)]

def MatchesAbove (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) (z : ℝ) :=
  MultiplicativeDisk f ∧ ∀ p : ℕ, p.Prime → z < p → ∀ a : ℕ, f (p^a) = χ (p^a : ℕ)

theorem coeff_smooth {χ : DirichletCharacter ℂ q} (hf : MatchesAbove χ f z)
    (hn : 0 < n) (h : charCoeff χ f n ≠ 0) : smooth z n = n := by
  refine smooth_of_support hn fun p hp => ?_
  by_contra! hg
  have pr := (Nat.mem_primeFactors.mp hp).1
  have he : charCoeff χ f (p ^ n.factorization p) = 0 := by
    have hu : charCoeff χ f (p ^ n.factorization p) =
        (charFun χ * charInv χ) (p ^ n.factorization p) := by
      rw [charCoeff,conv_at,conv_at]
      refine sum_congr rfl fun d hd => ?_
      rw [arithmetic_pos _ (Nat.pos_of_mem_divisors hd), charFun_pos _ (Nat.pos_of_mem_divisors hd)]
      obtain ⟨a,_,rfl⟩ := (Nat.dvd_prime_pow pr).mp (Nat.mem_divisors.mp hd).1
      rw [hf.2 p pr hg]
    rw [hu,mul_comm,charInv_mul,ArithmeticFunction.one_apply,ite_eq_right
      (one_lt_pow₀ pr.one_lt (prime_power_pos hp).ne').ne']
  rw [mult_product (charCoeff_mult χ hf.1) hn] at h
  exact h (prod_eq_zero hp he)

def divisorCount (n : ℕ) : ℝ := n.divisors.card

theorem coeff_norm (χ : DirichletCharacter ℂ q) (hf : MultiplicativeDisk f) (n : ℕ) :
    ‖charCoeff χ f n‖ ≤ divisorCount n := by
  rw [charCoeff,conv_at]
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ 1 ?_).trans_eq (by simp [divisorCount])
  intro d hd
  rw [arithmetic_pos _ (Nat.pos_of_mem_divisors hd),charInv,ArithmeticFunction.pmul_apply,
    ArithmeticFunction.intCoe_apply,charFun_pos _ (div_pos_mem hd),norm_mul,norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (hf.2.1 _ (Nat.pos_of_mem_divisors hd))).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans (mu_norm _))

end
end AffineElliott
end

-- AffineElliott.CharCut
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {q n d D : ℕ} {χ : DirichletCharacter ℂ q} {f : ℕ → ℂ} {z : ℝ}

def quotientTest (χ : DirichletCharacter ℂ q) (d n : ℕ) :=
  if d ∣ n then χ (n/d : ℕ) else 0

def charCut (χ : DirichletCharacter ℂ q) (D : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  ∑ d ∈ Ioc 0 D, charCoeff χ f d * quotientTest χ d n

theorem quotient_weight (χ : DirichletCharacter ℂ q) (hd : 0 < d) :
    Weight (d*q) (quotientTest χ d) := by
  constructor
  · intro n
    simp [quotientTest,Nat.dvd_add_left (dvd_mul_right d q),Nat.add_mul_div_left n q hd]
  · intro n
    unfold quotientTest
    split
    · exact χ.norm_le_one _
    · simp

theorem divisorCount_ge (hn : 0 < n) : 1 ≤ divisorCount n := by
  have h : 0 < n.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩
  unfold divisorCount
  exact_mod_cast h

theorem divisorCount_mono (hn : 0 < n) (hd : d ∣ n) : divisorCount d ≤ divisorCount n :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hn.ne' hd))

theorem divisorCount_le (n : ℕ) : divisorCount n ≤ n := by
  have hs : n.divisors ⊆ Ioc 0 n :=
    fun _ hd => mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.divisor_le hd⟩
  exact Nat.cast_le.mpr (by simpa using card_le_card hs)

theorem coeff_mass (χ : DirichletCharacter ℂ q) (hf : MultiplicativeDisk f) (D : ℕ) :
    ∑ d ∈ Ioc 0 D, ‖charCoeff χ f d‖ ≤ (D:ℝ)^2 := by
  refine (sum_le_card_nsmul _ _ (D:ℝ) ?_).trans_eq (by simp [nsmul_eq_mul,sq])
  exact fun d hd => (coeff_norm χ hf d).trans
    ((divisorCount_le d).trans (Nat.cast_le.mpr (mem_Ioc.mp hd).2))

theorem supported_divisor (hf : MatchesAbove χ f z) (hn : 0 < n) (hd : d ∣ n)
    (he : charCoeff χ f d ≠ 0) : d ∣ smooth z n := by
  have hp := Nat.pos_of_dvd_of_pos hd hn
  have h := smooth_mul z hp (Nat.div_pos (Nat.le_of_dvd hn hd) hp)
  rw [Nat.mul_div_cancel' hd,coeff_smooth hf hp he] at h
  exact ⟨_,h⟩

theorem charCut_divisors (hf : MatchesAbove χ f z) (hn : 0 < n) (D : ℕ) :
    charCut χ D f n =
      ∑ d ∈ (smooth z n).divisors with d ≤ D, charCoeff χ f d * χ (n/d : ℕ) := by
  have hs : ((smooth z n).divisors.filter (· ≤ D)) ⊆ Ioc 0 D := fun d hd =>
    mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩
  rw [charCut,← sum_subset hs]
  · refine sum_congr rfl fun d hd => ?_
    rw [quotientTest,ite_eq_left
      ((Nat.mem_divisors.mp (mem_filter.mp hd).1).1.trans (smooth_dvd hn z))]
  · intro d hd h
    by_cases he : d ∣ n
    · have hu : charCoeff χ f d = 0 := by
        by_contra h'
        exact h (mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨supported_divisor hf hn he h',(parts_pos z hn).1.ne'⟩,(mem_Ioc.mp hd).2⟩)
      rw [hu,zero_mul]
    simp [quotientTest,he]

theorem charCut_exact (hf : MatchesAbove χ f z) (hn : 0 < n) (h : smooth z n ≤ D) :
    charCut χ D f n = f n := by
  rw [charCut_divisors hf hn,filter_true_of_mem (fun _ hd => (Nat.divisor_le hd).trans h),
    ← char_expand χ f hn]
  refine sum_subset (Nat.divisors_subset_of_dvd hn.ne' (smooth_dvd hn z)) ?_
  intro d hd e
  have hu : charCoeff χ f d = 0 := by
    by_contra he
    exact e (Nat.mem_divisors.mpr ⟨supported_divisor hf hn (Nat.mem_divisors.mp hd).1 he,
      (parts_pos z hn).1.ne'⟩)
  rw [hu,zero_mul]

theorem charCut_norm (hf : MatchesAbove χ f z) (hn : 0 < n) (D : ℕ) :
    ‖charCut χ D f n‖ ≤ divisorCount (smooth z n)^2 := by
  rw [charCut_divisors hf hn]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _).trans
  refine (sum_le_card_nsmul _ _ (divisorCount (smooth z n)) ?_).trans_eq
    (by simp [nsmul_eq_mul,sq,divisorCount])
  intro d hd
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
    ((coeff_norm χ hf.1 d).trans (divisorCount_mono (parts_pos z hn).1 (Nat.mem_divisors.mp hd).1))

end
end AffineElliott
end

-- AffineElliott.RankinWeight
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {n m k p : ℕ} {z r : ℝ}

def smoothMoment (k : ℕ) (r : ℝ) (n : ℕ) := divisorCount n ^ (2*k) * (n:ℝ)^r

def rankinWeight (z : ℝ) (k : ℕ) (r : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if smooth z n = n then smoothMoment k r n / n else 0, by simp⟩

theorem moment_nonneg (k : ℕ) (r : ℝ) (n : ℕ) : 0 ≤ smoothMoment k r n := by
  unfold smoothMoment divisorCount
  positivity

theorem rankin_nonneg (z : ℝ) (k : ℕ) (r : ℝ) (n : ℕ) : 0 ≤ rankinWeight z k r n := by
  simp only [rankinWeight,ArithmeticFunction.coe_mk]
  exact ite_nonneg (div_nonneg (moment_nonneg _ _ _) (Nat.cast_nonneg _)) le_rfl

theorem rankin_mult (z : ℝ) (k : ℕ) (r : ℝ) : (rankinWeight z k r).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [rankinWeight,smooth_one,smoothMoment,divisorCount]
  intro n m hn hm he
  have e := smooth_mul_eq_self (y:=z) (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hm)
  simp only [rankinWeight,ArithmeticFunction.coe_mk,e]
  split_ifs with h h₁ h₂ <;> simp_all only [zero_mul,mul_zero,and_true,
    and_self,not_true_eq_false,and_false,not_false_eq_true]
  rw [smoothMoment,smoothMoment,smoothMoment,divisorCount,he.card_divisors_mul,
    Nat.cast_mul,Nat.cast_mul,mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    mul_pow,mul_mul_mul_comm,div_mul_div_comm]
  rfl

theorem prime_moment (hp : p.Prime) (i k : ℕ) (r : ℝ) :
    smoothMoment k r (p^i) / (↑(p^i):ℝ) =
      ((i:ℝ)+1)^(2*k) * ((p:ℝ)^r / p)^i := by
  rw [smoothMoment,divisorCount,Nat.divisors_prime_pow hp,card_map,card_range,
    Nat.cast_add,Nat.cast_one,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    mul_comm (i:ℝ) r,Real.rpow_mul_natCast (Nat.cast_nonneg _),div_pow,mul_div_assoc]

theorem above_power (hp : p.Prime) (h : z < p) (i k : ℕ) (r : ℝ) :
    rankinWeight z k r (p^(i+1)) = 0 := by
  have he : smooth z (p^(i+1)) ≠ p^(i+1) := by
    rw [ne_eq,pow_succ,smooth_mul_eq_self (pow_pos hp.pos _) hp.pos]
    simp [smooth_prime _ hp,not_le.mpr h,hp.ne_one.symm]
  simp [rankinWeight,he]

def rankinConstant (k : ℕ) : ℝ :=
  4 * ∑' n : ℕ, (n:ℝ)^(2*k) * (3/4:ℝ)^n

theorem rankinConstant_nonneg (k : ℕ) : 0 ≤ rankinConstant k := by
  unfold rankinConstant
  exact mul_nonneg (by norm_num) (tsum_nonneg fun n => by positivity)

theorem prime_tilt (hp : p.Prime) (h : (p:ℝ) ≤ z) (hr : 0 ≤ r) (ht : r * log z ≤ 1/4) :
    (p:ℝ)^r ≤ 3/2 ∧ (p:ℝ)^r / p ≤ 3/4 := by
  have hb : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : (0:ℝ) < p := by linarith
  have e : (p:ℝ)^r ≤ 3/2 := by
    rw [rpow_def_of_pos hpos,mul_comm]
    refine (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (log_le_log hpos h) hr).trans ht)).trans ?_
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  exact ⟨e,(div_le_iff₀ hpos).mpr (by linarith)⟩

theorem rankin_local (k : ℕ) (hr : 0 ≤ r) (ht : r * log z ≤ 1/4)
    (p : ℕ) (hp : p.Prime) (a : ℕ) :
    ∑ i ∈ range (a+1), rankinWeight z k r (p^i) ≤
      exp (if (p:ℝ) ≤ z then rankinConstant k / p else 0) := by
  rw [sum_range_succ',pow_zero,(rankin_mult z k r).map_one]
  split
  case isFalse h => simp [above_power hp (lt_of_not_ge h)]
  rename_i h
  apply le_trans _ (add_one_le_exp _)
  apply add_le_add_left
  let f (i : ℕ) := (i:ℝ)^(2*k) * (3/4:ℝ)^i
  have hs : Summable f := summable_pow_mul_geometric_of_norm_lt_one _
    (by norm_num : ‖(3/4:ℝ)‖ < 1)
  have hu := prime_tilt hp h hr ht
  calc
    _ ≤ ∑ i ∈ range a, 4 * f (i+2) / p := by
      refine sum_le_sum fun i _ => ?_
      change (if _ then _ else _) ≤ _
      split
      · rw [prime_moment hp,pow_succ (_ / _),← mul_div_assoc,← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have hh : 0 ≤ (p:ℝ)^r / p := by positivity
        calc
          _ ≤ (((i+1:ℕ):ℝ)+1)^(2*k) * (3/4:ℝ)^i * (3/2) := by
            rw [← mul_assoc]
            gcongr ?_ * ?_ ^ i * ?_ <;> first | exact hu.1 | exact hu.2
          _ ≤ _ := by
            unfold f
            rw [pow_add]
            push_cast
            rw [show (i:ℝ) + 1 + 1 = i + 2 by ring]
            nlinarith [show 0 ≤ ((i:ℝ)+2)^(2*k)*(3/4:ℝ)^i by positivity]
      · unfold f; positivity
    _ ≤ _ := by
      rw [← sum_div,← mul_sum]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
      rw [← sum_image (show Set.InjOn (·+2 : ℕ → ℕ) _ from fun _ _ _ _ e => Nat.add_right_cancel e)]
      exact hs.sum_le_tsum _ (fun n _ => by unfold f; positivity)

end
end AffineElliott
end

-- AffineElliott.RankinMean
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {z r : ℝ} {n N : ℕ}

theorem rankin_mass (k : ℕ) (hr : 0 ≤ r) (ht : r * log z ≤ 1/4) (hz : 0 ≤ z) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, rankinWeight z k r n ≤
      exp (rankinConstant k * ∑ p ∈ primes z, 1/(p:ℝ)) := by
  let G (p : ℕ) : ℝ := if (p:ℝ) ≤ z then rankinConstant k / p else 0
  have hg (p : ℕ) (_ : p.Prime) : 0 ≤ G p := by
    unfold G
    exact ite_nonneg (div_nonneg (rankinConstant_nonneg k) (Nat.cast_nonneg _)) le_rfl
  apply (prefix_product (rankin_mult z k r) (rankin_nonneg _ _ _) hg (rankin_local k hr ht)
    (Y:=z) (fun p _ h => ite_eq_right (not_le.mpr h)) N).trans_eq
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun p hp => by
    rw [show G p = _ from ite_eq_left ((primes_mem hz).mp hp).2,← mul_div_assoc,mul_one]

theorem rankin_domination (k : ℕ) (z r : ℝ) (hn : n ∈ Ioc 0 N) :
    smoothMoment k r (smooth z n) ≤
      ∑ d ∈ Ioc 0 N, (d:ℝ) * rankinWeight z k r d * (if d ∣ n then 1 else 0) := by
  obtain ⟨hn,hl⟩ := mem_Ioc.mp hn
  have hp := (parts_pos z hn).1
  have he : smooth z n ∈ Ioc 0 N :=
    mem_Ioc.mpr ⟨hp,(Nat.le_of_dvd hn (smooth_dvd hn z)).trans hl⟩
  refine le_trans ?_ (single_le_sum (fun d _ => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (rankin_nonneg z k r d))
    (ite_nonneg (by norm_num : (0:ℝ) ≤ 1) le_rfl)) he)
  rw [ite_eq_left (smooth_dvd hn z),mul_one]
  simp only [rankinWeight,ArithmeticFunction.coe_mk,smooth_smooth z z hn,min_self,ite_true]
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hp).ne']

theorem rankin_mean (k : ℕ) (hr : 0 ≤ r) (ht : r * log z ≤ 1/4) (hz : 0 ≤ z) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, smoothMoment k r (smooth z n) ≤
      N * exp (rankinConstant k * ∑ p ∈ primes z, 1/(p:ℝ)) := by
  apply (sum_le_sum fun n hn => rankin_domination k z r hn).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (rankin_mass k hr ht hz N) (Nat.cast_nonneg _))
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have he := (mem_Ioc.mp hd).1
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (multiples_sum N he)
    (mul_nonneg (Nat.cast_nonneg d) (rankin_nonneg z k r d))).trans_eq
      (by field_simp)

end
end AffineElliott
end

-- AffineElliott.SignedLaw
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open MeasureTheory
open scoped ENNReal

variable {D E : Type} [MeasurableSpace E]

def sampleLaw (s : Finset D) (v : D → E) (z : E) : ProbabilityMeasure E :=
  if h : s.Nonempty then
    ⟨(s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, Measure.dirac (v i), by
      constructor
      rw [smul_apply, sum_apply]
      have hc : (s.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast h.card_pos.ne'
      simp [ENNReal.inv_mul_cancel hc]⟩
  else ⟨Measure.dirac z, inferInstance⟩

theorem sampleLaw_integral [MeasurableSingletonClass E] {s : Finset D} (hs : s.Nonempty)
    (v : D → E) (z : E) (f : E → ℝ) :
    ∫ x, f x ∂(sampleLaw s v z : Measure E) = (∑ i ∈ s, f (v i)) / s.card := by
  unfold sampleLaw
  erw [dite_eq_left hs]
  change (∫ x, f x ∂(s.card:ℝ≥0∞)⁻¹ • ∑ i ∈ s, Measure.dirac (v i)) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp [div_eq_inv_mul]

theorem sampleLaw_event {s : Finset D} (hs : s.Nonempty)
    (v : D → E) (z : E) {U : Set E} (hU : MeasurableSet U) :
    (sampleLaw s v z : Measure E).real U =
      ((s.filter fun i => v i ∈ U).card : ℝ) / s.card := by
  unfold sampleLaw
  erw [dite_eq_left hs]
  rw [measureReal_def]
  change (( (s.card:ℝ≥0∞)⁻¹ • ∑ i ∈ s, Measure.dirac (v i) : Measure E) U).toReal = _
  rw [smul_apply, sum_apply]
  simp only [Measure.dirac_apply' _ hU, smul_eq_mul, Set.indicator_apply, Pi.one_apply,
    ← sum_filter, sum_const, nsmul_eq_mul, mul_one, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]

def signReal (b : Bool) : ℝ := if b then -1 else 1

abbrev SignedProfile := Profile × ℝ

def fairSign : ProbabilityMeasure ℝ := sampleLaw univ signReal 1

def signedPD : ProbabilityMeasure SignedProfile := pdLaw.prod fairSign

def jointPD (k : ℕ) : ProbabilityMeasure (Fin k → SignedProfile) :=
  ProbabilityMeasure.pi (fun _ => signedPD)

def fairTest (A : Probe SignedProfile) (x : Profile) :=
  (∑ b, A.test (x,signReal b)) / 2

theorem fairTest_abs (A : Probe SignedProfile) (x : Profile) : |fairTest A x| ≤ 1 := by
  rw [fairTest, Fintype.sum_bool, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  exact (abs_add_le _ _).trans ((add_le_add (A.abs _) (A.abs _)).trans_eq (by norm_num))

theorem fairTest_lip (A : Probe SignedProfile) : RLip A.K (fairTest A) := by
  have h (x y : Profile) (s : ℝ) :
      |A.test (x,s) - A.test (y,s)| ≤ A.K * dist x y := by
    simpa [Prod.dist_eq, max_eq_left dist_nonneg] using A.lip (x,s) (y,s)
  intro x y
  rw [fairTest, fairTest, ← sub_div, Fintype.sum_bool, Fintype.sum_bool, add_sub_add_comm, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (abs_add_le _ _).trans ((add_le_add (h _ _ _) (h _ _ _)).trans_eq (by ring))

theorem signedPD_integral (A : Probe SignedProfile) :
    ∫ z, A.test z ∂(signedPD : Measure SignedProfile) = pdMean (fairTest A) := by
  have hi := probe_integrable signedPD A.lip.cont A.bounded
  change (∫ z, A.test z ∂(pdLaw : Measure Profile).prod (fairSign : Measure ℝ)) = _
  rw [integral_prod _ hi, pdMean_eq (fairTest_lip A).cont.measurable]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [fairSign]
  rw [sampleLaw_integral univ_nonempty]
  simp [fairTest]

theorem jointPD_integral {k : ℕ} (A : Fin k → Probe SignedProfile) :
    ∫ z, cylinder A z ∂(jointPD k : Measure (Fin k → SignedProfile)) =
      ∏ j, pdMean (fairTest (A j)) := by
  change (∫ z, ∏ j, (A j).test (z j) ∂Measure.pi (fun _ : Fin k =>
    (signedPD : Measure SignedProfile))) = _
  rw [integral_fintype_prod_eq_prod (fun j => (A j).test)]
  exact prod_congr rfl fun j _ => signedPD_integral _

end
end AffineElliott
end

-- AffineElliott.ListTruncation
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {X C : ℝ} {n : ℕ}

def listCut (X : ℝ) := exp (√(log X))

theorem listCut_lower (X : ℝ) : 1 ≤ listCut X := one_le_exp (sqrt_nonneg _)

theorem listCut_upper (hX : 1 < X) (hl : 1 ≤ log X) : listCut X ≤ X := by
  rw [listCut, ← le_log_iff_exp_le (zero_lt_one.trans hX), sqrt_le_iff]
  exact ⟨by linarith,by nlinarith⟩

theorem listCut_tendsto : Tendsto listCut atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_sqrt_atTop.comp tendsto_log_atTop)

def reducedProfile (X : ℝ) (n : ℕ) := primeProfile X (rough (listCut X) n)

theorem drop_total (hX : 1 < X) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, dist (primeProfile X n) (reducedProfile X n) ≤
      4*N / √(log X) := by
  have hx := log_pos hX
  have e (n : ℕ) (hn : n ∈ Ioc 0 N) :
      dist (primeProfile X n) (reducedProfile X n) =
        log (smooth (listCut X) n) / log X :=
    primeProfile_delete hX.le _ (mem_Ioc.mp hn).1
  rw [sum_congr rfl e, ← sum_div]
  apply (div_le_div_of_nonneg_right (smooth_log_total (listCut_lower X) N) hx.le).trans_eq
  rw [listCut, log_exp, div_eq_div_iff hx.ne' (sqrt_pos_of_pos hx).ne', mul_assoc,
    mul_self_sqrt hx.le]

theorem common_total (hX : 1 < X) (hC : 1 ≤ C) :
    ∑ n ∈ Ioc 0 ⌊C*X⌋₊, dist (primeList n) (primeProfile X n) ≤
      C*X*(2+log C) / log X := by
  have hx := log_pos hX
  have hc := log_nonneg hC
  have hc' := zero_lt_one.trans_le hC
  have hx' := zero_lt_one.trans hX
  have h : 1 ≤ C*X := one_le_mul_of_one_le_of_one_le hC hX.le
  have hlo := log_nonneg h
  have hl := Nat.floor_le (zero_le_one.trans h)
  have hs := Erdos970.Mertens.sum_log_ge h
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊C*X⌋₊, (log (C*X) - log n + log C) / log X := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn,hn'⟩ := mem_Ioc.mp hn
      have he := log_le_log (Nat.cast_pos.mpr hn) ((Nat.cast_le.mpr hn').trans hl)
      rcases Nat.eq_or_lt_of_le (show 1 ≤ n from hn) with rfl|hn
      · rw [primeList, primeProfile_one, primeProfile_one, dist_self]
        exact div_nonneg (add_nonneg (sub_nonneg.mpr he) hc) hx.le
      rw [dist_comm, primeList_change hn, show log n/log X - 1 = (log n - log X)/log X by rw [sub_div, div_self hx.ne']]
      rw [abs_div, abs_of_pos hx]
      apply div_le_div_of_nonneg_right _ hx.le
      rw [log_mul hc'.ne' hx'.ne'] at he ⊢
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ ≤ _ := by
      rw [← sum_div, sum_add_distrib, sum_sub_distrib, sum_const, sum_const, Nat.card_Ioc,
        tsub_zero, nsmul_eq_mul, nsmul_eq_mul]
      apply div_le_div_of_nonneg_right _ hx.le
      linarith [mul_le_mul_of_nonneg_right hl hlo, mul_le_mul_of_nonneg_right hl hc]

theorem list_truncation (hX : 1 < X) (hC : 1 ≤ C) (hl : 1 ≤ log X) :
    ∑ n ∈ Ioc 0 ⌊C*X⌋₊, dist (primeList n) (reducedProfile X n) ≤
      C*X*(6+log C) / √(log X) := by
  have hc' := zero_lt_one.trans_le hC
  have hx' := zero_lt_one.trans hX
  have hx := log_pos hX
  have hc := log_nonneg hC
  have h := Nat.floor_le (show 0 ≤ C*X by positivity)
  have hs : √(log X) ≤ log X := sqrt_le_iff.mpr ⟨hx.le,by nlinarith⟩
  apply (sum_le_sum (fun n _ => dist_triangle (primeList n) (primeProfile X n)
    (reducedProfile X n))).trans
  rw [sum_add_distrib]
  apply (add_le_add (common_total hX hC) (drop_total hX _)).trans
  apply (add_le_add
    (div_le_div_of_nonneg_left (show 0 ≤ C*X*(2+log C) by positivity) (sqrt_pos_of_pos hx) hs)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4 by norm_num))
      (sqrt_nonneg (log X)))).trans_eq
  ring

end
end AffineElliott
end

-- AffineElliott.SquareTail
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {n m d p W : ℕ} {z : ℝ} {f : ℕ → ℂ}

def NoLargeSquare (W n : ℕ) := ∀ p : ℕ, p.Prime → W < p → ¬p^2 ∣ n

theorem NoLargeSquare.dvd (h : NoLargeSquare W n) (hd : d ∣ n) : NoLargeSquare W d :=
  fun p hp he e => h p hp he (e.trans hd)

theorem NoLargeSquare.pow_le (h : NoLargeSquare W n) (hn : 0 < n) (hp : p.Prime)
    (hw : W < p) : n.factorization p ≤ 1 := by
  have he := h p hp hw
  rw [hp.pow_dvd_iff_le_factorization hn.ne'] at he
  omega

theorem NoLargeSquare.mul (h : NoLargeSquare W n) (h' : NoLargeSquare W m)
    (hc : n.Coprime m) : NoLargeSquare W (n*m) := by
  intro p hp hw he
  by_cases e : p ∣ n
  · have g := hc.of_dvd_left e
    exact h p hp hw ((g.pow_left 2).dvd_of_dvd_mul_right he)
  exact h' p hp hw (((hp.coprime_iff_not_dvd.mpr e).pow_left 2).dvd_of_dvd_mul_left he)

def squareLoss (W n : ℕ) : ℝ := if NoLargeSquare W n then 0 else 1

theorem squareLoss_nonneg (W n : ℕ) : 0 ≤ squareLoss W n :=
  ite_nonneg le_rfl zero_le_one

theorem squareLoss_total (hW : 0 < W) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, squareLoss W n ≤ N/(W:ℝ) := by
  let A (p n : ℕ) : ℝ := if p^2 ∣ n then 1 else 0
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ∑ p ∈ Ioc W N, A p n := by
      refine sum_le_sum fun n hn => ?_
      have hz (p) : 0 ≤ A p n := by unfold A; split <;> simp
      unfold squareLoss
      split
      · exact sum_nonneg fun p _ => hz p
      next e =>
        unfold NoLargeSquare at e
        push Not at e
        obtain ⟨p,hp,hw,he⟩ := e
        have hd : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans he
        have hh : p ∈ Ioc W N :=
          mem_Ioc.mpr ⟨hw,(Nat.le_of_dvd (mem_Ioc.mp hn).1 hd).trans (mem_Ioc.mp hn).2⟩
        exact (by simp [A,he] : 1 ≤ A p n).trans (single_le_sum (fun q _ => hz q) hh)
    _ ≤ (N:ℝ) * ∑ p ∈ Ioc W N, 1/(p:ℝ)^2 := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun p hp => ?_
      simpa [A,div_eq_mul_inv] using multiples_sum N (pow_pos (hW.trans (mem_Ioc.mp hp).1) 2)
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (square_reciprocal_tail hW (fun _ h => (mem_Ioc.mp h).1))
      (Nat.cast_nonneg N)).trans_eq (by ring)

def highPrime (W : ℕ) (f : ℕ → ℂ) (p : ℕ) := if W < p then f p else 1

def squareModel (W : ℕ) (f : ℕ → ℂ) := fromPrimes (highPrime W f)

theorem squareModel_complete (W : ℕ) (hf : MultiplicativeDisk f) : CompleteDisk (squareModel W f) := by
  refine ⟨by simp [squareModel,fromPrimes],fun n _ => ?_,fun _ _ => fromPrimes_mul _⟩
  rw [squareModel,fromPrimes,Finsupp.prod,Nat.support_factorization,norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  rw [norm_pow]
  apply pow_le_one₀ (norm_nonneg _)
  unfold highPrime
  split
  · exact hf.2.1 _ (Nat.mem_primeFactors.mp hp).1.pos
  exact norm_one.le

theorem mult_prime_product (hf : MultiplicativeDisk f) (hn : 0 < n) :
    f n = ∏ p ∈ n.primeFactors, f (p^n.factorization p) := by
  rw [← arithmetic_pos f hn,mult_product (arithmetic_mult hf) hn]
  exact prod_congr rfl fun p hp => arithmetic_pos _ (pow_pos (Nat.mem_primeFactors.mp hp).1.pos _)

theorem squareModel_exact (hf : MultiplicativeDisk f) (hn : 0 < n)
    (h : NoLargeSquare W n) : squareModel W f n = f (rough W n) := by
  have hu := (parts_pos W hn).2
  have hd : rough W n ∣ n := ⟨_,(parts_mul W hn).symm.trans (mul_comm _ _)⟩
  have hs : (rough W n).primeFactors ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨pr,hp,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,hp.trans hd,hn.ne'⟩
  rw [mult_prime_product hf hu,prod_subset hs]
  · rw [squareModel,fromPrimes,Finsupp.prod,Nat.support_factorization]
    refine prod_congr rfl fun p hp => ?_
    simp only [factor_rough,highPrime,Nat.cast_le]
    by_cases he : W < p
    · have hg := h.pow_le hn (Nat.mem_primeFactors.mp hp).1 he
      have hl := prime_power_pos hp
      simp [he,not_le.mpr he,show n.factorization p = 1 by omega]
    · simp [he,le_of_not_gt he,hf.1]
  intro p hp he
  have h₀ : (rough W n).factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  rw [h₀,pow_zero,hf.1]

end
end AffineElliott
end

-- AffineElliott.PrimeSigns
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {n p W : ℕ} {Y y : ℝ} {f : ℕ → ℂ}

abbrev PrimeSigns (Y : ℝ) := ↥(primes Y) → Bool

def signedPrime (W : ℕ) (f : ℕ → ℂ) (σ : PrimeSigns Y) (p : ℕ) : ℂ :=
  if W < p then (if h : p ∈ primes Y then unitChord (f p) (σ ⟨p,h⟩) else 1) else 1

def signedPhase (W : ℕ) (f : ℕ → ℂ) (σ : PrimeSigns Y) :=
  fromPrimes (signedPrime W f σ)

theorem signed_phase (W : ℕ) (hf : MultiplicativeDisk f) (σ : PrimeSigns Y) :
    Phase (signedPhase W f σ) := by
  refine fromPrimes_phase fun p hp => ?_
  unfold signedPrime
  split_ifs <;> first | exact unitChord_norm (hf.2.1 _ hp.pos) _ | exact norm_one

theorem signed_prime (h : p ∈ primes Y) (W : ℕ) (f : ℕ → ℂ) (σ : PrimeSigns Y) :
    signedPhase W f σ p = if W < p then unitChord (f p) (σ ⟨p,h⟩) else 1 := by
  rw [signedPhase,fromPrimes_prime _ (mem_filter.mp h).2,signedPrime,dite_eq_left h]

theorem primes_cover (hy : y ≤ Y) (_hn : 0 < n) :
    (smooth y n).primeFactors ⊆ primes Y := by
  intro p hp
  have he := prime_power_pos hp
  rw [factor_smooth] at he
  have h : (p:ℝ) ≤ y := le_of_not_gt fun e => by simp [not_le.mpr e] at he
  exact (primes_mem ((Nat.cast_nonneg _).trans (h.trans hy))).mpr
    ⟨(Nat.mem_primeFactors.mp hp).1,h.trans hy⟩

theorem prod_cover (hs : n.primeFactors ⊆ primes Y) (f : ℕ → ℂ) :
    fromPrimes f n = ∏ p : ↥(primes Y), f p.val ^ n.factorization p.val := by
  rw [fromPrimes,Finsupp.prod,Nat.support_factorization,prod_coe_sort (primes Y)
    (fun p => f p ^ n.factorization p)]
  exact prod_subset hs fun p _ hp => by
    rw [show n.factorization p = 0 from
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]),pow_zero]

theorem signed_single (hn : 0 < n) (h : NoLargeSquare W n) (p : ↥(primes Y))
    (f : ℕ → ℂ) :
    finiteAvg (fun b => (if W < p.val then unitChord (f p.val) b else 1) ^ n.factorization p.val) =
      (highPrime W f p.val)^n.factorization p.val := by
  by_cases hw : W < p.val
  · have hp := h.pow_le hn (mem_filter.mp p.property).2 hw
    rcases Nat.eq_zero_or_pos (n.factorization p.val) with he|he
    · simp [he,finiteAvg_const]
    simp only [show n.factorization p.val = 1 by omega,hw,ite_true,pow_one,highPrime]
    exact unitChord_mean _
  simp [hw,highPrime,finiteAvg_const]

theorem signed_mean (hf : MultiplicativeDisk f) (hn : 0 < n)
    (hs : n.primeFactors ⊆ primes Y) (h : NoLargeSquare W n) :
    finiteAvg (fun σ : PrimeSigns Y => signedPhase W f σ n) = f (rough W n) := by
  let g := fun (p : ↥(primes Y)) (b : Bool) =>
    (if W < p.val then unitChord (f p.val) b else 1)^n.factorization p.val
  have he (σ : PrimeSigns Y) : signedPhase W f σ n = ∏ p, g p (σ p) := by
    rw [signedPhase,prod_cover hs]
    refine prod_congr rfl fun p _ => ?_
    simp only [g,signedPrime,dite_eq_left p.property]
  simp_rw [he]
  rw [finiteAvg_product g,← squareModel_exact hf hn h,squareModel,prod_cover hs]
  exact prod_congr rfl fun p _ => signed_single hn h p _

theorem high_smooth (hf : MultiplicativeDisk f) (hn : 0 < n) (hw : (W:ℝ) ≤ y) :
    f (smooth W n) * f (rough W (smooth y n)) = f (smooth y n) := by
  simpa only [smooth_smooth _ _ hn,min_eq_left hw] using
    split_input hf W (parts_pos y hn).1

theorem signed_low_mean (hf : MultiplicativeDisk f) (hn : 0 < n)
    (hw : (W:ℝ) ≤ y) (hy : y ≤ Y) (h : NoLargeSquare W n) :
    f (smooth W n) * finiteAvg (fun σ : PrimeSigns Y => signedPhase W f σ (smooth y n)) =
      f (smooth y n) := by
  rw [signed_mean hf (parts_pos y hn).1 (primes_cover hy hn) (h.dvd (smooth_dvd hn _)),
    high_smooth hf hn hw]

end
end AffineElliott
end

-- AffineElliott.SignDistance
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {W : ℕ} {y X : ℝ} {f g : ℕ → ℂ}

def deficit (f : ℕ → ℂ) (y : ℝ) := ∑ p ∈ primes y, (1-‖f p‖)/(p:ℝ)

def lowLoss (W : ℕ) := 2 * ∑ p ∈ primes W, 1/(p:ℝ)

theorem lowLoss_nonneg (W : ℕ) : 0 ≤ lowLoss W := by unfold lowLoss; positivity

theorem disk_inner {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : |(a * conj b).re| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha

theorem omit_low {u v : ℕ → ℝ} (h₁ : ∀ p ∈ primes y, u p ≤ 2)
    (h₂ : ∀ p ∈ primes y, 0 ≤ v p)
    (h : ∀ p ∈ primes y, W < p → u p ≤ v p) :
    ∑ p ∈ primes y, u p / p ≤ (∑ p ∈ primes y, v p / p) + lowLoss W := by
  let S := (primes y).filter fun p => p ≤ W
  have hs : S ⊆ primes W := by
    intro p hp
    obtain ⟨he,hl⟩ := mem_filter.mp hp
    exact (primes_mem (Nat.cast_nonneg _)).mpr ⟨(mem_filter.mp he).2,Nat.cast_le.mpr hl⟩
  have he := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ)) hs
    (fun _ _ _ => by positivity)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) _)
  unfold S
  rw [sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  split
  next hu =>
    rw [← mul_div_assoc,mul_one,← add_div]
    exact div_le_div_of_nonneg_right (by linarith [h₁ p hp,h₂ p hp]) (Nat.cast_nonneg _)
  next hu =>
    rw [mul_zero,add_zero]
    exact div_le_div_of_nonneg_right (h p hp (lt_of_not_ge hu)) (Nat.cast_nonneg _)

theorem signed_close (hf : MultiplicativeDisk f) (hy : y ≤ X) (W : ℕ) (σ : PrimeSigns X) :
    distSq (signedPhase W f σ) f y ≤ 2 * deficit f y + lowLoss W := by
  rw [distSq,deficit,mul_sum]
  simp only [← mul_div_assoc]
  refine omit_low (fun p hp => ?_) (fun p hp => ?_) ?_
  · have h := (mem_filter.mp hp).2.pos
    linarith [(abs_le.mp (disk_inner ((signed_phase W hf σ).1.2.1 _ h) (hf.2.1 _ h))).1]
  · linarith [hf.2.1 _ (mem_filter.mp hp).2.pos]
  intro p hp he
  rw [signed_prime (primes_mono hy hp),ite_eq_left he,unitChord_inner]
  nlinarith only [sq_nonneg (‖f p‖-1)]

theorem signed_fit (hf : MultiplicativeDisk f) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (hy : y ≤ X) (W : ℕ) (σ : PrimeSigns X) :
    distSq (signedPhase W f σ) g y ≤ 2 * distSq f g y + lowLoss W := by
  rw [distSq,distSq,mul_sum]
  simp only [← mul_div_assoc]
  refine omit_low (fun p hp => ?_) (fun p hp => ?_) ?_
  · have h := (mem_filter.mp hp).2.pos
    linarith [(abs_le.mp (disk_inner ((signed_phase W hf σ).1.2.1 _ h) (hg _ h))).1]
  · have h := (mem_filter.mp hp).2.pos
    linarith [(abs_le.mp (disk_inner (hf.2.1 _ h) (hg _ h))).2]
  intro p hp he
  have h := (mem_filter.mp hp).2.pos
  rw [signed_prime (primes_mono hy hp),ite_eq_left he]
  exact unitChord_charge (hf.2.1 _ h) (hg _ h) _

theorem disk_triangle {h : ℕ → ℂ} (hf : MultiplicativeDisk f) (hg : CompleteDisk g)
    (hh : CompleteDisk h) (y : ℝ) :
    distSq f h y ≤ 2*distSq g f y + 2*distSq g h y := by
  rw [distSq,distSq,distSq,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have pr := (mem_filter.mp hp).2.pos
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right
    (discrepancy_triangle (hg.2.1 p pr) (hf.2.1 p pr) (hh.2.1 p pr)) (by positivity)

end
end AffineElliott
end
