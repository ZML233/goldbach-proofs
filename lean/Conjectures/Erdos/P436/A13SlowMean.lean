import Mathlib
import Conjectures.Erdos.P436.A12Far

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

-- AffineElliott.SlowMean
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {X y : ℕ → ℝ} {B : ℕ → ℕ → ℂ} {r : ℝ}

theorem slow_mean_rate (hr : 0 < r) :
    ∀ᶠ y : ℝ in atTop, ∀ x : ℝ, y ≤ x → ∀ B : ℕ → ℂ,
    (∀ n, 0 < n → ‖B n‖ ≤ 1) →
    ‖tmean 0 (r*x) (observe y B) - tmean 0 x (observe y B)‖ ≤
      82000 / (driftScale y 1)^25 := by
  have ht : Tendsto (fun y => driftScale y 1) atTop atTop := log_power_grows (by norm_num)
  filter_upwards [ht.eventually_ge_atTop 2,((tendsto_pow_atTop (by decide : 60 ≠ 0)).comp ht).eventually_ge_atTop (5+|log r|),
    eventually_gt_atTop 1,frequency_room (A:=1) le_rfl (α:=1) one_pos] with y hv hk hy hf
  intro x hx B hB
  have h₀ := zero_lt_one.trans hy
  have hx₀ := h₀.trans_le hx
  have he := (scale_pow (log_pos hy) 1).1
  rw [rpow_one] at he
  have hm : (driftScale y 1)^60 * (driftScale y 1)^60 ≤ log x := by
    rw [← pow_add]
    exact he.le.trans (log_le_log h₀ hx)
  have hh := (hf y (by rw [sub_self,abs_zero]; positivity)).2 y hy.le le_rfl 0
    (by rw [abs_zero]; positivity)
  simp only [abs_zero,zero_mul,add_zero] at hh
  change 5 + |log r| ≤ driftScale y 1 ^ 60 at hk
  have hk' : |log r| ≤ (driftScale y 1)^60 := by linarith
  have hl : 5*(driftScale y 1)^60 ≤ log x :=
    (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (log r)]) (by positivity)).trans hm
  have hg := cofactor_rate hv hy.le he.le (mul_pos hr hx₀) hx₀
    (by rw [log_mul hr.ne' hx₀.ne']; linarith [(abs_le.mp hk').1])
    (by linarith [abs_nonneg (log r)])
    (by rw [log_mul hr.ne' hx₀.ne',add_sub_cancel_right]; exact hk')
    (t:=0) (by simpa using hh) hB
  rwa [wave_zero (mul_pos hr hx₀),one_mul] at hg

theorem slow_mean (hX : Tendsto X atTop atTop) (hy : Tendsto y atTop atTop)
    (hy' : ∀ᶠ i in atTop, y i ≤ X i) (hB : ∀ i n, 0 < n → ‖B i n‖ ≤ 1)
    (hr : 0 < r) :
    negligible X (fun i => (∑ n ∈ Ioc 0 ⌊r * X i⌋₊, observe (y i) (B i) n) -
      ((r * X i:ℝ):ℂ) * tmean 0 (X i) (observe (y i) (B i))) := by
  intro ε hε
  have ht : Tendsto (fun y => driftScale y 1) atTop atTop := log_power_grows (by norm_num)
  have hk := (tendsto_pow_atTop (by decide : 25 ≠ 0)).comp (ht.comp hy)
  filter_upwards [hy.eventually (slow_mean_rate hr),hy',hX.eventually_gt_atTop 0,
    hk.eventually_ge_atTop (82000*r/ε),hy.eventually_gt_atTop 1] with i hh hi hx hl hu
  change 82000*r/ε ≤ (driftScale (y i) 1)^25 at hl
  have hc : 0 < (driftScale (y i) 1)^25 := pow_pos (rpow_pos_of_pos (log_pos hu) _) _
  have he := hh _ hi _ (hB i)
  have h : 0 < r * X i := mul_pos hr hx
  rw [tmean_zero (r*X i), div_sub' (by exact_mod_cast h.ne' : ((r * X i:ℝ):ℂ) ≠ 0),
    norm_div,Complex.norm_real,Real.norm_of_nonneg h.le,div_le_iff₀ h] at he
  refine he.trans ?_
  rw [← mul_assoc,div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mpr
    (by linarith [(div_le_iff₀ hε).mp hl])) hx.le

end
end AffineElliott
end

-- AffineElliott.ParityMean
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH

variable {X : ℕ → ℝ} {s : ℕ → PhaseSite} {e : Bool} {r : ℝ}

def PhaseSite.parityMean (s : PhaseSite) (e : Bool) (x : ℝ) :=
  if e then (0:ℂ) else tmean 0 x (observe s.cutoff s.B)

def PhaseSite.predict (s : PhaseSite) (e : Bool) (x : ℝ) :=
  positivePart (fun _ => s.parityMean e x)

def PhaseSite.noise (s : PhaseSite) (e : Bool) (x : ℝ) (n : ℕ) :=
  (s.value n - s.predict e x n)/2

theorem PhaseSite.parity_bound (s : PhaseSite) (e : Bool) (x : ℝ) :
    ‖s.parityMean e x‖ ≤ 1 := by
  cases e
  · change ‖tmean 0 x (observe s.cutoff s.B)‖ ≤ 1
    rcases le_or_gt x 0 with hx|hx
    · simp [tmean_zero,Nat.floor_of_nonpos hx]
    exact tmean_bound _ hx (fun n hn => s.bounded _ (parts_pos _ hn).2)
  simp [parityMean]

theorem PhaseSite.predict_bound (s : PhaseSite) (e : Bool) (x : ℝ) (n : ℕ) :
    ‖s.predict e x n‖ ≤ 1 := by
  unfold predict positivePart
  split
  · simp
  exact s.parity_bound e x

theorem PhaseSite.noise_bound (s : PhaseSite) (e : Bool) (x : ℝ) (n : ℕ) :
    ‖s.noise e x n‖ ≤ 1 :=
  tested_bound (v:=s.value n) (a:=1) (w:=s.predict e x n)
    (by rw [one_mul]; rfl) norm_one.le (s.bound _) (s.predict_bound e x n)

theorem value_fixed (hy : Tendsto (fun i => (s i).cutoff) atTop atTop) :
    FixedDilations (fun i => (s i).value) (fun i => (s i).f) := by
  intro d hd
  filter_upwards [hy.eventually_ge_atTop d] with i he
  exact ⟨(s i).phase.2 d hd,fun _ hn => (s i).acts hd he hn⟩

theorem predict_fixed (hf : ∀ i, (s i).f = parityPhase e) :
    FixedDilations (fun i => (s i).predict e (X i)) (fun i => (s i).f) := by
  intro d hd
  refine Eventually.of_forall fun i => ⟨(s i).phase.2 d hd,fun n hn => ?_⟩
  cases e <;> simp [PhaseSite.predict,PhaseSite.parityMean,positivePart,hn.ne',
    (mul_pos hd hn).ne',hf i,parityPhase]

theorem noise_fixed (hy : Tendsto (fun i => (s i).cutoff) atTop atTop)
    (hf : ∀ i, (s i).f = parityPhase e) :
    FixedDilations (fun i => (s i).noise e (X i)) (fun i => (s i).f) := by
  intro d hd
  filter_upwards [value_fixed hy d hd,predict_fixed (X:=X) hf d hd] with i h h'
  refine ⟨h.1,fun n hn => ?_⟩
  rw [PhaseSite.noise,h.2 _ hn,h'.2 _ hn,← mul_sub,mul_div_assoc]
  rfl

theorem slow_unrestricted (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hy : Tendsto (fun i => (s i).cutoff) atTop atTop)
    (hu : ∀ᶠ i in atTop, (s i).cutoff ≤ X i) (hf : ∀ i, (s i).f = parityPhase e)
    (hr : 0 < r) :
    negligible X (fun i => ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, (s i).noise e (X i) n) := by
  cases e
  · let z i := (s i).parityMean false (X i)
    have hh : negligible X (fun i => (((r*X i:ℝ):ℂ) - (⌊r*X i⌋₊:ℂ)) * z i) := by
      apply negligible_of_bound hX (K:=1)
      filter_upwards [hX.eventually_gt_atTop 0] with i hx
      rw [norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le (mul_pos hr hx).le))]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr (Nat.floor_le (mul_pos hr hx).le))
        ((s i).parity_bound false _)).trans (by linarith [Nat.lt_floor_add_one (r*X i)])
    have h := slow_mean hX hy hu (fun i => (s i).bounded) hr
    apply ((negligible_add h hh).scale 2⁻¹).congr
    refine Eventually.of_forall fun i => ?_
    have he : ∀ n ∈ Ioc 0 ⌊r*X i⌋₊, (s i).noise false (X i) n =
        (observe (s i).cutoff (s i).B n - z i)/2 := by
      intro n hn
      simp only [PhaseSite.noise,PhaseSite.value,marked,hf i,parityPhase,Bool.false_eq_true,
        ite_false,PhaseSite.predict,positivePart,ite_eq_right (mem_Ioc.mp hn).1.ne',one_mul]
      rfl
    rw [sum_congr rfl he,← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
    simp only [z,PhaseSite.parityMean,Bool.false_eq_true,ite_false]
    ring
  have h := slow_twist hX hy hu (parity_phase true).1 (fun i => (s i).bounded)
    (parity_evades hGRH (χ:=(1:DirichletCharacter ℂ 1)) true (Or.inl rfl)) hr
  apply (h.scale 2⁻¹).congr
  refine Eventually.of_forall fun i => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp [PhaseSite.noise,PhaseSite.value,hf i,PhaseSite.predict,positivePart,
    PhaseSite.parityMean,Subsingleton.elim (n:ZMod 1) 1,div_eq_inv_mul]

end
end AffineElliott
end

-- AffineElliott.Observation
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
structure Observation where
  test : ℕ → Bool → ℂ
  bound : ∀ d, 0 < d → ∀ b, ‖test d b‖ ≤ 1

def signBit (n : ℕ) := decide (liou n = -1)

theorem liou_sign {n : ℕ} (hn : 0 < n) : liou n = 1 ∨ liou n = -1 := by
  rw [liou,ArithmeticFunction.liouville_apply hn.ne']
  rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with h|h
  · left
    rw [h.neg_one_pow,Int.cast_one]
  right
  rw [h.neg_one_pow,Int.cast_neg,Int.cast_one]

variable (A : Observation) (y : ℝ)

def Observation.value (A : Observation) (y : ℝ) :=
  positivePart (fun n => A.test (rough y n) (signBit n))

def Observation.mean (A : Observation) (X y : ℝ) :=
  (∑ n ∈ Ioc 0 ⌊X⌋₊, ∑ b, A.test (rough y n) b) / (((2:ℕ):ℂ) * (X:ℂ))

def Observation.coeff (A : Observation) (e : Bool) (d : ℕ) :=
  if e then (A.test d false - A.test d true)/2 else (A.test d false + A.test d true)/2

theorem Observation.coeff_bound (e : Bool) {d : ℕ} (hd : 0 < d) : ‖A.coeff e d‖ ≤ 1 := by
  have he := (add_le_add (A.bound d hd false) (A.bound d hd true)).trans_eq
    (by norm_num : (1:ℝ)+1=2)
  unfold coeff
  split <;> rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num),one_mul]
  · exact (norm_sub_le _ _).trans he
  exact (norm_add_le _ _).trans he

def Observation.site (A : Observation) (y : ℝ) (e : Bool) : PhaseSite where
  cutoff := y
  f := parityPhase e
  B d := parityPhase e d * A.coeff e d
  phase := parity_phase _
  bounded d hd := by
    rw [norm_mul,(parity_phase e).2 _ hd,one_mul]
    exact A.coeff_bound _ hd

theorem Observation.site_value (e : Bool) {n : ℕ} (hn : 0 < n) :
    (A.site y e).value n = parityPhase e n * A.coeff e (rough y n) := by
  obtain ⟨hu,hv⟩ := parts_pos y hn
  change marked y (parityPhase e) (fun d => parityPhase e d * A.coeff e d) n = _
  rw [marked,positivePart,ite_eq_right hn.ne',← mul_assoc,← (parity_phase e).1.2.2 _ _ hu hv,
    parts_mul _ hn]

theorem Observation.expand (n : ℕ) : A.value y n = ∑ e, (A.site y e).value n := by
  rw [Fintype.sum_bool]
  rcases n.eq_zero_or_pos with hn|hn
  · simp [hn,Observation.value,PhaseSite.value,marked,positivePart]
  rw [A.site_value _ true hn,A.site_value _ false hn,Observation.value,positivePart,ite_eq_right hn.ne']
  rcases liou_sign hn with h|h <;>
    norm_num [signBit,parityPhase,coeff,h] <;> ring

theorem Observation.expand_mean (X : ℝ) : A.mean X y =
    ∑ e, (A.site y e).parityMean e X := by
  rw [Fintype.sum_bool]
  simp only [mean,Fintype.sum_bool,PhaseSite.parityMean,site,parityPhase,coeff,observe,
    Bool.false_eq_true,ite_false,ite_true,one_mul,zero_add,tmean_zero,← sum_div]
  simp only [sum_add_distrib]
  ring

theorem Observation.mean_bound (X : ℝ) : ‖A.mean X y‖ ≤ 1 := by
  rw [A.expand_mean,Fintype.sum_bool]
  simpa [PhaseSite.parityMean] using (A.site y false).parity_bound false X

theorem expand_observations {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    (A : Fin k → Observation) (y : Fin k → ℝ) (w : ℕ → ℂ) (I : Finset ℕ) :
    joint a b (fun j => (A j).value (y j)) w I =
    ∑ e : Fin k → Bool, joint a b (fun j => ((A j).site (y j) (e j)).value) w I := by
  unfold joint
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro n _
  simp only [Observation.expand,Fintype.prod_sum,← mul_sum]

theorem expand_means {k : ℕ} (A : Fin k → Observation) (y : Fin k → ℝ) (x : ℝ) :
    (∏ j, (A j).mean x (y j)) =
    ∑ e : Fin k → Bool, ∏ j, ((A j).site (y j) (e j)).parityMean (e j) x := by
  simp only [Observation.expand_mean,Fintype.prod_sum]

end
end AffineElliott
end

-- AffineElliott.SlowClasses
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH

variable {X : ℕ → ℝ} {s : ℕ → PhaseSite} {e : Bool} {r : ℝ} {q a : ℕ}

theorem slow_classes (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hy : Tendsto (fun i => (s i).cutoff) atTop atTop)
    (hu : ∀ᶠ i in atTop, (s i).cutoff ≤ X i) (hf : ∀ i, (s i).f = parityPhase e) :
    ClassPrefixes X (fun i => (s i).noise e (X i)) := by
  apply class_prefixes hX (noise_fixed hy hf) (fun _ => slow_unrestricted hGRH hX hy hu hf)
  intro q hq χ hχ r hr
  let _ : NeZero q := ⟨hq.ne'⟩
  have h := slow_twist hX hy hu (parity_phase e).1 (fun i => (s i).bounded)
    (parity_evades hGRH e (Or.inr hχ)) hr
  have hh : negligible X (fun i =>
      (s i).parityMean e (X i) * ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, χ n) := by
    apply negligible_of_bound hX (K:=4*q)
    refine Eventually.of_forall fun i => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((s i).parity_bound e _)).trans (char_prefix hχ _)
  apply ((h.sub hh).scale 2⁻¹).congr
  refine Eventually.of_forall fun i => ?_
  rw [mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [PhaseSite.noise,PhaseSite.predict,positivePart,ite_eq_right (mem_Ioc.mp hn).1.ne',
    PhaseSite.value,hf]
  ring

theorem periodic_prefix (hX : Tendsto X atTop atTop) (hr : 0 < r)
    (hq : 0 < q) {w : ℕ → ℂ} (hw : Weight q w) :
    negligible X (fun i => (∑ n ∈ Ioc 0 ⌊r*X i⌋₊, w n) - ((r*X i:ℝ):ℂ) * cycle q w) := by
  apply negligible_of_bound hX (K:=4*q+1)
  filter_upwards [hX.eventually_gt_atTop 0] with i hx
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((⌊r*X i⌋₊:ℂ) * cycle q w) _).trans ?_
  apply add_le_add
  · have hh := periodic_sums hq hw 1 (⌊r*X i⌋₊+1) (by omega)
    rw [show Ico 1 (⌊r*X i⌋₊+1) = Ioc 0 ⌊r*X i⌋₊ by ext; simp; omega,
      sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero] at hh
    exact hh
  rw [← sub_mul,norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (mul_pos hr hx).le))]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (Nat.floor_le (mul_pos hr hx).le))
    (cycle_norm hq hw.2)).trans (by linarith [Nat.lt_floor_add_one (r*X i)])

def classMask (q a n : ℕ) : ℂ := if n % q = a then 1 else 0

theorem class_weight (q a : ℕ) : Weight q (classMask q a) := by
  constructor
  · intro n
    simp [classMask]
  intro n
  unfold classMask
  split <;> simp

theorem class_cycle (ha : a < q) : cycle q (classMask q a) = 1 / (q:ℂ) := by
  rw [cycle]
  congr 1
  have he : ∀ n ∈ range q, classMask q a n = if n = a then 1 else 0 :=
    fun n hn => by simp [classMask,Nat.mod_eq_of_lt (mem_range.mp hn)]
  rw [sum_congr rfl he]
  simp [ha]

theorem slow_progression (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hy : Tendsto (fun i => (s i).cutoff) atTop atTop)
    (hu : ∀ᶠ i in atTop, (s i).cutoff ≤ X i) (hf : ∀ i, (s i).f = parityPhase e)
    (ha : a < q) (hr : 0 < r) :
    negligible X (fun i => classSum (s i).value (r*X i) q a -
      ((r*X i:ℝ):ℂ)/q * (s i).parityMean e (X i)) := by
  have hq := (Nat.zero_le a).trans_lt ha
  have h := slow_classes hGRH hX hy hu hf q hq a ha r hr
  have hh := (periodic_prefix hX hr hq (class_weight q a)).mul_bound (K:=1)
    (G:=fun i => (s i).parityMean e (X i))
    (Eventually.of_forall fun i => (s i).parity_bound _ _)
  apply (negligible_add (h.scale 2) hh).congr
  refine Eventually.of_forall fun i => ?_
  rw [class_cycle ha,classSum,classSum]
  have he : ∀ n ∈ Ioc 0 ⌊r*X i⌋₊, (s i).noise e (X i) n =
      ((s i).value n - (s i).parityMean e (X i))/2 := by
    intro n hn
    rw [PhaseSite.noise,PhaseSite.predict,positivePart,ite_eq_right (mem_Ioc.mp hn).1.ne']
  rw [sum_congr rfl (fun n hn => he n (mem_filter.mp hn).1),← sum_div,
    sum_sub_distrib,sum_const,nsmul_eq_mul]
  simp only [classMask,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  ring

end
end AffineElliott
end

-- AffineElliott.Subtraction
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
open Chowla (Signal)
variable {A D α X z : ℝ} {H : ℕ → ℂ}

theorem subtraction_parameters (hα : 0 < α) (hu : α ≤ 1) :
    0 < subtractRate α ∧ 8*subtractRate α ≤ α ∧
    fitCost α + 7*subtractRate α ≤ (α/3)/16 ∧ subtractRate α ≤ α/120 := by
  unfold subtractRate fitCost
  refine ⟨by positivity,?_⟩
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem subtraction_estimate (hGRH : DirichletLNonvanishingRightOfHalf)
    (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D) (hA : 1 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : PhaseSite) (c : Candidate), s.admissible X α →
    c.fits s X D (fitCost α) →
    ∀ (b : ℕ) [NeZero b], (b:ℝ) ≤ (log X)^A → ∀ ψ : DirichletCharacter ℂ b,
    ∀ t : ℝ, |t| ≤ X^A → ∀ x : ℝ, 0 < x → |log x-log X| ≤ A*(log (log X))^2 →
    ‖tested ψ t x (s.residual X (splitScale X α) c.H)‖ ≤ 43000*x/(log X)^(subtractRate α) := by
  obtain ⟨hη,he,hε,hv⟩ := subtraction_parameters hα hu
  filter_upwards [far_saving hGRH hA hD (by positivity) hη he hε,short_modulus hA hα,
    frequency_room hA hα,tendsto_log_atTop.eventually_ge_atTop 1,
    drift_scales hα (show 0 < α/1000 by positivity) (by linarith)] with X hf hb ht hl hs
  intro s c had hc b h₀ hq ψ t hth x hx he'
  have hr := hs s had
  by_cases h : nearby c ψ t X
  · obtain ⟨a,e⟩ := hb b (NeZero.pos b) hq
    obtain ⟨u,v⟩ := ht x he'
    have hi := hc.near hr h.1 a e hx u (v _ hr.cutoff had.2 _ h.2)
    have hh : 1 ≤ driftScale X α := by linarith [hr.large]
    have hk : (log X)^(subtractRate α) ≤ (driftScale X α)^18 :=
      (rpow_le_rpow_of_exponent_le hl hv).trans (le_self_pow₀ hh (by decide))
    exact hi.trans (div_le_div_of_nonneg_left (by positivity)
      (rpow_pos_of_pos (by linarith) _) hk)
  · have hl' := zero_lt_one.trans_le hl
    refine (hf s c had hc (splitScale X α) le_rfl hr.nested b hq ψ t hth x hx he' h).trans ?_
    gcongr
    norm_num

theorem PhaseSite.amplitude_disk (s : PhaseSite) (X z : ℝ) (hH : Phase H) :
    ‖s.amplitude X z H‖ ≤ 1 := by
  by_cases h : 0 < X
  · exact s.amplitude_bound z hH h
  have e : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  simp [PhaseSite.amplitude,tmean,e]

theorem PhaseSite.approx_bound (s : PhaseSite) (X z : ℝ) (hH : Phase H) (n : ℕ) :
    ‖s.approx X z H n‖ ≤ 1 := by
  by_cases h : n = 0
  · simp [PhaseSite.approx,positivePart,h]
  rw [PhaseSite.approx,norm_mul,positivePart,ite_eq_right h,
    (s.model_phase _ hH).2 _ (Nat.pos_of_ne_zero h),mul_one]
  exact s.amplitude_disk X z hH

theorem PhaseSite.residual_bound (s : PhaseSite) (X z : ℝ) (hH : Phase H) (n : ℕ) :
    ‖s.residual X z H n‖ ≤ 1 := by
  refine tested_bound (v:=s.value n) (a:=1) (w:=s.approx X z H n)
    (by rw [PhaseSite.residual,one_mul]) norm_one.le (s.bound n) (s.approx_bound X z hH n)

theorem PhaseSite.approx_acts (s : PhaseSite) (X : ℝ) (hH : Phase H) {d n : ℕ}
    (hd : 0 < d) (hz : (d:ℝ) ≤ z) (hn : 0 < n) :
    s.approx X z H (d*n) = s.f d * s.approx X z H n := by
  rw [PhaseSite.approx,positivePart,ite_eq_right (Nat.mul_pos hd hn).ne',PhaseSite.approx,
    positivePart,ite_eq_right hn.ne',(s.model_phase _ hH).1.2.2 _ _ hd hn,
    s.model_small hH hd hz,mul_left_comm]

theorem PhaseSite.residual_acts (s : PhaseSite) (X : ℝ) (hH : Phase H)
    (hzy : z ≤ s.cutoff) {d n : ℕ} (hd : 0 < d) (hz : (d:ℝ) ≤ z) (hn : 0 < n) :
    s.residual X z H (d*n) = s.f d * s.residual X z H n := by
  rw [PhaseSite.residual,s.acts hd (hz.trans hzy) hn,s.approx_acts _ hH hd hz hn,
    ← mul_sub,mul_div_assoc]
  rfl

abbrev PhaseSite.remainder (s : PhaseSite) (c : Candidate) (X α : ℝ) : Signal where
  value := s.residual X (splitScale X α) c.H
  phase := s.signal.phase
  bound := s.residual_bound X _ c.phase
  unit := s.signal.unit

theorem subtraction_control (hGRH : DirichletLNonvanishingRightOfHalf)
    {X : ℕ → ℝ} {s : ℕ → PhaseSite} {c : ℕ → Candidate}
    (hX : Tendsto X atTop atTop) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, (c i).fits (s i) (X i) D (fitCost α)) :
    PrimeAction X (fun i => (s i).remainder (c i) (X i) α) (α/3) ∧
    TwistSavings X (fun i => (s i).remainder (c i) (X i) α) (subtractRate α) := by
  constructor
  · filter_upwards [hs,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1] with i hi hl p hp hz n hn
    have he : splitScale (X i) α ≤ (s i).cutoff :=
      (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hl (by linarith : α/3 ≤ α))).trans hi.1
    change (s i).residual _ (splitScale (X i) α) (c i).H (p*n) =
      (if p = 0 then 1 else (s i).f p) * _
    rw [ite_eq_right hp.ne_zero]
    exact (s i).residual_acts _ (c i).phase he hp.pos hz hn
  intro A hA
  refine ⟨43000,by norm_num,?_⟩
  filter_upwards [hs,hc,hX.eventually (subtraction_estimate hGRH hα hu hD hA)]
    with i hi hfit he b hb hq ψ t ht x hx h
  have hh := he _ _ hi hfit b hq ψ t ht x hx h
  simp only [tested,twist,← mul_assoc] at hh
  exact hh

end
end AffineElliott
end

-- AffineElliott.CutScales
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k : ℕ} {α X A ε η : ℝ}

def divCutoff (X : ℝ) := ⌊exp ((log X)^(3/4:ℝ))⌋₊

def cutTilt (k : ℕ) (X : ℝ) := (4*k*(log X)^(1/2:ℝ))⁻¹

theorem divCutoff_small (hη : 0 < η) : ∀ᶠ X : ℝ in atTop, (divCutoff X:ℝ) ≤ X^η := by
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually_gt_atTop 0,
    (log_power_grows (show (0:ℝ) < 1/4 by norm_num)).eventually_ge_atTop η⁻¹] with X hx hl he
  apply (Nat.floor_le (exp_pos _).le).trans
  rw [← le_log_iff_exp_le (by positivity),log_rpow hx]
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ (log X)^(3/4:ℝ) by positivity)
  rw [← rpow_add hl,show (3/4:ℝ)+1/4 = 1 by norm_num,rpow_one,← div_eq_mul_inv,
      div_le_iff₀ hη,mul_comm] at h
  exact h

theorem polylog_small (A : ℝ) (hη : 0 < η) : ∀ᶠ X : ℝ in atTop, (log X)^A ≤ X^η := by
  have e := (isLittleO_log_rpow_rpow_atTop A hη).def zero_lt_one
  filter_upwards [e,eventually_gt_atTop 0] with X h hx
  simpa only [one_mul,norm_of_nonneg (rpow_nonneg hx.le η)] using (Real.le_norm_self _).trans h

theorem cutTilt_range (hk : 0 < k) (hα : α ≤ 1) (h : 1 ≤ log X) :
    0 ≤ cutTilt k X ∧ cutTilt k X*k*log (splitScale X α) ≤ 1/4 := by
  have hl := zero_lt_one.trans_le h
  refine ⟨by unfold cutTilt; positivity,?_⟩
  rw [cutTilt,splitScale,log_exp,inv_mul_eq_div,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have he := rpow_le_rpow_of_exponent_le h (show α/3 ≤ (1/2:ℝ) by linarith)
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)]

theorem cut_saving (hk : 0 < k) :
    ∀ᶠ X : ℝ in atTop, 0 < divCutoff X ∧
      (2*rankinConstant k+1) * log (log X) ≤ cutTilt k X * log (divCutoff X) := by
  have hc := rankinConstant_nonneg k
  filter_upwards [loglog_power 1 (show (0:ℝ) < 1/4 by norm_num)
      (8*k*(2*rankinConstant k+1)) (by positivity),
    (log_power_grows (show (0:ℝ) < 3/4 by norm_num)).eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_gt_atTop 0] with X he hv hl
  obtain ⟨hp,h⟩ := log_floor_lower (one_le_exp_iff.mpr (show 0 ≤ (log X)^(3/4:ℝ) by positivity))
  rw [log_exp] at h
  rw [pow_one] at he
  have hu := mul_le_mul_of_nonneg_right he (show 0 ≤ (log X)^(1/2:ℝ) by positivity)
  rw [← rpow_add hl,show (1/4:ℝ)+1/2 = 3/4 by norm_num] at hu
  refine ⟨hp,?_⟩
  rw [divCutoff,cutTilt,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  linarith only [hu,h,hv]

theorem cut_scales (a : Fin k → ℕ) (b : Fin k → ℤ) (hk : 0 < k) (hu : α ≤ 1)
    (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, 0 < divCutoff X ∧ 0 ≤ cutTilt k X ∧
      cutTilt k X * k * log (splitScale X α) ≤ 1/4 ∧
      cutCost a b (splitScale X α) (cutTilt k X) (divCutoff X) ≤ ε := by
  filter_upwards [cut_saving hk,mertens_twice,eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1,tendsto_log_atTop.eventually_ge_atTop
      (2*k*formSize a b / ε)] with X he hm hx hl hb
  obtain ⟨hr,ht⟩ := cutTilt_range hk hu hl
  obtain ⟨hD,he⟩ := he
  have hz : splitScale X α ≤ X := by
    rw [splitScale,← le_log_iff_exp_le hx]
    simpa using rpow_le_rpow_of_exponent_le hl (show α/3 ≤ 1 by linarith)
  let E := rankinConstant k * ∑ p ∈ primes (splitScale X α), 1/(p:ℝ)
  have hl' := zero_lt_one.trans_le hl
  have hp : log X * exp E ≤ (divCutoff X:ℝ) ^ cutTilt k X := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul hl'.ne' (exp_pos E).ne',
      log_exp,log_rpow (Nat.cast_pos.mpr hD)]
    unfold E
    linarith only [mul_le_mul_of_nonneg_left (hm _ hz) (rankinConstant_nonneg k),he]
  refine ⟨hD,hr,ht,?_⟩
  rw [cutCost,div_le_iff₀ (by positivity)]
  have h₀ := (div_le_iff₀ hε).mp hb
  exact (mul_le_mul_of_nonneg_right h₀ (exp_pos E).le).trans
    ((by apply le_of_eq; ring : log X * ε * exp E ≤ ε * (log X * exp E)).trans
      (mul_le_mul_of_nonneg_left hp hε.le))

end
end AffineElliott
end

-- AffineElliott.ShortPeriods
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k D M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {q d : Fin k → ℕ}
  {χ : (i : Fin k) → DirichletCharacter ℂ (q i)} {F : Fin k → ℕ → ℂ} {w : ℕ → ℂ}
  {A X η : ℝ}

def cutBox (k D : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Ioc 0 D

def cutPeriod (M : ℕ) (q d : Fin k → ℕ) := M * ∏ i, d i*q i

def cutCoefficient (χ : (i : Fin k) → DirichletCharacter ℂ (q i)) (F : Fin k → ℕ → ℂ)
    (d : Fin k → ℕ) := ∏ i, charCoeff (χ i) (F i) (d i)

def cutTest (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (w : ℕ → ℂ)
    (χ : (i : Fin k) → DirichletCharacter ℂ (q i)) (d : Fin k → ℕ) :=
  periodicProduct (cutPeriod M q d) a b w (fun i => quotientTest (χ i) (d i))

def cutMean (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (w : ℕ → ℂ)
    (χ : (i : Fin k) → DirichletCharacter ℂ (q i)) (F : Fin k → ℕ → ℂ) (D : ℕ) :=
  ∑ d ∈ cutBox k D, cutCoefficient χ F d * cycle (cutPeriod M q d) (cutTest a b M w χ d)

theorem mem_cutBox (hd : d ∈ cutBox k D) (i : Fin k) : 0 < d i ∧ d i ≤ D :=
  mem_Ioc.mp (Fintype.mem_piFinset.mp hd i)

theorem cutPeriod_pos (hM : 0 < M) (hq : ∀ i, 0 < q i) (hd : d ∈ cutBox k D) :
    0 < cutPeriod M q d :=
  Nat.mul_pos hM (prod_pos fun i _ => Nat.mul_pos (mem_cutBox hd i).1 (hq i))

theorem cutPeriod_dvd (M : ℕ) (q d : Fin k → ℕ) (j : Fin k) : d j*q j ∣ cutPeriod M q d :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ j)) _

theorem cutTest_weight (a : Fin k → ℕ) (b : Fin k → ℤ) (hw : Weight M w)
    (χ : (i : Fin k) → DirichletCharacter ℂ (q i)) (hd : d ∈ cutBox k D) :
    Weight (cutPeriod M q d) (cutTest a b M w χ d) :=
  product_disk (hw.enlarge (dvd_mul_right _ _))
    (fun i => (quotient_weight (χ i) (mem_cutBox hd i).1).enlarge (cutPeriod_dvd _ _ _ i)) _ _

theorem cutTest_value (hM : 0 < M) (hq : ∀ i, 0 < q i)
    (w : ℕ → ℂ) (χ : (i : Fin k) → DirichletCharacter ℂ (q i)) (hd : d ∈ cutBox k D)
    {n : ℕ} (hn : ∀ i, 0 < lin (a i) (b i) n) :
    cutTest a b M w χ d n = w n * ∏ i, quotientTest (χ i) (d i) (lin (a i) (b i) n) :=
  periodicProduct_eq (cutPeriod_pos hM hq hd)
    (fun i => ((quotient_weight (χ i) (mem_cutBox hd i).1).enlarge (cutPeriod_dvd M q d i)).1)
    _ hn

theorem cut_mass (χ : (i : Fin k) → DirichletCharacter ℂ (q i))
    (hf : ∀ i, MultiplicativeDisk (F i)) (D : ℕ) :
    ∑ d ∈ cutBox k D, ‖cutCoefficient χ F d‖ ≤ (D:ℝ)^(2*k) := by
  simp only [cutBox,cutCoefficient,norm_prod]
  rw [sum_prod_piFinset _ (fun i d => ‖charCoeff (χ i) (F i) d‖)]
  have h := prod_le_prod₀ (s:=univ) (fun i _ => sum_nonneg fun _ _ => norm_nonneg _)
    (fun i _ => coeff_mass (χ i) (hf i) D)
  simpa [pow_mul] using h

theorem cut_expand (hM : 0 < M) (hq : ∀ i, 0 < q i)
    (w v : ℕ → ℂ) (χ : (i : Fin k) → DirichletCharacter ℂ (q i)) (F : Fin k → ℕ → ℂ)
    (D : ℕ) {I : Finset ℕ} (hn : ∀ n ∈ I, ∀ i, 0 < lin (a i) (b i) n) :
    joint a b (fun i => charCut (χ i) D (F i)) (fun n => w n * v n) I =
      ∑ d ∈ cutBox k D, cutCoefficient χ F d * ∑ n ∈ I, cutTest a b M w χ d n * v n := by
  simp only [joint,charCut,mul_sum]
  rw [sum_comm (s:=cutBox k D)]
  refine sum_congr rfl fun n h => ?_
  rw [prod_univ_sum (κ:=fun _ : Fin k => ℕ) (fun _ => Ioc 0 D)
      (fun i d => charCoeff (χ i) (F i) d * quotientTest (χ i) d (lin (a i) (b i) n)),mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [cutTest_value hM hq w χ (D:=D) hd (hn _ h),prod_mul_distrib,cutCoefficient]
  ring

theorem period_budget (k M : ℕ) (A : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, (divCutoff X:ℝ)^(2*k) ≤ X^η ∧
      ∀ q : Fin k → ℕ, (∀ i, (q i:ℝ) ≤ (log X)^A) →
        ∀ d ∈ cutBox k (divCutoff X), (cutPeriod M q d:ℝ) ≤ X^η := by
  let u := η/(1+2*k)
  have hu : 0 < u := by unfold u; positivity
  filter_upwards [divCutoff_small hu,polylog_small A hu,
    (tendsto_rpow_atTop hu).eventually_ge_atTop M,eventually_ge_atTop 1] with X hd hq hM hx
  have hx₀ := zero_lt_one.trans_le hx
  have he : X^u * ((X^u)^2)^k = X^η := by
    rw [← pow_mul,← rpow_mul_natCast hx₀.le,← rpow_add hx₀]
    congr 1
    push_cast
    unfold u
    field_simp
  constructor
  · rw [← he,← pow_mul]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hd _).trans
      (le_mul_of_one_le_left (by positivity) (one_le_rpow hx hu.le))
  intro q hq' d he'
  rw [cutPeriod,Nat.cast_mul,Nat.cast_prod,← he]
  apply mul_le_mul hM _ (by positivity) (by positivity)
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (g:=fun _ => (X^u)^2) ?_).trans_eq (by simp)
  intro i _
  rw [Nat.cast_mul,sq]
  exact mul_le_mul ((Nat.cast_le.mpr (mem_cutBox he' i).2).trans hd) ((hq' i).trans hq)
    (by positivity) (by positivity)

end
end AffineElliott
end

-- AffineElliott.SpliceAverage
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable (s : GeneralSite) {X z : ℝ} {H : ℕ → ℂ} {W n d : ℕ}

theorem GeneralSite.splice_average (hw : (W:ℝ) ≤ z) (hz : z ≤ s.cutoff) (hy : s.cutoff ≤ X)
    (hn : 0 < n) (hd : 0 < d) (h : NoLargeSquare W n) (h' : NoLargeSquare W d)
    (H : ℕ → ℂ) :
    s.f (smooth W n) * finiteAvg (fun σ : PrimeSigns X =>
      (s.realize W σ).general.spliced z H n d) = s.spliced z H n d := by
  have e := s.average (splice_pos z hn hd) (h.splice h' _ hn hd) (hw.trans hz) hy
  rw [smooth_splice_low hw hn hd] at e
  simp only [spliced,finiteAvg_mul,← mul_assoc]
  exact congrArg (· * spliceTwist z H n d) e

theorem GeneralSite.splice_error (hw : (W:ℝ) ≤ z) (hz : z ≤ s.cutoff) (hy : s.cutoff ≤ X)
    (hn : 0 < n) (hd : 0 < d) (hH : Phase H) :
    ‖s.spliced z H n d - smallCap W s.f n * finiteAvg (fun σ : PrimeSigns X =>
      (s.realize W σ).general.spliced z H n d)‖ ≤
      (‖s.f (smooth W n) - smallCap W s.f n‖ + 2 * squareLoss W n) + 2 * squareLoss W d := by
  let A := finiteAvg fun σ : PrimeSigns X => (s.realize W σ).general.spliced z H n d
  have hA : ‖A‖ ≤ 1 := finiteAvg_bound fun σ =>
    (s.realize W σ).general.spliced_bound z hH hn hd
  by_cases h : NoLargeSquare W n ∧ NoLargeSquare W d
  · rw [← s.splice_average hw hz hy hn hd h.1 h.2 H,← sub_mul,norm_mul]
    simp only [squareLoss,h.1,h.2,ite_true,mul_zero,add_zero]
    exact mul_le_of_le_one_right (norm_nonneg _) hA
  have he : 1 ≤ squareLoss W n + squareLoss W d := by
    unfold squareLoss
    split_ifs <;> norm_num
    tauto
  have hg : ‖smallCap W s.f n * A‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hA).trans ((smallCap_weight W s.mult).2 _)
  apply (norm_sub_le _ _).trans
  change ‖s.spliced z H n d‖ + ‖smallCap W s.f n * A‖ ≤ _
  linarith [s.spliced_bound z hH hn hd,norm_nonneg (s.f (smooth W n)-smallCap W s.f n)]

theorem GeneralSite.approx_error (hW : 0 < W) (hx : 0 < X)
    (hw : (W:ℝ) ≤ z) (hz : z ≤ s.cutoff) (hy : s.cutoff ≤ X) (hn : 0 < n) (hH : Phase H) :
    ‖s.approx X z H n - withCap W s.f (fun σ : PrimeSigns X =>
      (s.realize W σ).approx X z H) n‖ ≤
      (‖s.f (smooth W n) - smallCap W s.f n‖ + 2 * squareLoss W n) + 2 / (W:ℝ) := by
  have he (σ : PrimeSigns X) : (s.realize W σ).approx X z H n =
      (∑ d ∈ Ioc 0 ⌊X⌋₊, (s.realize W σ).general.spliced z H n d) / X :=
    (s.realize W σ).general.approx_splice X hz hH hn
  rw [s.approx_splice X hz hH hn,withCap]
  simp_rw [he]
  rw [finiteAvg_div,finiteAvg_sum,← mul_div_assoc,mul_sum,← sub_div,← sum_sub_distrib,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,div_le_iff₀ hx]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun d hd => s.splice_error hw hz hy hn (mem_Ioc.mp hd).1 hH).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul, Nat.card_Ioc,Nat.sub_zero,← mul_sum,add_mul]
  have hf := Nat.floor_le hx.le
  refine add_le_add ?_ ?_
  · rw [mul_comm _ X]
    exact mul_le_mul_of_nonneg_right hf (add_nonneg (norm_nonneg _)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (squareLoss_nonneg W n)))
  exact (mul_le_mul_of_nonneg_left ((squareLoss_total hW ⌊X⌋₊).trans
    (div_le_div_of_nonneg_right hf (Nat.cast_nonneg W))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

theorem GeneralSite.approx_total (hW : 0 < W) (hx : 0 < X)
    (hw : (W:ℝ) ≤ z) (hz : z ≤ s.cutoff) (hy : s.cutoff ≤ X) (hH : Phase H) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖s.approx X z H n - withCap W s.f (fun σ : PrimeSigns X =>
      (s.realize W σ).approx X z H) n‖ ≤ 6 * N / (W:ℝ) := by
  apply (sum_le_sum fun n hn => s.approx_error hW hx hw hz hy (mem_Ioc.mp hn).1 hH).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,
    ← mul_sum]
  exact (add_le_add (add_le_add (smallCap_total s.mult hW N)
    (mul_le_mul_of_nonneg_left (squareLoss_total hW N) (by norm_num : (0:ℝ) ≤ 2)))
    le_rfl).trans_eq (by ring)

end
end AffineElliott
end
