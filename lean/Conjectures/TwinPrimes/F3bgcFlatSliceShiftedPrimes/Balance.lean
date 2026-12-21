import Conjectures.TwinPrimes.F3bgcFlatSliceShiftedPrimes.Selection

/-
SPDX-License-Identifier: Apache-2.0
Uniform harmonic estimates for the two Euler products.
-/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace SliceShift
open FlatThree

variable {n t w H z a b k j L : ℕ} {ζ : ℂ}

theorem prime_upper (hj : 1 ≤ j) :
    ((primeSet (M j)).card:ℝ)*j ≤ 3^j := by
  let S := primeSet (M j)
  let F : R := X^(3^j)-X
  have ht : (1:ℕ) < 3^j := one_lt_pow₀ (by decide) (by omega)
  have hd : F.natDegree = 3^j := by
    rw [show F = _ from rfl,natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
    rw [natDegree_X,natDegree_X_pow]
    exact ht
  have hn : F ≠ 0 := fun h => by rw [h,natDegree_zero] at hd; omega
  have hs : Primes S := fun _ hp => ⟨(mem_filter.mp hp).2,(mMem.mp (mem_filter.mp hp).1).1⟩
  have hdv : rad S ∣ F := by
    rw [hs.dvd hn]
    intro p hp
    obtain ⟨hi,hm⟩ := hs _ hp
    refine (fac_mem hn).mpr ⟨hi,hm,?_⟩
    have hh := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp
      (dvd_of_eq (mMem.mp (mem_filter.mp hp).1).2)
    rw [Nat.card_eq_fintype_card,ZMod.card] at hh
    exact hh
  have he := natDegree_le_of_dvd hdv hn
  rw [hs.deg,hd,len,sum_congr rfl (fun p (hp : p ∈ S) => (mMem.mp (mem_filter.mp hp).1).2),
    sum_const,Nat.nsmul_eq_mul] at he
  exact_mod_cast he

theorem split_Ioc (f : ℕ → ℝ) (ha : a ≤ k) (hb : k ≤ b) :
    ∑ j ∈ Ioc a b, f j = (∑ j ∈ Ioc a k, f j) + ∑ j ∈ Ioc k b, f j := by
  have he : Ioc a b = Ioc a k ∪ Ioc k b := by ext; simp only [mem_Ioc,mem_union]; omega
  have hd : Disjoint (Ioc a k) (Ioc k b) := by
    refine disjoint_left.mpr fun _ h h' => ?_
    exact (mem_Ioc.mp h').1.not_ge (mem_Ioc.mp h).2
  rw [he,sum_union hd]

theorem pow_near (hζ : ‖ζ‖ = 1) (j : ℕ) : ‖1-ζ^j‖ ≤ j*‖1-ζ‖ := by
  have he : ‖∑ i ∈ range j, ζ^i‖ ≤ (j:ℝ) := by
    refine (norm_sum_le ..).trans ?_
    simp [norm_pow,hζ]
  rw [norm_sub_rev,← geom_sum_mul,norm_mul,norm_sub_rev ζ]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

theorem pow_diff (hζ : ‖ζ‖ = 1) (j : ℕ) :
    ‖1-ζ^j‖^2 = 2-2*(ζ^j).re := by
  have he : ‖ζ^j‖ = 1 := by rw [norm_pow,hζ,one_pow]
  have hs := congrArg (fun t : ℝ => t^2) he
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.one_re,Complex.sub_im,
    Complex.one_im]
  change ‖ζ^j‖^2 = 1^2 at hs
  rw [Complex.sq_norm,Complex.normSq_apply] at hs
  linarith

theorem pow_far (hζ : ‖ζ‖ = 1) (j : ℕ) : ‖1-ζ^j‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans (by rw [norm_one,norm_pow,hζ,one_pow]; norm_num)

def trig (ζ : ℂ) (a b : ℕ) := ∑ j ∈ Ioc a b, ζ^j * (↑(j:ℝ)⁻¹ : ℂ)

theorem trig_step (ha : a ≤ b) :
    (1-ζ)*trig ζ a (b+1) + ζ^(b+2) * (↑((b+2:ℝ)⁻¹) : ℂ) =
      ((1-ζ)*trig ζ a b + ζ^(b+1) * (↑((b+1:ℝ)⁻¹) : ℂ)) +
      ζ^(b+2)*(↑((b+2:ℝ)⁻¹-(b+1:ℝ)⁻¹) : ℂ) := by
  rw [trig,sum_Ioc_succ_top ha,trig,Complex.ofReal_sub]
  push_cast
  rw [show b+2 = (b+1)+1 by omega,pow_succ ζ (b+1)]
  ring

theorem trig_aux (hζ : ‖ζ‖ = 1) (ha : a ≤ b) :
    ‖(1-ζ)*trig ζ a b + ζ^(b+1) * (↑((b+1:ℝ)⁻¹) : ℂ)‖ ≤
      2*(a+1:ℝ)⁻¹ - (b+1:ℝ)⁻¹ := by
  induction b,ha using Nat.le_induction with
  | base =>
    rw [trig,Ioc_self,sum_empty,mul_zero,zero_add,norm_mul,norm_pow,hζ,one_pow,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith
  | succ b hab ih =>
    rw [Nat.cast_succ,show (b:ℝ)+1+1 = b+2 by ring,show b+1+1 = b+2 by omega,trig_step hab]
    refine (norm_add_le ..).trans ((add_le_add_left ih _).trans ?_)
    have hh : (b+2:ℝ)⁻¹ ≤ (b+1:ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    rw [norm_mul,norm_pow,hζ,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hh)]
    linarith

theorem trig_bound (hζ : ‖ζ‖ = 1) (ha : a ≤ b) :
    ‖1-ζ‖ * ‖trig ζ a b‖ ≤ 2*(a+1:ℝ)⁻¹ := by
  let u := ζ^(b+1)*(↑((b+1:ℝ)⁻¹) : ℂ)
  rw [← norm_mul,← add_sub_cancel_right ((1-ζ)*trig ζ a b) u]
  refine (norm_sub_le ..).trans ((add_le_add_left (trig_aux hζ ha) _).trans ?_)
  unfold u
  rw [norm_mul,norm_pow,hζ,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  linarith

theorem trig_re (ζ : ℂ) (a b : ℕ) :
    (trig ζ a b).re = ∑ j ∈ Ioc a b, (ζ^j).re / j := by
  rw [trig,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,div_eq_mul_inv]

theorem cos_early (hζ : ‖ζ‖ = 1) (h : (b:ℝ)*‖1-ζ‖ ≤ 1) :
    0 ≤ ∑ j ∈ Ioc a b, (ζ^j).re / j := by
  refine sum_nonneg fun j hj => div_nonneg ?_ (Nat.cast_nonneg _)
  have ht := (pow_near hζ j).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Ioc.mp hj).2) (norm_nonneg _)).trans h)
  have he := (Complex.re_le_norm (1-ζ^j)).trans ht
  rw [Complex.sub_re,Complex.one_re] at he
  linarith

theorem cos_late (hζ : ‖ζ‖ = 1) (ha : a ≤ b) (h : 1 ≤ (a+1:ℝ)*‖1-ζ‖) :
    -2 ≤ ∑ j ∈ Ioc a b, (ζ^j).re / j := by
  rw [← trig_re]
  have hh : ‖trig ζ a b‖ ≤ 2 := by
    have he := mul_le_mul_of_nonneg_left (trig_bound hζ ha) (show 0 ≤ (a:ℝ)+1 by positivity)
    rw [← mul_assoc,mul_left_comm ((a:ℝ)+1) 2,mul_inv_cancel₀ (by positivity)] at he
    exact (le_mul_of_one_le_left (norm_nonneg _) h).trans (he.trans (by simp))
  exact (abs_le.mp ((Complex.abs_re_le_norm _).trans hh)).1

theorem cos_lower (hζ : ‖ζ‖ = 1) (a b : ℕ) :
    -2 ≤ ∑ j ∈ Ioc a b, (ζ^j).re / j := by
  by_cases ha : b ≤ a
  · rw [Ioc_eq_empty_of_le ha,sum_empty]; norm_num
  by_cases hb : (b:ℝ)*‖1-ζ‖ ≤ 1
  · exact (by norm_num : (-2:ℝ) ≤ 0).trans (cos_early hζ hb)
  by_cases he : 1 ≤ (a+1:ℝ)*‖1-ζ‖
  · exact cos_late hζ (by omega) he
  have hp : 0 < ‖1-ζ‖ := lt_of_le_of_ne (norm_nonneg _) fun h => by rw [← h,mul_zero] at hb; norm_num at hb
  let k := ⌊‖1-ζ‖⁻¹⌋₊
  have h₁ : (k:ℝ)*‖1-ζ‖ ≤ 1 := by
    rw [← le_div_iff₀ hp,one_div]; exact Nat.floor_le (by positivity)
  have h₂ : 1 ≤ (k+1:ℝ)*‖1-ζ‖ := by
    rw [← div_le_iff₀ hp,one_div]; exact (Nat.lt_floor_add_one _).le
  have hak : a ≤ k := by
    have h' := (mul_lt_mul_iff_left₀ hp).mp ((lt_of_not_ge he).trans_le h₂)
    exact_mod_cast (by linarith : (a:ℝ) ≤ k)
  have hkb : k ≤ b := by
    exact_mod_cast ((mul_lt_mul_iff_left₀ hp).mp (h₁.trans_lt (lt_of_not_ge hb))).le
  rw [split_Ioc _ hak hkb]
  exact le_add_of_nonneg_of_le (cos_early hζ h₁) (cos_late hζ hkb h₂)

theorem harmonic_block (b : ℕ) :
    ∑ j ∈ Ioc 0 b, (j:ℝ)⁻¹ = (harmonic b:ℝ) := by
  have he : Ioc 0 b = Icc 1 b := by ext; simp only [mem_Ioc,mem_Icc]; omega
  rw [he,harmonic_eq_sum_Icc]
  push_cast
  rfl

theorem harmonic_tail (ha : a ≤ b) :
    ∑ j ∈ Ioc a b, (j:ℝ)⁻¹ ≤ 1+Real.log b-Real.log ((a:ℝ)+1) := by
  have he := split_Ioc (fun j => (j:ℝ)⁻¹) (Nat.zero_le a) ha
  rw [harmonic_block,harmonic_block] at he
  have h₁ := log_add_one_le_harmonic a
  push_cast at h₁
  linarith [harmonic_le_one_add_log b]

theorem cut_ratio (h : Scale n t w H) (hz : z ≤ t) (hL : 1 ≤ L) :
    ((2*z:ℕ):ℝ) ≤ (((w/L:ℕ):ℝ)+1) * (4*L*(H:ℝ)^12) := by
  have hi := Nat.lt_mul_div_succ w hL
  have he : 2*z ≤ (w/L+1)*(4*L*H^12) := by
    calc
      _ ≤ 2*n := by have := h.low; omega
      _ ≤ 4*(w*H^12) := by have := h.wh; omega
      _ ≤ 4*((L*(w/L+1))*H^12) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi.le)
      _ = _ := by ring
  exact_mod_cast he

theorem harmonic_large (h : Scale n t w H) (hz : z ≤ t) (hz' : 1 ≤ z) (hL : 1 ≤ L) :
    ∑ j ∈ Ioc (w/L) (2*z), (j:ℝ)⁻¹ ≤ 5+Real.log L+12*Real.log H := by
  have h₁ : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h₂ : (1:ℝ) ≤ H := by exact_mod_cast h.hp
  have h₃ : (0:ℝ) < ((2*z:ℕ):ℝ) := by positivity
  by_cases hm : w/L ≤ 2*z
  · refine (harmonic_tail hm).trans ?_
    have hl := Real.log_le_log h₃ (cut_ratio h hz hL)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hl
    norm_num at hl ⊢
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  rw [Ioc_eq_empty_of_le (le_of_not_ge hm),sum_empty]
  linarith [Real.log_nonneg h₁,Real.log_nonneg h₂]

def first (w L j : ℕ) : ℝ := (4/3)*min 1 ((L:ℝ)*j/w)
def second (w L : ℕ) (ζ : ℂ) (j : ℕ) : ℝ := ‖1-ζ^j‖^2 / first w L j

theorem first_pos (hw : 1 ≤ w) (hL : 1 ≤ L) (hj : 1 ≤ j) : 0 < first w L j := by
  unfold first
  positivity

theorem first_hi (w L j : ℕ) : first w L j ≤ 3 :=
  (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 4/3) (min_le_left ..)).trans (by norm_num)

theorem first_large (hw : 1 ≤ w) (hL : 1 ≤ L) (hj : w/L < j) : first w L j = 4/3 := by
  have he : (1:ℝ) ≤ (L:ℝ)*j/w := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hL |>.mp hj).le.trans_eq (mul_comm _ _)
  rw [first,min_eq_left he,mul_one]

theorem first_small (hw : 1 ≤ w) (hj : j ≤ w/L) : first w L j = 4/3*((L:ℝ)*j/w) := by
  have he : (L:ℝ)*j/w ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (Nat.mul_le_mul_left L hj).trans (Nat.mul_div_le _ _)
  rw [first,min_eq_right he]

theorem second_nonneg (w L : ℕ) (ζ : ℂ) (j : ℕ) : 0 ≤ second w L ζ j := by
  unfold second first
  positivity

theorem second_large (hw : 1 ≤ w) (hL : 1 ≤ L) (hζ : ‖ζ‖ = 1) (hj : w/L < j) :
    second w L ζ j = 3/2*(1-(ζ^j).re) := by
  rw [second,first_large hw hL hj,pow_diff hζ]
  ring

theorem second_small (hw : 1 ≤ w) (hL : 1 ≤ L) (hζ : ‖ζ‖ = 1)
    (hδ : w*‖1-ζ‖ ≤ L) (hj : j ≤ w/L) (hj' : 1 ≤ j) :
    second w L ζ j ≤ (L:ℝ)*j/w := by
  have h₁ : ‖1-ζ^j‖ ≤ (L:ℝ)*j/w := by
    refine (pow_near hζ j).trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg (α := ℝ) j)]
  rw [second,div_le_iff₀ (first_pos hw hL hj'),first_small hw hj]
  have he := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  linarith [sq_nonneg ((L:ℝ)*j/w)]

theorem second_hi (hw : 1 ≤ w) (hL : 1 ≤ L) (hζ : ‖ζ‖ = 1)
    (hδ : w*‖1-ζ‖ ≤ L) (hj' : 1 ≤ j) : second w L ζ j ≤ 3 := by
  by_cases hj : j ≤ w/L
  · have he := second_small hw hL hζ hδ hj hj'
    have hh := first_hi w L j
    rw [first_small hw hj] at hh
    linarith
  rw [second,first_large hw hL (lt_of_not_ge hj)]
  linarith [pow_le_pow_left₀ (norm_nonneg _) (pow_far hζ j) 2]

theorem early_sum (hw : 1 ≤ w) (L b : ℕ) (f : ℕ → ℝ)
    (hf : ∀ j, 1 ≤ j → j ≤ w/L → f j ≤ 2*((L:ℝ)*j/w)) :
    ∑ j ∈ Ioc 0 b, f j / j ≤ 2 + ∑ j ∈ Ioc (w/L) b, f j / j := by
  have h₀ : ∑ j ∈ Ioc 0 (min b (w/L)), f j / j ≤ 2 := by
    refine (sum_le_card_nsmul _ _ (2*L/(w:ℝ)) ?_).trans ?_
    · intro j hj
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj
      rw [div_le_iff₀ (by positivity)]
      exact (hf j h₁ (h₂.trans (min_le_right ..))).trans (le_of_eq (by ring))
    rw [nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hh : ((min b (w/L):ℕ):ℝ)*L ≤ w := by
      exact_mod_cast (Nat.mul_le_mul_right L (min_le_right b (w/L))).trans (Nat.div_mul_le_self w L)
    linarith
  rcases le_total (w/L) b with h|h
  · rw [min_eq_right h] at h₀
    rw [split_Ioc _ (Nat.zero_le (w/L)) h]
    exact add_le_add_left h₀ _
  · rw [min_eq_left h] at h₀
    rw [Ioc_eq_empty_of_le h,sum_empty,add_zero]
    exact h₀

theorem first_sum (h : Scale n t w H) (hz : z ≤ t) (hz' : 1 ≤ z) (hL : 1 ≤ L) :
    ∑ j ∈ Ioc 0 (2*z), first w L j / j ≤ 20+2*Real.log L+16*Real.log H := by
  refine (early_sum h.wp L _ _ (fun j _ hj => by
    rw [first_small h.wp hj]; linarith [show (0:ℝ) ≤ (L:ℝ)*j/w by positivity])).trans ?_
  have he (j : ℕ) (hj : j ∈ Ioc (w/L) (2*z)) :
      first w L j / j = (4/3:ℝ)*(j:ℝ)⁻¹ := by
    rw [first_large h.wp hL (mem_Ioc.mp hj).1,div_eq_mul_inv]
  rw [sum_congr rfl he,← mul_sum]
  linarith [harmonic_large h hz hz' hL,Real.log_nonneg (show (1:ℝ) ≤ L by exact_mod_cast hL)]

theorem second_sum (h : Scale n t w H) (hz : z ≤ t) (hz' : 1 ≤ z) (hL : 1 ≤ L)
    (hζ : ‖ζ‖ = 1) (hδ : w*‖1-ζ‖ ≤ L) :
    ∑ j ∈ Ioc 0 (2*z), second w L ζ j / j ≤ 20+2*Real.log L+18*Real.log H := by
  refine (early_sum h.wp L _ _ (fun j hj' hj =>
    (second_small h.wp hL hζ hδ hj hj').trans (by
      linarith [show (0:ℝ) ≤ (L:ℝ)*j/w by positivity]))).trans ?_
  have he (j : ℕ) (hj : j ∈ Ioc (w/L) (2*z)) :
      second w L ζ j / j = 3/2*((j:ℝ)⁻¹-(ζ^j).re/j) := by
    rw [second_large h.wp hL hζ (mem_Ioc.mp hj).1]
    ring
  rw [sum_congr rfl he,← mul_sum,sum_sub_distrib]
  linarith [harmonic_large h hz hz' hL,cos_lower hζ (w/L) (2*z),
    Real.log_nonneg (show (1:ℝ) ≤ L by exact_mod_cast hL)]

end SliceShift
end

/-
SPDX-License-Identifier: Apache-2.0
Products over small prime factors. The extra factors from the
finite sieve and the exponential tilt contribute a bounded amount
to the logarithm, uniformly in the scale.
-/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace SliceShift
open FlatThree
open FqtBezoutUnitsAndProgressionAvgAux (irreducible_natDegree_pos)

variable {n t w H z L j r : ℕ} {ζ : ℂ} {f : ℕ → ℝ} {S : Factors}

theorem exp_extra {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) (hy : 0 ≤ y) :
    Real.exp x*(1+y) ≤ 1+9*(x+y) := by
  have h₁ : Real.exp x ≤ 9 := by
    refine (Real.exp_le_exp.mpr hx').trans ?_
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hx,mul_le_mul_of_nonneg_right h₁ hy]

def localWeight (z j : ℕ) := Real.exp ((j:ℝ)/z)*(1+((3:ℝ)^j)⁻¹)
def localTerm (z : ℕ) (f : ℕ → ℝ) (j : ℕ) := ((3:ℝ)^j)⁻¹ * (localWeight z j * f j)

theorem local_pos (z j : ℕ) : 0 < localWeight z j := by unfold localWeight; positivity

theorem local_term_nn (z : ℕ) (hf : 0 ≤ f j) : 0 ≤ localTerm z f j := by
  have := local_pos z j
  unfold localTerm
  positivity

theorem local_bound (hz : 1 ≤ z) (hj : 1 ≤ j) (hj' : j ≤ 2*z) (hf : 0 ≤ f j) (hf' : f j ≤ 3) :
    ((primeSet (M j)).card:ℝ) * localTerm z f j ≤
      f j / j + 27*((z:ℝ)⁻¹ + (3:ℝ)⁻¹^j) := by
  have hp : ((primeSet (M j)).card:ℝ)*((3:ℝ)^j)⁻¹ ≤ (j:ℝ)⁻¹ := by
    rw [← one_div (j:ℝ),← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact prime_upper hj
  have he : (j:ℝ)/z ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hj')
  have ht := exp_extra (by positivity) he (show 0 ≤ ((3:ℝ)^j)⁻¹ by positivity)
  have hn := local_pos z j
  rw [localTerm,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hp (mul_nonneg hn.le hf)).trans ?_
  have h : localWeight z j*f j ≤ f j + 27*((j:ℝ)/z + ((3:ℝ)^j)⁻¹) := by
    unfold localWeight
    have h₁ := mul_le_mul_of_nonneg_right ht hf
    have h₂ := mul_le_mul_of_nonneg_right hf' (show 0 ≤ (j:ℝ)/z+((3:ℝ)^j)⁻¹ by positivity)
    linarith only [h₁,h₂]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (j:ℝ)⁻¹)).trans ?_
  have hi : (j:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj)
  have heq : (j:ℝ)⁻¹*((j:ℝ)/z) = (z:ℝ)⁻¹ := by field_simp
  rw [inv_pow]
  simp only [div_eq_mul_inv] at heq ⊢
  linarith only [heq,mul_le_of_le_one_left (show 0 ≤ ((3:ℝ)^j)⁻¹ by positivity) hi]

theorem prime_sum_eq (z : ℕ) (g : ℕ → ℝ) :
    ∑ p ∈ basis z, g p.natDegree =
      ∑ j ∈ Ioc 0 z, ((primeSet (M j)).card:ℝ)*g j := by
  have hm (p : R) (hp : p ∈ basis z) : p.natDegree ∈ Ioc 0 z :=
    mem_Ioc.mpr ⟨irreducible_natDegree_pos (basis_mem.mp hp).1,(basis_mem.mp hp).2.2⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun j hj => ?_
  have he : ((basis z).filter fun p => p.natDegree = j) = primeSet (M j) := by
    ext p
    rw [mem_filter,basis_mem,primeSet,mem_filter,mMem]
    exact ⟨fun h => ⟨⟨h.1.2.1,h.2⟩,h.1.1⟩,fun h =>
      ⟨⟨h.2,h.1.1,h.1.2.le.trans (mem_Ioc.mp hj).2⟩,h.1.2⟩⟩
  rw [he,sum_congr rfl (fun p (hp : p ∈ primeSet (M j)) =>
    congrArg g (mMem.mp (mem_filter.mp hp).1).2),sum_const,nsmul_eq_mul]

theorem small_extra (hz : 1 ≤ z) :
    ∑ j ∈ Ioc 0 (2*z), ((z:ℝ)⁻¹ + (3:ℝ)⁻¹^j) ≤ 4 := by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,
    Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_inv_cancel₀ (by positivity)]
  have h : Ioc 0 (2*z) ⊆ range (2*z+1) := fun _ h =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp h).2)
  exact (add_le_add le_rfl ((sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)).trans
    (geom_third _))).trans (by norm_num)

theorem euler_log (hz : 1 ≤ z) (hf : ∀ j, 1 ≤ j → 0 ≤ f j ∧ f j ≤ 3)
    (hb : ∑ j ∈ Ioc 0 (2*z), f j / j ≤ 20+2*Real.log L+r*Real.log H) :
    ∑ p ∈ basis (2*z), localTerm z f p.natDegree ≤
      200+2*Real.log L+r*Real.log H := by
  rw [prime_sum_eq]
  refine (sum_le_sum fun j hj => local_bound hz (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2
    (hf j (mem_Ioc.mp hj).1).1 (hf j (mem_Ioc.mp hj).1).2).trans ?_
  rw [sum_add_distrib,← mul_sum]
  linarith only [hb,small_extra hz]

def byFactor (f : ℕ → ℝ) (S : Factors) := ∏ p ∈ S, f p.natDegree

theorem local_prod (z : ℕ) (f : ℕ → ℝ) (S : Factors) :
    density z S*byFactor f S = ∏ p ∈ S, localTerm z f p.natDegree := by
  have he : tilt z S = ∏ p ∈ S, Real.exp ((p.natDegree:ℝ)/z) := by
    rw [← Real.exp_sum,← sum_div,tilt,len,Nat.cast_sum]
  unfold density byFactor localTerm localWeight
  rw [mass_prod,he,loss,prod_mul_distrib,prod_mul_distrib,prod_mul_distrib]
  unfold atom
  ring

theorem euler_sum (hf : ∀ j, 1 ≤ j → 0 ≤ f j) (z t : ℕ) :
    ∑ S ∈ selSet z t, density z S * byFactor f S ≤
      Real.exp (∑ p ∈ basis (2*z), localTerm z f p.natDegree) := by
  have hn (p : R) (hp : p ∈ basis (2*z)) : 0 ≤ localTerm z f p.natDegree :=
    local_term_nn z (hf _ (irreducible_natDegree_pos (basis_mem.mp hp).1))
  rw [Real.exp_sum,sum_congr rfl (fun S _ => local_prod z f S)]
  refine le_trans ?_ (prod_le_prod₀ (fun p hp => add_nonneg zero_le_one (hn _ hp))
    (fun _ _ => show 1+_ ≤ Real.exp _ from (add_comm ..).le.trans (Real.add_one_le_exp _)))
  rw [prod_one_add]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun s hs _ => prod_nonneg fun p hp => hn _ (mem_powerset.mp hs hp))

def ec := Real.exp 200
theorem ec_pos : 0 < ec := Real.exp_pos _

theorem euler_bound (hz : 1 ≤ z) (hL : 1 ≤ L) (hH : 1 ≤ H) (t : ℕ)
    (hf : ∀ j, 1 ≤ j → 0 ≤ f j ∧ f j ≤ 3)
    (hb : ∑ j ∈ Ioc 0 (2*z), f j / j ≤ 20+2*Real.log L+r*Real.log H) :
    ∑ S ∈ selSet z t, density z S * byFactor f S ≤ ec*(L:ℝ)^2*(H:ℝ)^r := by
  refine (euler_sum (fun j hj => (hf j hj).1) z t).trans
    ((Real.exp_le_exp.mpr (euler_log hz hf hb)).trans ?_)
  rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by positivity),
    show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (by positivity)]
  exact le_rfl

theorem euler_first (h : Scale n t w H) (hz : z ≤ t) (hz' : 1 ≤ z) (hL : 1 ≤ L) :
    ∑ S ∈ selSet z t, density z S * byFactor (first w L) S ≤ ec*(L:ℝ)^2*(H:ℝ)^16 := by
  apply euler_bound hz' hL h.hp t (fun j hj => ⟨(first_pos h.wp hL hj).le,first_hi ..⟩)
  norm_num
  exact first_sum h hz hz' hL

theorem euler_second (h : Scale n t w H) (hz : z ≤ t) (hz' : 1 ≤ z) (hL : 1 ≤ L)
    (hζ : ‖ζ‖ = 1) (hδ : w*‖1-ζ‖ ≤ L) :
    ∑ S ∈ selSet z t, density z S * byFactor (second w L ζ) S ≤ ec*(L:ℝ)^2*(H:ℝ)^18 := by
  apply euler_bound hz' hL h.hp t (fun j hj => ⟨second_nonneg ..,second_hi h.wp hL hζ hδ hj⟩)
  norm_num
  exact second_sum h hz hz' hL hζ hδ

end SliceShift
end

/-
SPDX-License-Identifier: Apache-2.0
Parseval for real data and the two multipliers on a finite cycle.
-/
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace SliceShift
open FlatThree

variable {N : ℕ} [NeZero N] {w r n H t j : ℕ} {ζ : ℂ} {S : Factors}

def transform (f : ZMod N → ℝ) := ZMod.dft (fun x => (f x:ℂ))

theorem transform_eq (f : ZMod N → ℝ) (k : ZMod N) :
    transform f k = ∑ x : ZMod N, ZMod.stdAddChar (-(x*k)) * (f x:ℂ) := by
  rw [transform,ZMod.dft_apply]
  rfl

theorem transform_conj (f : ZMod N → ℝ) (k : ZMod N) :
    conj (transform f k) = ∑ x : ZMod N, ZMod.stdAddChar (-(k*(-x))) * (f x:ℂ) := by
  rw [transform_eq,map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_mul,Complex.conj_ofReal,← AddChar.map_neg_eq_conj,neg_neg,mul_neg,neg_neg,mul_comm x]

theorem transform_twice (f : ZMod N → ℝ) (x : ZMod N) :
    ∑ k : ZMod N, ZMod.stdAddChar (-(k*(-x))) * transform f k = (N:ℂ)*f x := by
  have he := congrFun (ZMod.dft_dft (fun x => (f x:ℂ))) (-x)
  rw [ZMod.dft_apply] at he
  simp only [neg_neg,smul_eq_mul] at he
  exact he

theorem transform_parseval (f : ZMod N → ℝ) :
    ∑ k : ZMod N, ‖transform f k‖^2 = (N:ℝ)*∑ x, (f x)^2 := by
  apply Complex.ofReal_injective
  have he (k : ZMod N) : (↑(‖transform f k‖^2) : ℂ) = transform f k * conj (transform f k) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_sum]
  simp only [he,transform_conj,mul_sum]
  rw [sum_comm,← mul_sum (f := fun x => (f x)^2),Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = (∑ k : ZMod N, ZMod.stdAddChar (-(k*(-x))) * transform f k) * (f x:ℂ) := by
      rw [sum_mul]
      exact sum_congr rfl fun k _ => by ring
    _ = _ := by rw [transform_twice,Complex.ofReal_pow]; ring

theorem transform_translate (f : ZMod N → ℝ) (k : ZMod N) (b : ℕ) :
    transform (fun x => f (x+(b:ZMod N))) k = ZMod.stdAddChar k ^ b * transform f k := by
  rw [transform_eq,transform_eq,mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight (b : ZMod N))
  intro x
  change ZMod.stdAddChar (-(x*k)) * (f (x+(b:ZMod N)):ℂ) =
    ZMod.stdAddChar k ^ b * (ZMod.stdAddChar (-((x+(b:ZMod N))*k)) * (f (x+(b:ZMod N)):ℂ))
  rw [← mul_assoc,← AddChar.map_nsmul_eq_pow,← AddChar.map_add_eq_mul,nsmul_eq_mul,
    show (b:ZMod N)*k + -((x+b)*k) = -(x*k) by ring]

def averageBox {X : Type} [AddMonoidWithOne X] (w : ℕ) (f : X → ℝ) (x : X) :=
  (∑ b ∈ range w, f (x+b)) / w

def smooth {X : Type} [AddMonoidWithOne X] (w : ℕ) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => f
  | r+1 => averageBox w (smooth w f r)

def windowChar (w : ℕ) (ζ : ℂ) := (∑ b ∈ range w, ζ^b)/(w:ℂ)

theorem transform_box (w : ℕ) (f : ZMod N → ℝ) (k : ZMod N) :
    transform (averageBox w f) k = windowChar w (ZMod.stdAddChar k) * transform f k := by
  rw [transform_eq,windowChar,div_mul_eq_mul_div,sum_mul]
  simp only [averageBox,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,mul_div_assoc',
    mul_sum,← sum_div]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun b _ => (transform_eq (fun x => f (x+(b:ZMod N))) k).symm.trans (transform_translate f k b)

theorem transform_smooth (w r : ℕ) (f : ZMod N → ℝ) (k : ZMod N) :
    transform (smooth w f r) k = windowChar w (ZMod.stdAddChar k)^r * transform f k := by
  induction r with
  | zero => rw [smooth,pow_zero,one_mul]
  | succ r ih => rw [smooth,transform_box,ih,pow_succ',mul_assoc]

def shiftSum {X : Type} [AddMonoidWithOne X] (f : X → ℝ) (S : Factors) (x : X) :=
  ∑ a ∈ S.powerset, sign a * f (x+len a)

def multChar (S : Factors) (ζ : ℂ) := ∏ p ∈ S, (1-ζ^p.natDegree)

theorem multChar_expand (S : Factors) (ζ : ℂ) :
    multChar S ζ = ∑ a ∈ S.powerset, (sign a:ℂ)*ζ^len a := by
  have he (p : R) : 1-ζ^p.natDegree = 1+(-ζ^p.natDegree) := sub_eq_add_neg ..
  unfold multChar
  simp only [he]
  rw [prod_one_add]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_neg,prod_pow_eq_pow_sum,sign,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,len]

theorem transform_diff (f : ZMod N → ℝ) (k : ZMod N) (S : Factors) :
    transform (shiftSum f S) k = multChar S (ZMod.stdAddChar k)*transform f k := by
  rw [transform_eq,multChar_expand,sum_mul]
  simp only [shiftSum,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_assoc,← transform_translate,transform_eq,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem norm_window (hw : 1 ≤ w) (hζ : ‖ζ‖ = 1) : ‖windowChar w ζ‖ ≤ 1 := by
  rw [windowChar,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
  exact (norm_sum_le ..).trans (by simp [norm_pow,hζ])

theorem norm_window_decay (hw : 1 ≤ w) (hζ : ‖ζ‖ = 1) :
    (1+w*‖1-ζ‖)*‖windowChar w ζ‖ ≤ 3 := by
  have he : w*‖1-ζ‖ * ‖windowChar w ζ‖ ≤ 2 := by
    rw [windowChar,norm_div,Complex.norm_natCast,← mul_div_assoc,mul_assoc,
      mul_div_cancel_left₀ _ (by positivity),mul_comm,norm_sub_rev 1 ζ,← norm_mul,geom_sum_mul,
      norm_sub_rev]
    exact pow_far hζ _
  linarith [norm_window hw hζ]

theorem multChar_sq (S : Factors) (ζ : ℂ) :
    ‖multChar S ζ‖^2 = ∏ p ∈ S, ‖1-ζ^p.natDegree‖^2 := by
  rw [multChar,norm_prod,prod_pow]

theorem byFactor_pos (h : Primes S) (hw : 1 ≤ w) {L : ℕ} (hL : 1 ≤ L) :
    0 < byFactor (first w L) S :=
  prod_pos fun _ hp => first_pos hw hL
    (FqtBezoutUnitsAndProgressionAvgAux.irreducible_natDegree_pos (h _ hp).1)

theorem multChar_factor (S : Factors) (w L : ℕ) (ζ : ℂ) :
    ‖multChar S ζ‖^2 / byFactor (first w L) S = byFactor (second w L ζ) S := by
  rw [multChar_sq,byFactor,byFactor,← prod_div_distrib]
  rfl

def base (n w i : ℕ) : ℝ :=
  if n/3 ≤ i+w ∧ i ≤ n/3+5*w then (i:ℝ)-(↑(n/3:ℕ):ℝ) else 0

def cutoff (n w : ℕ) := smooth w (base n w) 4
def offset (w : ℕ) := (∑ i ∈ range w, (i:ℝ)) / w

theorem base_bound (n w i : ℕ) : |base n w i| ≤ 5*(w:ℝ) := by
  unfold base
  split
  · rename_i h
    have h₁ : ((n/3:ℕ):ℝ) ≤ (i:ℝ)+w := by exact_mod_cast h.1
    have h₂ : (i:ℝ) ≤ ((n/3:ℕ):ℝ)+5*w := by exact_mod_cast h.2
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_zero]
    positivity

theorem smooth_bound {X : Type} [AddMonoidWithOne X] {f : X → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) (hw : 1 ≤ w) (r : ℕ) (x : X) : |smooth w f r x| ≤ M := by
  induction r generalizing x with
  | zero => exact hf x
  | succ r ih =>
    rw [smooth,averageBox,abs_div,abs_of_pos (by positivity : (0:ℝ) < w),div_le_iff₀ (by positivity)]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ M (fun _ _ => ih _)).trans ?_)
    rw [nsmul_eq_mul,card_range,mul_comm]

theorem smooth_support (n w r i : ℕ) (h : smooth w (base n w) r i ≠ 0) :
    n/3 ≤ i+(r+1)*w ∧ i ≤ n/3+5*w := by
  induction r generalizing i with
  | zero =>
    simp only [smooth,base,zero_add,one_mul] at h ⊢
    exact of_not_not fun hn => h (ite_eq_right hn)
  | succ r ih =>
    have hh : ∃ b ∈ range w, smooth w (base n w) r (i+b) ≠ 0 := by
      by_contra! hh
      simp only [smooth,averageBox,Nat.cast_id,sum_eq_zero hh,zero_div] at h
      exact h rfl
    obtain ⟨b,hb,he⟩ := hh
    have := mem_range.mp hb
    have := ih _ he
    rw [Nat.add_mul (r+1) 1,one_mul]
    omega

theorem localized (h : Scale n t w H) : Localized n w (cutoff n w) := by
  refine ⟨fun i => (smooth_bound (base_bound n w) h.wp 4 i).trans ?_,fun i hi =>
    smooth_support n w 4 i hi⟩
  exact_mod_cast (show 5*w ≤ n+1 by have := h.wt; have := h.low; omega)

theorem smooth_affine (hw : 1 ≤ w) (n r i : ℕ) (hl : n/3 ≤ i+w)
    (hr : i+r*w ≤ n/3+5*w) :
    smooth w (base n w) r i = (i:ℝ)-((n/3:ℕ):ℝ)+r*offset w := by
  induction r generalizing i with
  | zero =>
    rw [smooth,base,ite_eq_left ⟨hl,by omega⟩,Nat.cast_zero,zero_mul,add_zero]
  | succ r ih =>
    have he (b : ℕ) (hb : b ∈ range w) :
        smooth w (base n w) r (i+b) = (i:ℝ)-((n/3:ℕ):ℝ)+r*offset w+b := by
      rw [ih (i+b) (by omega) (by rw [Nat.succ_mul] at hr; have := mem_range.mp hb; omega),Nat.cast_add]
      ring
    simp only [smooth,averageBox,Nat.cast_id]
    rw [sum_congr rfl he,sum_add_distrib,sum_const,nsmul_eq_mul,
      card_range,Nat.cast_succ,add_div,mul_div_cancel_left₀ _ (by positivity)]
    unfold offset
    ring

theorem cutoff_line (hw : 1 ≤ w) (hl : n/3 ≤ j+w) (hr : j ≤ n/3+w) :
    cutoff n w j = (j:ℝ)-((n/3:ℕ):ℝ)+4*offset w := by
  rw [cutoff,smooth_affine hw n 4 j hl (by omega)]
  norm_num

theorem offset_bound (hw : 1 ≤ w) : 0 ≤ offset w ∧ offset w ≤ w := by
  refine ⟨by unfold offset; positivity,?_⟩
  rw [offset,div_le_iff₀ (by positivity)]
  refine (sum_le_card_nsmul _ _ (w:ℝ) (fun _ h => Nat.cast_le.mpr (mem_range.mp h).le)).trans ?_
  rw [nsmul_eq_mul,card_range]

def cycleBase (n w : ℕ) (x : ZMod N) := base n w x.val

omit [NeZero N] in
theorem cycle_agree (n w r j : ℕ) (h : j+r*w < N) :
    smooth w (cycleBase n w) r (j:ZMod N) = smooth w (base n w) r j := by
  induction r generalizing j with
  | zero =>
    rw [smooth,smooth,cycleBase,ZMod.val_natCast_of_lt (by omega)]
  | succ r ih =>
    rw [smooth,smooth,averageBox,averageBox]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    rw [← Nat.cast_add]
    exact ih _ (by rw [Nat.succ_mul] at h; have := mem_range.mp hb; omega)

theorem cycle_diff (h : Scale n t w H) (hs : len S ≤ 10*t) (hj : j ≤ n) :
    diff (cutoff n w) S j =
      shiftSum (smooth w (cycleBase n w) 4) S (j:ZMod (2*n+1)) := by
  unfold diff shiftSum cutoff
  refine sum_congr rfl fun a ha => ?_
  rw [← Nat.cast_add,cycle_agree n w 4 _ (by
    have := (len_mono (mem_powerset.mp ha)).trans hs
    have := h.wt
    have := h.low
    omega)]

theorem cycle_base_sum (n : ℕ) (hw : 1 ≤ w) (N : ℕ) [NeZero N] :
    ∑ x : ZMod N, (cycleBase n w x)^2 ≤ 200*(w:ℝ)^3 := by
  let s := univ.filter fun x : ZMod N => cycleBase n w x ≠ 0
  have ht : s.card ≤ 7*w := by
    refine (card_le_card_of_injOn ZMod.val (t := Icc (n/3-w) (n/3+5*w))
      ?_ (ZMod.val_injective N).injOn).trans ?_
    · intro x hx
      have hh := (mem_filter.mp hx).2
      have he : n/3 ≤ x.val+w ∧ x.val ≤ n/3+5*w := by
        by_contra hn
        exact hh (ite_eq_right hn)
      exact mem_Icc.mpr ⟨by omega,he.2⟩
    rw [Nat.card_Icc]
    omega
  rw [← sum_subset (show s ⊆ univ from filter_subset _ _)
    (fun x hx h => by rw [of_not_not (fun h' => h (mem_filter.mpr ⟨hx,h'⟩))]; norm_num)]
  refine (sum_le_card_nsmul _ _ ((5*(w:ℝ))^2) ?_).trans ?_
  · intro x _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (base_bound n w x.val) 2
  · rw [nsmul_eq_mul]
    have h : (s.card:ℝ) ≤ 7*w := by exact_mod_cast ht
    refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ?_
    linarith [show (0:ℝ) ≤ (w:ℝ)^3 by positivity]

end SliceShift
end

/-
SPDX-License-Identifier: Apache-2.0
One Cauchy weight for all frequencies. Its defining sum contains
a term for the scale of each frequency. This allows us to use the
Euler estimates before summing the unweighted Parseval energy.
-/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace SliceShift
open FlatThree

variable {n t w H z L k : ℕ} {ζ : ℂ} {S : Factors}

def bands (w : ℕ) := Icc 1 (2*w+1)

def balance (w : ℕ) (S : Factors) :=
  ∑ L ∈ bands w, byFactor (first w L) S/(L:ℝ)^4

theorem band_lower (hS : Primes S) (hw : 1 ≤ w) (hL : L ∈ bands w) :
    byFactor (first w L) S/(L:ℝ)^4 ≤ balance w S := by
  refine single_le_sum (f := fun L => byFactor (first w L) S/(L:ℝ)^4) ?_ hL
  exact fun L h => div_nonneg (byFactor_pos hS hw (mem_Icc.mp h).1).le (by positivity)

theorem balance_pos (hS : Primes S) (hw : 1 ≤ w) : 0 < balance w S := by
  have hm : 1 ∈ bands w := mem_Icc.mpr ⟨le_rfl,by omega⟩
  exact (div_pos (byFactor_pos hS hw (le_refl 1)) (by norm_num : (0:ℝ) < ((1:ℕ):ℝ)^4)).trans_le
    (band_lower hS hw hm)

theorem band_sum (w : ℕ) : ∑ L ∈ bands w, (1:ℝ)/(L:ℝ)^2 ≤ 2 := by
  let f (i : ℕ) := -(2/(i:ℝ))
  have he (L : ℕ) (hL : L ∈ bands w) : (1:ℝ)/(L:ℝ)^2 ≤ f (L+1)-f L := by
    have h : (1:ℝ) ≤ L := by exact_mod_cast (mem_Icc.mp hL).1
    unfold f
    rw [Nat.cast_succ]
    field_simp
    linarith
  refine (sum_le_sum he).trans ?_
  rw [bands,sum_Icc_sub (by omega : 1 ≤ 2*w+1)]
  unfold f
  rw [Nat.cast_one,div_one]
  linarith [show 0 ≤ 2/((↑(2*w+1+1:ℕ)):ℝ) by positivity]

theorem balance_first (h : Scale n t w H) (hz : z ≤ t) (hz' : 1 ≤ z) :
    ∑ S ∈ selSet z t, density z S * balance w S ≤ 2*ec*(H:ℝ)^16 := by
  unfold balance
  simp only [mul_sum,← mul_div_assoc]
  rw [sum_comm]
  have he (L : ℕ) (hL : L ∈ bands w) :
      ∑ S ∈ selSet z t, density z S * byFactor (first w L) S/(L:ℝ)^4 ≤
        (1:ℝ)/(L:ℝ)^2 * (ec*H^16) := by
    have hl := (mem_Icc.mp hL).1
    rw [← sum_div]
    refine (div_le_div_of_nonneg_right (euler_first h hz hz' hl) (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  refine (sum_le_sum he).trans ?_
  rw [← sum_mul,mul_assoc 2]
  exact mul_le_mul_of_nonneg_right (band_sum w) (mul_nonneg ec_pos.le (by positivity))

theorem band_exists (hζ : ‖ζ‖ = 1) (hw : 1 ≤ w) :
    ∃ L ∈ bands w, w*‖1-ζ‖ ≤ L ∧ (L:ℝ)^6 * ‖windowChar w ζ‖^8 ≤ 3^8 := by
  let a := (w:ℝ)*‖1-ζ‖
  let L := ⌊a⌋₊+1
  have h₁ : a ≤ L := by
    unfold L
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have h₂ : (L:ℝ) ≤ 1+a := by
    unfold L
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ a by unfold a; positivity)]
  have h₃ : 1 ≤ L := Nat.succ_pos _
  have h₄ : a ≤ 2*w := by
    have he := norm_sub_le (1:ℂ) ζ
    rw [hζ,norm_one] at he
    unfold a
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) w)]
  have h₅ : L ≤ 2*w+1 := by exact_mod_cast (show (L:ℝ) ≤ 2*w+1 by linarith)
  refine ⟨L,mem_Icc.mpr ⟨h₃,h₅⟩,h₁,?_⟩
  have hl : (1:ℝ) ≤ L := by exact_mod_cast h₃
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (show 6 ≤ 8 by decide))
    (by positivity : 0 ≤ ‖windowChar w ζ‖^8)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right h₂
    (norm_nonneg _)).trans (norm_window_decay hw hζ)) 8

def multiplier (w : ℕ) (ζ : ℂ) (S : Factors) :=
  ‖multChar S ζ‖^2 * ‖windowChar w ζ‖^8

theorem mult_bound (hs : Primes S) (hw : 1 ≤ w) (hL : L ∈ bands w) (ζ : ℂ) :
    multiplier w ζ S / balance w S ≤
      (L:ℝ)^4 * ‖windowChar w ζ‖^8 * byFactor (second w L ζ) S := by
  have hl := (mem_Icc.mp hL).1
  rw [← multChar_factor,multiplier]
  refine (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (by positivity))
    (div_pos (byFactor_pos hs hw hl) (by positivity)) (band_lower hs hw hL)).trans ?_
  have hp := byFactor_pos hs hw hl
  exact le_of_eq (by field_simp)

theorem balance_second (h : Scale n t w H) (hz : z ≤ t) (hz' : 1 ≤ z) (hζ : ‖ζ‖ = 1) :
    ∑ S ∈ selSet z t, density z S * (multiplier w ζ S / balance w S) ≤
      3^8*ec*(H:ℝ)^18 := by
  obtain ⟨L,hL,hδ,he⟩ := band_exists hζ h.wp
  have ht (S : Factors) (hs : S ∈ selSet z t) :
      density z S * (multiplier w ζ S / balance w S) ≤
        (L:ℝ)^4*‖windowChar w ζ‖^8*(density z S * byFactor (second w L ζ) S) :=
    (mul_le_mul_of_nonneg_left (mult_bound (sel_primes hs) h.wp hL ζ)
      (density_pos ..).le).trans (mul_left_comm ..).le
  refine (sum_le_sum ht).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (euler_second h hz hz' (mem_Icc.mp hL).1 hζ hδ)
    (by positivity)).trans ?_
  have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ ec*(H:ℝ)^18 from
    mul_nonneg ec_pos.le (by positivity))
  linarith only [hh]

theorem weighted_cs {X : Type} (s : Finset X) (f a b : X → ℝ)
    (ha : ∀ x ∈ s, 0 < a x) (hb : ∀ x ∈ s, 0 < b x) :
    (∑ x ∈ s, a x*f x)^2 ≤
      (∑ x ∈ s, a x*b x) * ∑ x ∈ s, a x*(f x^2/b x) := by
  let g := fun x => Real.sqrt (a x*b x)
  let h := fun x => a x*f x/g x
  have hp (x : X) (hx : x ∈ s) : 0 < g x := Real.sqrt_pos.mpr (mul_pos (ha x hx) (hb x hx))
  have h₁ (x : X) (hx : x ∈ s) : g x*h x = a x*f x := mul_div_cancel₀ _ (hp _ hx).ne'
  have h₂ (x : X) (hx : x ∈ s) : g x^2 = a x*b x := Real.sq_sqrt (mul_pos (ha _ hx) (hb _ hx)).le
  have h₃ (x : X) (hx : x ∈ s) : h x^2 = a x*(f x^2/b x) := by
    unfold h
    rw [div_pow,h₂ _ hx]
    have := ha x hx
    have := hb x hx
    field_simp
  have hn := sum_mul_sq_le_sq_mul_sq s g h
  rwa [sum_congr rfl h₁,sum_congr rfl h₂,sum_congr rfl h₃] at hn

abbrev Cycle (n : ℕ) := ZMod (2*n+1)

def signal (n w : ℕ) (S : Factors) : Cycle n → ℝ :=
  shiftSum (smooth w (cycleBase n w) 4) S

def energy (n w : ℕ) (k : Cycle n) := ‖transform (cycleBase n w) k‖^2

theorem energy_sum (n : ℕ) (hw : 1 ≤ w) :
    ∑ k : Cycle n, energy n w k ≤ ((2*n+1:ℕ):ℝ)*(200*(w:ℝ)^3) := by
  unfold energy
  rw [transform_parseval]
  exact mul_le_mul_of_nonneg_left (cycle_base_sum n hw _) (by positivity)

theorem energy_mult (n w : ℕ) (S : Factors) (k : Cycle n) :
    ‖transform (signal n w S) k‖^2 = energy n w k * multiplier w (ZMod.stdAddChar k) S := by
  rw [signal,transform_diff,transform_smooth,norm_mul,norm_mul,norm_pow,energy,multiplier]
  ring

theorem norm_cycle (h : Scale n t w H) (hs : len S ≤ 10*t) :
    normSum n (cutoff n w) S ^ 2 ≤
      ∑ k : Cycle n, energy n w k * multiplier w (ZMod.stdAddChar k) S := by
  have he := sum_mul_sq_le_sq_mul_sq (range (n+1)) (fun _ => (1:ℝ)) (fun j => |diff (cutoff n w) S j|)
  simp only [one_pow,one_mul,sq_abs,sum_const,nsmul_eq_mul,card_range,mul_one] at he
  refine he.trans ?_
  rw [← sum_congr rfl (fun k _ => energy_mult n w S k)]
  rw [transform_parseval]
  refine mul_le_mul (Nat.cast_le.mpr (by omega)) ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  refine sum_inject (fun j => (j : Cycle n)) (fun _ _ => mem_univ _) ?_ ?_
    (fun _ _ => sq_nonneg _)
  · intro i hi j hj heq
    have := mem_range.mp hi
    have := mem_range.mp hj
    have hh := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hh
  · intro j hj
    rw [cycle_diff h hs (Nat.le_of_lt_succ (mem_range.mp hj))]
    exact le_rfl

theorem norm_scaled (h : Scale n t w H) (hs : S ∈ selSet z t) :
    density z S * (normSum n (cutoff n w) S ^ 2/balance w S) ≤
    ∑ k : Cycle n, energy n w k *
      (density z S * (multiplier w (ZMod.stdAddChar k) S / balance w S)) := by
  have hb := balance_pos (sel_primes hs) h.wp
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (norm_cycle h (short_mem.mp hs).2)
    hb.le) (density_pos ..).le).trans ?_
  rw [sum_div,mul_sum]
  exact sum_le_sum fun _ _ => le_of_eq (by ring)

theorem budget_energy (h : Scale n t w H) (hz : z ≤ t) (hz' : 1 ≤ z) :
    ∑ S ∈ selSet z t, density z S * (normSum n (cutoff n w) S ^ 2/balance w S) ≤
      (3*(n:ℝ)*(200*(w:ℝ)^3))*(3^8*ec*(H:ℝ)^18) := by
  refine (sum_le_sum fun S hs => norm_scaled h hs).trans ?_
  rw [sum_comm]
  have hk (k : Cycle n) (_ : k ∈ univ) :
      ∑ S ∈ selSet z t, energy n w k *
        (density z S * (multiplier w (ZMod.stdAddChar k) S / balance w S)) ≤
          energy n w k * (3^8*ec*(H:ℝ)^18) := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (balance_second h hz hz' (AddChar.norm_apply _ _)) (sq_nonneg _)
  refine (sum_le_sum hk).trans ?_
  rw [← sum_mul]
  have := ec_pos
  refine mul_le_mul_of_nonneg_right ((energy_sum n h.wp).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))) (by positivity)
  exact_mod_cast (show 2*n+1 ≤ 3*n by have := h.nz; omega)

theorem budget_bound (h : Scale n t w H) (hz : z ≤ t) (hz' : 1 ≤ z) :
    (H:ℝ)*budget n t z (cutoff n w) ≤ 4000*ec*(n:ℝ)^2 := by
  have hcs := weighted_cs (selSet z t) (normSum n (cutoff n w)) (density z) (balance w)
    (fun _ _ => density_pos ..) (fun _ hs => balance_pos (sel_primes hs) h.wp)
  have hnn : 0 ≤ ∑ S ∈ selSet z t, density z S * (normSum n (cutoff n w) S ^ 2/balance w S) :=
    sum_nonneg fun _ hs => mul_nonneg (density_pos ..).le
      (div_nonneg (sq_nonneg _) (balance_pos (sel_primes hs) h.wp).le)
  have := ec_pos
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [mul_pow (H:ℝ)]
  refine (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul (balance_first h hz hz')
    (budget_energy h hz hz') hnn (by positivity))) (sq_nonneg (H:ℝ))).trans ?_
  have hw : (w:ℝ)*(H:ℝ)^12 ≤ n := by exact_mod_cast h.wl
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 3)
    (show 0 ≤ 7873200*ec^2*(n:ℝ) by positivity)
  linarith only [hh,show 0 ≤ ec^2*(n:ℝ)^4 by positivity]

def seamConstant := bridge*(4*(4000*ec)+1)

theorem seamConstant_pos : 0 < seamConstant := by
  have := ec_pos
  have := bridge_pos
  unfold seamConstant
  positivity

theorem seam_bound (h : Scale n t w H) :
    (H:ℝ)*seamTotal n (cutoff n w) ≤ seamConstant*3^size n :=
  seam_estimate h (localized h) (mul_nonneg (by norm_num) ec_pos.le)
    (fun _ hz => budget_bound h (mem_Icc.mp hz).2 (mem_Icc.mp hz).1)

end SliceShift
