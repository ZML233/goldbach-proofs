import Conjectures.Goldbach.FcxValues.GWBand
import Conjectures.Goldbach.FcxValues.GWIncome
import Conjectures.Goldbach.FcxValues.XAGlobal

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.GWCost.
-/

/-
SPDX-License-Identifier: Apache-2.0
Comparison on the full Gaussian family. The open right half-plane
distinguishes the sign of the imaginary unit from the mark alone.
-/
noncomputable section
namespace LargeProfile.Extended
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OrderTriple Real

lemma same_unit {a b e e' i i' : ℂ} (hi : i^2 = -1) (hi' : i'^2 = -1)
    (h : e^2 = M a) (h' : e'^2 = M b)
    (ha : 0 < (A a).re) (hb : 0 < (A b).re) (he : mark i a e = mark i' b e') : i = i' := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hi.trans hi'.symm) with s|s
  · exact s
  have ht := mark_relation hi h
  rw [he,mark_relation hi' h'] at ht
  have hn := mul_right_cancel₀ (mark_ne hi' h') ht
  have hi₀ : i' ≠ 0 := by intro hz; rw [hz] at hi'; norm_num at hi'
  have hu : A b = -A a := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hi₀)
    rw [s] at hn
    linear_combination hn
  rw [hu,Complex.neg_re] at hb
  linarith

variable {t y v k m : ℕ} {X Y : ℤ}

def localCost (t u : ℕ) :=
  Dyad.tax (u.factorization 2) (t.factorization 2)*log 2 + 1449/431*log 3

theorem estimate (h : Signed t (y^3) v X Y) (fv : Full 2 v) (ft : Full k t)
    (hk : 11 ≤ k) (hf : Bound (parameter ℂ X Y) m) :
    0.0923258*log ((y^3:ℕ):ℝ) ≤ 12*log 2+log m/4-12*0.42030+
      localCost t (y^3)+charge k*log t := by
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:Qbar) (by decide : 0<2)
  have hn : parameter Qbar X Y ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr h.right_ne))
      (sub_ne_zero.mpr (Int.cast_injective.ne h.ne))
  obtain ⟨a,e,f,ha⟩ := family _ hn hi
  have hs := sum_target t (y^3) k
  have hi' (σ : Qbar →+* ℂ) : σ i^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  have hu (σ : Qbar →+* ℂ) :=
    (show Bound (σ (parameter Qbar X Y)) m from by
      simp only [parameter,map_div₀,map_neg,map_sub,map_intCast]
      exact @hf) (hi' σ) (f.map σ) (all_values ha σ)
  have hh := comparison (t:=fun j => mark i (a j) (e j)) (H:=12*log 2+log m/4) hi
    (by
      intro j σ τ ht
      rw [map_mark,map_mark] at ht
      exact same_unit (hi' σ) (hi' τ) ((f.pt j).map σ).aux ((f.pt j).map τ).aux
        ((hu σ).1 j) ((hu τ).1 j) ht)
    hs.fin (fun σ => by simp_rw [map_mark]; exact (hu σ).2)
    (by
      intro p σ
      simp_rw [map_mark]
      have hm := f.map σ
      simp only [parameter,map_div₀,map_neg,map_sub,map_intCast] at hm
      exact earnings h fv ft hk (by rw [← map_pow,hi,map_neg,map_one]) hm)
  rw [hs.eq] at hh
  norm_num only [Index,Fintype.card_fin,Nat.cast_ofNat] at hh
  unfold localCost
  linarith only [hh]

end LargeProfile.Extended
end

/-
SPDX-License-Identifier: Apache-2.0
Logarithmic constants used in comparing the two height estimates.
-/
noncomputable section
namespace LargeProfile.Bounds
open Real OrderTriple

lemma log37 : log 37 ≤ 3.610918 := by
  have h : log 37 ≤ 3610917914/1000000000 := by
    simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
      (enclose 37 1 3610917911 3610917914 (by decide) (by decide +kernel)).2
  linarith

lemma log46 : log 46 ≤ 3.828642 := by
  rw [show (46:ℝ) = 2*23 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith only [lx23.2,log_two_lt_d9]

lemma log9k : log 9000 ≤ 9.105 := by
  rw [show (9000:ℝ) = 2^3*3^2*5^3 by norm_num,log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num),log_pow,log_pow,log_pow]
  push_cast
  linarith only [log_two_lt_d9,log_three_lt_d9,log_five_lt_d9]

lemma log125 : 9.433483 ≤ log 12500 ∧ log 12500 ≤ 9.433484 := by
  rw [show (12500:ℝ) = 2^2*5^5 by norm_num,log_mul (by norm_num) (by norm_num),
    log_pow,log_pow]
  push_cast
  constructor
  · linarith only [log_two_gt_d9,log_five_gt_d9]
  linarith only [log_two_lt_d9,log_five_lt_d9]

lemma log155 : 9.648595 ≤ log 15500 ∧ log 15500 ≤ 9.648596 := by
  rw [show (15500:ℝ) = 2^2*5^3*31 by norm_num,log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num),log_pow,log_pow]
  push_cast
  constructor
  · linarith only [log_two_gt_d9,log_five_gt_d9,lx31.1]
  linarith only [log_two_lt_d9,log_five_lt_d9,lx31.2]

lemma log225 : 12.323855 ≤ log 225000 := by
  rw [show (225000:ℝ) = 2^3*3^2*5^5 by norm_num,log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num),log_pow,log_pow,log_pow]
  push_cast
  linarith only [log_two_gt_d9,log_three_gt_d9,log_five_gt_d9]

end LargeProfile.Bounds
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform and parity-dependent constants in the two comparisons.
-/
noncomputable section
namespace LargeProfile.Bounds
open Real OrderTriple OrderTriple.Fourfold

def nearCost (t u : ℕ) := 12*log 2+6*log 3+24*(-0.3491)+costs t u
def farCost (t u m : ℕ) := 12*log 2 + log m/4 - 12*0.42030 + Extended.localCost t u

variable {t u : ℕ}

lemma nearBase (t u : ℕ) : nearCost t u ≤ 17.73652 ∧
    ((t.factorization 2:ℝ) = 0 → nearCost t u ≤ 17.54018) := by
  have h : tax3 (t.factorization 3) * log 3 ≤ 104/27 * log 3 := by
    apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
    unfold tax3
    split <;> norm_num
  unfold nearCost costs tax2 localTax
  split_ifs <;> constructor
  all_goals first
    | intro he; first | contradiction | linarith only [h,log_two_lt_d9,log_three_lt_d9]
    | linarith only [h,log_two_lt_d9,log_three_lt_d9]

lemma farBase (t u : ℕ) : farCost t u 37 ≤ 8.79994 := by
  unfold farCost Extended.localCost Extended.Dyad.tax
  rw [Nat.cast_ofNat]
  split_ifs <;> linarith only [log37,log_two_lt_d9,log_three_lt_d9]

lemma farEven (ht : 0 < (t.factorization 2:ℝ)) (u : ℕ) : farCost t u 46 ≤ 8.78039 := by
  unfold farCost Extended.localCost Extended.Dyad.tax
  rw [Nat.cast_ofNat,ite_eq_left ht]
  split <;> linarith only [log46,log_two_lt_d9,log_three_lt_d9]

end LargeProfile.Bounds
end
