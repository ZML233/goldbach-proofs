import Mathlib
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.RawMass

open ProductiveT70
open Finset Filter Topology KcShiftP71 KcShiftP71.TypeI

noncomputable section
namespace OppositeT75

structure ManyPairs (W X : ℕ) (r : Bool) (G : ℝ) : Prop where
  first_pos : 0 < ((firstSet W X r).card:ℝ)
  last_pos : 0 < ((lastSet W X r).card:ℝ)
  count : (X:ℝ) ≤ G * (pairs W X r r).card * Real.log X^2
  error : |((lastSet W X (!r)).card:ℝ) - (lastSet W X r).card| * Real.log X ≤
    ((lastSet W X r).card:ℝ)/50

variable {W m X : ℕ} {r : Bool} {G : ℝ}

lemma ManyPairs.pos (h : ManyPairs W X r G) : 0 < ((pairs W X r r).card:ℝ) := by
  rw [pairs,card_product,Nat.cast_mul]
  exact mul_pos h.first_pos h.last_pos

lemma pair_density (apH : Ap75) (hw : 2 ≤ W) (hm : 1 ≤ m) (r : Bool) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ X : ℕ in atTop, ManyPairs W X r G := by
  obtain ⟨c,hc,h⟩ := apH W hw r 1.1 (by norm_num) (by norm_num)
  have h₁ : Tendsto firstBase atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/20)).comp tendsto_natCast_atTop_atTop
  have h₂ : Tendsto lastBase atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<13/20)).comp tendsto_natCast_atTop_atTop
  refine ⟨1/c^2,by positivity,?_⟩
  filter_upwards [h₁.eventually h,h₂.eventually h,regime_eventually hm]
    with X hB hQ H
  have hf : 0 < firstBase X := by linarith [H.hsmall]
  have hg : 0 < lastBase X := by linarith [H.large]
  have hL : 0 < Real.log X := by linarith [H.hL]
  have hb : Real.log (firstBase X) = 7/20 * Real.log X := Real.log_rpow H.pos _
  have hq : Real.log (lastBase X) = 13/20 * Real.log X := Real.log_rpow H.pos _
  have hbf : c * firstBase X ≤ ((firstSet W X r).card:ℝ) * Real.log X :=
    hB.1.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hqf : c * lastBase X ≤ ((lastSet W X r).card:ℝ) * Real.log X :=
    hQ.1.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  refine ⟨pos_of_mul_pos_left ((mul_pos hc hf).trans_le hbf) hL.le,
    pos_of_mul_pos_left ((mul_pos hc hg).trans_le hqf) hL.le,?_,?_⟩
  · have hs := mul_le_mul hbf hqf (mul_pos hc hg).le (by positivity)
    rw [pairs,card_product,Nat.cast_mul,one_div,inv_mul_eq_div,div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    linarith only [hs,congrArg (fun z : ℝ => c^2*z) H.prod]
  · have hQ' : |((lastSet W X (!r)).card:ℝ) - (lastSet W X r).card| * Real.log (lastBase X)
        ≤ ((lastSet W X r).card:ℝ)/100 := hQ.2
    have H' : Real.log X ≤ 2 * Real.log (lastBase X) := by linarith
    exact (mul_le_mul_of_nonneg_left H' (abs_nonneg _)).trans (by linarith)

lemma sq_point {x L Z : ℝ} (hL : 1 ≤ L) (hZ : 0 ≤ Z) (h : |x| ≤ L)
    (hh : |x| ≤ 0.75 + Z) : x^2 ≤ 0.75^2 + 2*L*Z := by
  have h₁ := mul_le_mul_of_nonneg_right (show |x|-0.75 ≤ Z by linarith)
    (show 0 ≤ |x|+0.75 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (show |x|+0.75 ≤ 2*L by linarith) hZ
  nlinarith only [h₁,h₂,sq_abs x]

lemma sq_budget {A L S P X G K : ℝ} (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hP : 0 < P) (hK : 0 < K) (hG : 0 < G)
    (h₁ : S*L^9 ≤ K*A*X) (h₂ : X ≤ G*P*L^2) (h₃ : 16*K*G ≤ L) :
    2*L*(S/P) ≤ A/8 := by
  have hLp : 0 < L := by linarith
  have ha := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ K*A by positivity)
  have hb := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ A*P*L^2 by positivity)
  have hc := mul_le_mul_of_nonneg_left
    (show L^3 ≤ L^8 from pow_le_pow_right₀ hL (by norm_num)) (show 0 ≤ A*P by positivity)
  rw [← mul_div_assoc, div_le_iff₀ hP]
  apply (mul_le_mul_iff_left₀ (show 0 < L^8 by positivity)).mp
  linarith only [h₁,ha,hb,hc]

lemma sq_row (nh : Normalize75) (hw : 2 ≤ W) (h3 : 3 ∣ W)
    (H : Regime m X) (hp : ManyPairs W X r G) :
    (∑ a ∈ boxW W m (Real.log X), (diff W X r (mult a))^2) ≤
      ((boxW W m (Real.log X)).card:ℝ) * 0.75^2 + 2*Real.log X *
        ((∑ a ∈ boxW W m (Real.log X), |rawDiff W X r (mult a)|) / (pairs W X r r).card) := by
  let A := boxW W m (Real.log X)
  have he : (∑ _a ∈ A, (0.75:ℝ)^2) = (A.card:ℝ)*0.75^2 := by
    rw [sum_const,nsmul_eq_mul]
  rw [← he,sum_div,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  have hm := mult_pos H.hm H.hL (boxW_sub hw h3 ha)
  obtain ⟨h₁,h₂⟩ := nh W X (mult a) r hw H.hX hm hp.first_pos hp.last_pos hp.error
  exact sq_point (by linarith [H.hL]) (by positivity) h₁ h₂

lemma sq_mean (apH : Ap75) (nh : Normalize75) (vh : Vaughan75) (loc : LocalEstimate)
    (hw : 2 ≤ W) (h2 : 2 ∣ W) (h3 : 3 ∣ W) (hm : 1000000000000 ≤ m) (r : Bool) :
    ∀ᶠ X : ℕ in atTop,
      (∑ a ∈ boxW W m (Real.log X), (diff W X r (mult a))^2) ≤
        0.75 * (boxW W m (Real.log X)).card := by
  have hm' : 1 ≤ m := by omega
  obtain ⟨K,hK,hS⟩ := raw_mass apH vh loc hw h2 h3 hm r
  obtain ⟨G,hG,hP⟩ := pair_density apH hw hm' r
  filter_upwards [regime_eventually hm',hP,hS,tend_log_nat.eventually_ge_atTop (16*K*G)]
    with X H hQ hX hL
  have H₀ := sq_budget (Nat.cast_nonneg _) (by linarith [H.hL]) hQ.pos hK hG hX hQ.count hL
  refine (sq_row nh hw h3 H hQ).trans ?_
  linarith only [H₀,Nat.cast_nonneg (α:=ℝ) (boxW W m (Real.log X)).card]

def balance (W X a : ℕ) :=
  stat W X true true a + stat W X false false a -
    stat W X true false a - stat W X false true a

lemma sq_balance (W X a : ℕ) :
    balance W X a ^ 2 ≤ 2 * diff W X true a ^ 2 + 2 * diff W X false a ^ 2 := by
  have h : balance W X a = diff W X true a + diff W X false a := by
    simp only [balance,diff,Bool.not_true,Bool.not_false]
    ring
  rw [h]
  nlinarith only [sq_nonneg (diff W X true a - diff W X false a)]

lemma balance_mean (apH : Ap75) (nh : Normalize75) (vh : Vaughan75) (loc : LocalEstimate)
    (hw : 2 ≤ W) (h2 : 2 ∣ W) (h3 : 3 ∣ W) (hm : 1000000000000 ≤ m) :
    ∀ᶠ X : ℕ in atTop,
      (∑ a ∈ boxW W m (Real.log X), balance W X (mult a)^2) /
        (boxW W m (Real.log X)).card ≤ 3 := by
  filter_upwards [sq_mean apH nh vh loc hw h2 h3 hm true,
    sq_mean apH nh vh loc hw h2 h3 hm false] with X ht hf
  by_cases h : (boxW W m (Real.log X)).card = 0
  · simp [h]
  have hp : 0 < ((boxW W m (Real.log X)).card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [div_le_iff₀ hp]
  refine (sum_le_sum fun a _ => sq_balance W X (mult a)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [ht,hf]

end OppositeT75
