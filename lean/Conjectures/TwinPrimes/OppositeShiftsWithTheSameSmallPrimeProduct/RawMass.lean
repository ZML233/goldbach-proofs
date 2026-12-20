import Mathlib
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.WeightTransfer

open ProductiveT70
open Finset Filter Topology KcShiftP71 KcShiftP71.TypeI

noncomputable section
namespace OppositeT75

variable {W m X : ℕ}

lemma param_density (apH : Ap75) (hw : 2 ≤ W) (hm : 1 ≤ m) :
    ∀ᶠ X : ℕ in atTop,
      paramX m X ≤ ((boxW W m (Real.log X)).card:ℝ) * X * Real.log X := by
  obtain ⟨B,hB,h⟩ := boxW_density apH hw hm
  filter_upwards [tend_log_nat.eventually h,
    tend_log_nat.eventually (small_logpow m (4 * 2^m * B))] with X hX hL
  have hp : 0 ≤ ((boxW W m (Real.log X)).card:ℝ) * X := by positivity
  have hs := mul_le_mul_of_nonneg_left hL hp
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hX (show 0 ≤ (4:ℝ)*2^m by positivity)) (Nat.cast_nonneg X)
  unfold paramX
  refine hb.trans (le_trans ?_ hs)
  exact le_of_eq (by ring)

lemma raw_cost {A B C D P L V X : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hP : P ≤ A*X*L) (hL : 1 ≤ L) (hX : 0 ≤ X)
    (h : V ≤ B*P/L^10 + A*(4*D*X/L^10) + C*P/L^10) :
    V * L^9 ≤ (B+4*D+C) * A * X := by
  have hL' : 0 < L := by linarith
  have hb := mul_le_mul_of_nonneg_left hP hB
  have hc := mul_le_mul_of_nonneg_left hP hC
  have hd := mul_le_mul_of_nonneg_left hL (show 0 ≤ A*(4*D*X) by positivity)
  refine (mul_le_mul_of_nonneg_right h (show 0 ≤ L^9 by positivity)).trans ?_
  field_simp
  linarith

lemma chain_abs (x y u v : ℝ) :
    |x-y| ≤ |x-u| + |u-v| + |y-v| := by
  calc |x-y| ≤ |x-v| + |v-y| := abs_sub_le x v y
       _ ≤ _ := by rw [abs_sub_comm v y]; exact add_le_add_left (abs_sub_le x u v) _

lemma raw_mass (apH : Ap75) (vh : Vaughan75) (loc : LocalEstimate)
    (hw : 2 ≤ W) (h2 : 2 ∣ W) (h3 : 3 ∣ W) (hm : 1000000000000 ≤ m) (r : Bool) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      (∑ a ∈ boxW W m (Real.log X), |rawDiff W X r (mult a)|) * Real.log X^9 ≤
        K * (boxW W m (Real.log X)).card * X := by
  have hm' : 1 ≤ m := by omega
  obtain ⟨D,hD,hI⟩ := local_to_phis loc hw h2 h3 hm'
  obtain ⟨B,hB,hb⟩ := typeII_abs vh W hw h3 hm r r
  obtain ⟨C,hC,hc⟩ := typeII_abs vh W hw h3 hm r (!r)
  refine ⟨B + 4*D + C,by positivity,?_⟩
  filter_upwards [hI,hb,hc,param_density apH hw hm',tend_log_nat.eventually_ge_atTop 1]
    with X hI' hb' hc' hp hL
  refine raw_cost (Nat.cast_nonneg _) hB.le hC.le hD.le hp hL (Nat.cast_nonneg X) ?_
  have hmid : (∑ a ∈ boxW W m (Real.log X),
      |phis W X m r r (mult a) - phis W X m r (!r) (mult a)|) ≤
      ((boxW W m (Real.log X)).card:ℝ) * typeIBudget D X := by
    simpa only [nsmul_eq_mul] using
      (sum_le_card_nsmul (boxW W m (Real.log X))
        (fun a => |phis W X m r r (mult a) - phis W X m r (!r) (mult a)|)
        (typeIBudget D X) (fun a ha => hI' a ha r))
  refine le_trans ?_ (add_le_add (add_le_add hb' hmid) hc')
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  exact chain_abs _ _ _ _

end OppositeT75
