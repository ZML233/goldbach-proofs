import Mathlib
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Bands
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Step3
import Conjectures.Goldbach.SiegelWalfisz1936PrimesInApLogPower

open Filter Finset Topology ProductiveT70

noncomputable section
namespace OppositeT75

private lemma prog75 {W : ℕ} (hW : 2 ≤ W) (r : Bool) (x w : ℝ)
    (hx : 0 ≤ x) (hw : 1 ≤ w) (hw' : w ≤ 2) :
    |((band W r x (w*x)).card:ℝ) - (1 / (W.totient : ℝ)) * ((ps x (w*x)).card:ℝ)| ≤
    4 * (ChenCore.maxPrimeAPError (2*x) W +
      ChenCore.maxPrimeAPError (2*x) 1 / (W.totient : ℝ)) := by
  let c := if r then 1 else W-1
  have hc : c < W := by unfold c; split <;> omega
  have hcop : Nat.Coprime c W := by
    unfold c
    split
    · exact Nat.coprime_one_left _
    · have h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (W-1))
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ W)] at h
  have hl : x ≤ w*x := le_mul_of_one_le_left hx hw
  have hu : (⌊w*x⌋₊:ℝ) ≤ 2*x :=
    (Nat.floor_le (hx.trans hl)).trans (mul_le_mul_of_nonneg_right hw' hx)
  have h := KcShiftP71.TypeI.step3_progression (2*x) (by positivity) W (by omega) c hc hcop
    ⌊x⌋₊ ⌊w*x⌋₊ (Nat.floor_mono hl) hu (fun _ => 1) 1 zero_le_one
    (fun _ _ _ => zero_le_one) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
  rw [Finset.sum_boole, Finset.sum_boole, mul_one] at h
  unfold band ps
  rw [Finset.filter_filter]
  exact h

private lemma tiny75 {W : ℕ} (hW : 2 ≤ W) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
    (4 * (ChenCore.maxPrimeAPError (2*x) W +
      ChenCore.maxPrimeAPError (2*x) 1 / (W.totient : ℝ))) * (Real.log x)^2 ≤ ε * x := by
  obtain ⟨C,hC,h⟩ := PrimeBV.max_prime_bv_weighted (1/4) (by norm_num) 0 3 (by norm_num)
  have ht : Tendsto (fun x : ℝ => 2*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have hp := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp ht
  filter_upwards [ht.eventually h, hp.eventually_ge_atTop (W:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (16*C/ε), eventually_gt_atTop 1] with x hx hp' hl hx'
  have hpos : 0 < x := by linarith
  have hx2 : x ≤ 2*x := by linarith
  have hL := Real.log_pos hx'
  have hL' := Real.log_le_log hpos hx2
  have hU := hL.trans_le hL'
  have hq : W ≤ ⌊(2*x : ℝ) ^ (1/4:ℝ)⌋₊ := Nat.le_floor hp'
  simp only [pow_zero, one_mul] at hx
  have heq (q : ℕ) (hq1 : 1 ≤ q) (hq2 : q ≤ W) :
      ChenCore.maxPrimeAPError (2*x) q ≤ C * (2*x) * (Real.log (2*x)) ^ (-(3:ℝ)) :=
    le_trans (Finset.single_le_sum (f := ChenCore.maxPrimeAPError (2*x))
      (fun i _ => PrimeBV.maxPrimeAPError_nonneg _ _) (mem_Icc.mpr ⟨hq1, hq2.trans hq⟩)) hx
  have hphi : (1:ℝ) ≤ W.totient := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < W by omega)
  have hle := div_le_self (PrimeBV.maxPrimeAPError_nonneg (2*x) 1) hphi
  have hb := add_le_add (heq W (by omega) le_rfl) (hle.trans (heq 1 le_rfl (by omega)))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4))
    (sq_nonneg (Real.log x))).trans ?_
  rw [Real.rpow_neg hU.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hlim := (div_le_iff₀ he).mp (hl.trans hL')
  have hsq : Real.log x ^ 2 ≤ Real.log (2*x)^2 := by gcongr
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hsq hC.le,
    mul_le_mul_of_nonneg_left hlim (sq_nonneg (Real.log (2*x)))]

private lemma join75 {e c x L u v a : ℝ} (hL : 1 ≤ L) (hu : |u-a| ≤ e) (hv : |v-a| ≤ e)
    (hc : 2*c*x ≤ a*L) (he : e*L^2 ≤ c/200*x) :
    c*x ≤ u*L ∧ |v-u| * L ≤ u/100 := by
  have hL' : 0 < L := by linarith
  have he0 := (abs_nonneg _).trans hu
  have hem : e*L ≤ e*L^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (show L ≤ L^2 by nlinarith) he0]
  have hu' := mul_le_mul_of_nonneg_right (abs_le.mp hu).1 hL'.le
  have hlow : c*x ≤ u*L := by linarith only [hc,he,hem,hu',mul_nonneg he0 hL'.le]
  refine ⟨hlow, (mul_le_mul_iff_left₀ hL').mp ?_⟩
  have hd := (abs_sub_le v a u).trans (add_le_add hv ((abs_sub_comm a u).le.trans hu))
  linarith only [hlow,he, mul_le_mul_of_nonneg_right hd (sq_nonneg L)]

theorem ap75 : Ap75 := by
  have sw : SW := by
    intro A hA
    obtain ⟨C,c,hC,hc,hw⟩ := Conjectures.Goldbach.SiegelWalfisz1936PrimesInApLogPower A hA
    refine ⟨C,c,hC,hc,?_⟩
    intro N q a hN hq ht ha
    convert hw N q a hN hq ht ha using 1
    congr 2
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp
  intro W hW r w hw hw'
  let c := (1/(W.totient:ℝ)) * ((w-1)/8)/2
  have hphi : (0:ℝ) < W.totient := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < W by omega)
  have hc : 0 < c := by
    unfold c
    have : 0 < w-1 := by linarith
    positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [ap_lower sw hw hw', tiny75 hW (show 0 < c/200 by positivity),
      Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 0] with x ha ht hL hx
  refine join75 hL (prog75 hW r x w hx hw.le hw') (prog75 hW (!r) x w hx hw.le hw') ?_ ht
  have hsub : ap x (w*x) ⊆ ps x (w*x) := filter_subset _ _
  have hcard : ((ap x (w*x)).card:ℝ) ≤ ((ps x (w*x)).card:ℝ) := by
    exact_mod_cast card_le_card hsub
  have h := ha.trans (mul_le_mul_of_nonneg_right hcard (by linarith))
  unfold c
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/(W.totient:ℝ))]

end OppositeT75
end
