import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Bricks

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, revision aad9fe7,
PortWangRefinedExcludedSemiprimeUpper.
Source modules: BrickAuxFeePrice.
The proof of tight_round adapts WeakChenLi2026S2SieveLower/CutStopCore.lean.
For 2 ≤ s, log(s-1) ≤ sinh(log(s-1)) gives 2 log(s-1)/s ≤ (s-2)/(s-1).
This replaces the numerator term Δ/t by Δ/(t+Δ) on the short interval.
-/

section
/- BrickAuxFeePrice -/
section

/-! The two price bounds adapt Goldbach-Proofs,
PortWangSieveSbbSameBandPairLowerPremise.FeePriceSum and
WeakChenLi2026S2SieveLower.LossPrice (Apache-2.0). The new level is harmless:
the reverse sieve uses the exponent of the smallest stopped prime, at most z. -/

open Finset Filter Dyadic2k.RI WangSieve
open scoped Classical
open Wang2.Cut (price_pow_log price_log_le remain_density)
open private BB.Fee.rest_bounds from Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FeePriceSum
noncomputable section
namespace EXBrick.SW613.High
open EXBrick.Cut

private lemma price_rate {s t Δ : ℝ}
    (ht : 0.01 ≤ t) (hΔ : 0 ≤ Δ) (hd : Δ ≤ 0.999*t)
    (he : s*t = 2*t + Δ + 1/10^8) :
    2 ≤ s ∧ s ≤ 3 ∧ 0 ≤ (3.563 * Real.log (s-1) + 0.007) / s ∧
      (1.125 / t) * ((3.563 * Real.log (s-1) + 0.007) / s) ≤
      (4.009 * (Δ/(t+Δ)) + 0.008) / (2*t) := by
  have ht' : 0 < t := by linarith
  have h₂ : 2 ≤ s := le_of_mul_le_mul_right (by linarith) ht'
  have h₃ : s ≤ 3 := le_of_mul_le_mul_right (by linarith) ht'
  have hs : 0 < s := by linarith
  have hs' : 0 < s-1 := by linarith
  have hl : 0 ≤ Real.log (s-1) := Real.log_nonneg (by linarith)
  have hu : 2 * Real.log (s-1) / s ≤ (s-2)/(s-1) := by
    have hc := Real.self_le_sinh_iff.mpr hl
    rw [Real.sinh_log hs'] at hc
    calc
      _ ≤ 2 * ((s-1-(s-1)⁻¹)/2) / s := by gcongr
      _ = _ := by field_simp; ring
  have htΔ : 0 < t+Δ := by positivity
  have he' : (s-2)/(s-1) ≤ Δ/(t+Δ) + 0.000001 := by
    calc
      _ = ((s-2)*t)/((s-1)*t) := (mul_div_mul_right _ _ ht'.ne').symm
      _ = (Δ+1/10^8)/(t+Δ+1/10^8) := by congr 1 <;> linarith
      _ ≤ (Δ+1/10^8)/(t+Δ) :=
        div_le_div_of_nonneg_left (by positivity) htΔ (by linarith)
      _ ≤ _ := by
        rw [add_div]
        exact add_le_add le_rfl ((div_le_iff₀ htΔ).mpr (by linarith))
  have hsmall : 0.01575/s ≤ 0.007875 := (div_le_iff₀ hs).mpr (by linarith)
  refine ⟨h₂,h₃,by positivity,?_⟩
  calc
    _ = (4.008375 * (2 * Real.log (s-1) / s) + 0.01575/s) / (2*t) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (by linarith only [hu,he',hsmall,div_nonneg hΔ htΔ.le]) (by positivity)

theorem lost_price_wide :
    ∀ᶠ L : ℕ in atTop, ∀ {k : ℕ} {η : ℝ} {test : Multiset ℝ → Prop} {F : Finset ℕ},
      η ≤ 1/10^10 → F ∈ stops k L η test → ∀ hF : F.Nonempty,
      let t := Real.log (F.min' hF) / Real.log L
      let Δ := θ - (∑ p ∈ F, Real.log p / Real.log L) - 2*t
      0.01 ≤ t → 0 ≤ Δ → Δ ≤ 0.999*t →
      Cut.lost (ps η L) (level L) F * densityLimit z ≤
        rosserDensityProduct (ps η L) * ((∏ q ∈ F, 1 / ((q:ℝ)-1)) *
          ((4.009*(Δ/(t+Δ))+0.008)/(2*t))) := by
  filter_upwards [eventually_gt_atTop 1, remain_density,
    Wang2.Reverse.reverse_bound (by norm_num : (0:ℝ) < 1/10^8)]
    with N hN hden hrev k η test F hη hstop hF t Δ ht hΔ hd
  have hf : F ⊆ WangSieve.band η z N := mem_powerset.mp (mem_filter.mp hstop).1
  have hz : z ≤ 1 := by norm_num [z]
  let P := WangSieve.band η z N
  let U := remain P F
  let M := ∏ p ∈ F, p
  let m := F.min' hF
  let D := ⌊(N:ℝ)^θ⌋₊
  let d := (D - 1) / M
  let y := ∑ p ∈ F, Real.log p / Real.log N
  let s := (θ - y + 1/10^8) / t
  let w := ∏ p ∈ F, 1 / ((p:ℝ)-1)
  let b := (3.563 * Real.log (s-1) + 0.007) / s
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := by linarith
  have hm : m ∈ P := hf (F.min'_mem hF)
  have hm' := (band_gt hm).1.pos
  have ht' : 0 < t := by linarith
  have htz : t ≤ z := price_log_le hN' hm
  have hP : 0 ≤ rosserDensityProduct P :=
    rosserDensityProduct_nonneg P (fun p hp => (band_gt hp).2)
  have hw : 0 ≤ w := prod_nonneg (fun p hp => (phiWeight_bounds (band_gt (hf hp)).2).1)
  have hz' : 0 < z := ht'.trans_le htz
  have hdz : 0 ≤ densityLimit z := by unfold densityLimit; positivity
  have hM : 0 < M := prod_pos (fun p hp => (band_gt (hf hp)).1.pos)
  have hy' : (N:ℝ)^y = M := by
    unfold y M
    rw [Real.rpow_sum_of_pos hn, Nat.cast_prod]
    exact prod_congr rfl (fun p hp => price_pow_log hN' (band_gt (hf hp)).1.pos)
  have hm'pow : (N:ℝ)^t = m := price_pow_log hN' hm'
  have hdiff : Δ = θ - y - 2*t := rfl
  obtain ⟨hsq,hdL⟩ := BB.Fee.rest_bounds hN' hM hy' hm'pow (show y + 2*t ≤ θ by linarith)
  have hdpos : 0 < d := lt_of_lt_of_le (show 0 < (1:ℕ)^2 by decide)
    (hsq 1 (by have := (band_gt hm).2; omega))
  have hv : s*t = θ - y + 1/10^8 := div_mul_cancel₀ _ ht'.ne'
  obtain ⟨h₂,h₃,hb,hprice⟩ := price_rate ht hΔ hd
    (show s*t = 2*t + Δ + 1/10^8 by linarith)
  have hU (p) (hp : p ∈ U) : Nat.Prime p ∧ 2 < p ∧ p^2 ≤ d := by
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    exact ⟨(band_gt hp).1,(band_gt hp).2,hsq p (hu m (F.min'_mem hF))⟩
  have hfull (p) (hp : p ∈ WangSieve.band η t N) (hlt : (p:ℝ) < (N:ℝ)^t) : p ∈ U := by
    rw [hm'pow] at hlt
    obtain ⟨hp,ho,hp',hlo,hup⟩ := band_mem.mp hp
    have hpP : p ∈ P := band_mem.mpr ⟨hp,ho,hp',hlo,hup.trans
      (Real.rpow_le_rpow_of_exponent_le hN'.le htz)⟩
    rw [show U = P.filter (· < m) from remain_eq P hF]
    exact mem_filter.mpr ⟨hpP,by exact_mod_cast hlt⟩
  have hbound : (d:ℝ) ≤ (N:ℝ)^(s*t-1/10^8) := by
    rw [show s*t-1/10^8 = θ - y by linarith]
    exact hdL
  have htotal := hrev (η:=η) (a:=t) (s:=s) (P:=U) (d:=d)
    (by linarith only [hη]) ht' (htz.trans (by norm_num [z])) h₂ h₃ hU hfull hdpos hbound
  change w * oddTotientMass (d+1) (rosserArithmeticWeight U (d+1) false) * densityLimit z ≤
    rosserDensityProduct P * (w * _)
  calc
    _ ≤ w * (rosserDensityProduct U * b) * densityLimit z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htotal hw) hdz
    _ = w * (rosserDensityProduct U * densityLimit z) * b := by ring
    _ ≤ w * (rosserDensityProduct P * (1.125/t)) * b :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hden hz hf hF ht) hw) hb
    _ = rosserDensityProduct P * (w * (1.125/t * b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprice hw) hP

/-- Admissibility gives the residual square condition for every stopped set.
This estimate does not require an upper bound on the remaining gap. -/
theorem lost_price_coarse :
    ∀ᶠ L : ℕ in atTop, ∀ {k : ℕ} {η : ℝ} {test : Multiset ℝ → Prop} {F : Finset ℕ},
      F ∈ stops k L η test → ∀ hF : F.Nonempty,
      let t := Real.log (F.min' hF) / Real.log L
      0.01 ≤ t →
      Cut.lost (ps η L) (level L) F * densityLimit z ≤
        rosserDensityProduct (ps η L) * ((∏ q ∈ F, 1 / ((q:ℝ)-1)) * (1.125/t)) := by
  filter_upwards [remain_density] with L hden k η test F hstop hF t ht
  let P := ps η L
  let U := remain P F
  let M := ∏ p ∈ F, p
  let m := F.min' hF
  let d := (level L - 1) / M
  let w := ∏ p ∈ F, 1 / ((p:ℝ)-1)
  obtain ⟨hsub,hleg⟩ := mem_filter.mp hstop
  have hf : F ⊆ P := mem_powerset.mp hsub
  have hM : 0 < M := prod_pos fun p hp => (band_gt (hf hp)).1.pos
  have hm : m ∈ F := F.min'_mem hF
  have hu : F.filter (m ≤ ·) = F := filter_true_of_mem fun p h => min'_le _ _ h
  have hsq : m^2 ≤ d := by
    have h := hleg.legal m hm (by rw [hu]; exact Nat.not_even_iff_odd.mpr hleg.odd)
    rw [hu] at h
    change M * m^2 < level L at h
    rw [show d = (level L - 1) / M from rfl, Nat.le_div_iff_mul_le hM, mul_comm]
    omega
  have hd : 0 < d := lt_of_lt_of_le (pow_pos (band_gt (hf hm)).1.pos _) hsq
  have hU (p) (hp : p ∈ U) := band_gt (mem_filter.mp hp).1
  have hq (p) (hp : p ∈ U) : p^2 ≤ d :=
    (Nat.pow_le_pow_left ((mem_filter.mp hp).2 m hm).le _).trans hsq
  have htotal := Wang2.Reverse.lower_le_V hU hd hq
  have hw : 0 ≤ w := prod_nonneg fun p hp => (phiWeight_bounds (band_gt (hf hp)).2).1
  have hz : 0 ≤ densityLimit z := by unfold densityLimit z; positivity
  have hden' : rosserDensityProduct U * densityLimit z ≤ rosserDensityProduct P * (1.125/t) :=
    hden (by norm_num [z] : z ≤ 1) hf hF ht
  change w * Wang2.Reverse.mass false d U * densityLimit z ≤
    rosserDensityProduct P * (w * (1.125/t))
  calc
    _ ≤ w * rosserDensityProduct U * densityLimit z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htotal hw) hz
    _ = w * (rosserDensityProduct U * densityLimit z) := mul_assoc _ _ _
    _ ≤ w * (rosserDensityProduct P * (1.125/t)) := mul_le_mul_of_nonneg_left hden' hw
    _ = _ := mul_left_comm _ _ _

theorem stop_gap_nonneg {L k : ℕ} {η : ℝ} {test : Multiset ℝ → Prop} {F : Finset ℕ}
    (hL : 1 < L) (hstop : F ∈ stops k L η test) (hF : F.Nonempty) :
    0 ≤ θ - (∑ p ∈ F, Real.log p / Real.log L) - 2*(Real.log (F.min' hF) / Real.log L) := by
  have hL' : 1 < (L:ℝ) := by exact_mod_cast hL
  have hp := zero_lt_one.trans hL'
  obtain ⟨hsub,hleg⟩ := mem_filter.mp hstop
  have hf : F ⊆ ps η L := mem_powerset.mp hsub
  let m := F.min' hF
  have hm : m ∈ F := F.min'_mem hF
  have hu : F.filter (m ≤ ·) = F := filter_true_of_mem fun p h => min'_le _ _ h
  have h := hleg.legal m hm (by rw [hu]; exact Nat.not_even_iff_odd.mpr hleg.odd)
  rw [hu] at h
  let y := ∑ p ∈ F, Real.log p / Real.log L
  let t := Real.log m / Real.log L
  have hy : (L:ℝ)^y = ((∏ p ∈ F, p : ℕ):ℝ) := by
    unfold y
    rw [Real.rpow_sum_of_pos hp, Nat.cast_prod]
    exact prod_congr rfl fun p h => price_pow_log hL' (band_gt (hf h)).1.pos
  have ht : (L:ℝ)^t = m := price_pow_log hL' (band_gt (hf hm)).1.pos
  have hlt : (L:ℝ)^(y+t*(2:ℕ)) ≤ (L:ℝ)^θ := by
    rw [Real.rpow_add hp, Real.rpow_mul_natCast hp.le, ht, hy]
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast (show (∏ p ∈ F, p) * m^2 ≤ level L from h.le)
  have hs : y+t*(2:ℕ) ≤ θ := le_of_not_gt fun hl =>
    hlt.not_gt (Real.rpow_lt_rpow_of_exponent_lt hL' hl)
  push_cast at hs
  change 0 ≤ θ - y - 2*t
  linarith

/-- The linear rate is valid throughout, since it dominates the coarse
estimate as soon as the remaining gap exceeds 0.6 times the last exponent. -/
theorem lost_price :
    ∀ᶠ L : ℕ in atTop, ∀ {k : ℕ} {η : ℝ} {test : Multiset ℝ → Prop} {F : Finset ℕ},
      η ≤ 1/10^10 → F ∈ stops k L η test → ∀ hF : F.Nonempty,
      let t := Real.log (F.min' hF) / Real.log L
      let Δ := θ - (∑ p ∈ F, Real.log p / Real.log L) - 2*t
      0.01 ≤ t →
      Cut.lost (ps η L) (level L) F * densityLimit z ≤
        rosserDensityProduct (ps η L) * ((∏ q ∈ F, 1 / ((q:ℝ)-1)) *
          ((4.009*(Δ/t)+0.008)/(2*t))) := by
  filter_upwards [eventually_gt_atTop 1,lost_price_wide,lost_price_coarse] with
    L hL hwide hcoarse k η test F hη hstop hF t Δ ht
  rcases le_total Δ (0.999*t) with hd | hd
  · have hΔ : 0 ≤ Δ := stop_gap_nonneg hL hstop hF
    have ht' : 0 < t := by linarith
    have hf : F ⊆ ps η L := mem_powerset.mp (mem_filter.mp hstop).1
    refine le_trans (hwide hη hstop hF ht hΔ hd) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun p h =>
        (phiWeight_bounds (band_gt (hf h)).2).1))
      (rosserDensityProduct_nonneg _ fun p h => (band_gt h).2))
    have hr : Δ/(t+Δ) ≤ Δ/t := div_le_div_of_nonneg_left hΔ ht' (by linarith)
    exact div_le_div_of_nonneg_right (by linarith only [hr]) (by positivity)
  have ht' : 0 < t := by linarith
  have hf : F ⊆ ps η L := mem_powerset.mp (mem_filter.mp hstop).1
  refine le_trans (hcoarse hstop hF ht) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun p h =>
      (phiWeight_bounds (band_gt (hf h)).2).1))
    (rosserDensityProduct_nonneg _ fun p h => (band_gt h).2))
  rw [show (1.125:ℝ)/t = 2.25/(2*t) by ring]
  exact div_le_div_of_nonneg_right
    (by linarith only [(le_div_iff₀ ht').mpr hd]) (by positivity)

theorem tight_round {x y a b : ℝ} (hx : 0.01 ≤ x) (hy : 0.01 ≤ y)
    (hxy : y ≤ x + 1/1000000) (ha : 0 ≤ a) (hab : a ≤ b) :
    (4.009*(a/(x+a))+0.008)/(2*x) ≤ (4.01*(b/(y+b))+0.009)/(2*y) := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hz : y ≤ 1.0001*x := by linarith
  have hb' : 0 ≤ b := ha.trans hab
  have h₁ : a/(x+a) ≤ 1.0001*(b/(y+b)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hz ha
    nlinarith only [this,mul_le_mul_of_nonneg_right hab hx'.le,mul_nonneg ha hb']
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hb : 0 ≤ b/(y+b) := by positivity
  have h₂ : (4.009*(a/(x+a))+0.008)*1.0001 ≤ (4.01*(b/(y+b))+0.009) := by
    linarith only [h₁,hb]
  calc
    _ ≤ (4.009*(a/(x+a))+0.008)*(2*(1.0001*x)) := by gcongr
    _ = ((4.009*(a/(x+a))+0.008)*1.0001)*(2*x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)

theorem lost_aligned :
    ∀ᶠ L : ℕ in atTop, ∀ {k : ℕ} {η : ℝ} {test : Multiset ℝ → Prop} {F : Finset ℕ},
      η ≤ 1/10^10 → F ∈ stops k L η test → ∀ hF : F.Nonempty,
      let x := Real.log (F.min' hF) / Real.log L
      let A := θ - (∑ p ∈ F, Real.log p / Real.log L) - 2*x
      ∀ t Δ : ℝ, 0.01 ≤ x → 0.01 ≤ t → t ≤ x+1/1000000 → A ≤ Δ →
      Cut.lost (ps η L) (level L) F * densityLimit z ≤
        rosserDensityProduct (ps η L) * ((∏ q ∈ F, 1 / ((q:ℝ)-1)) * fee t Δ) := by
  filter_upwards [eventually_gt_atTop 1,lost_price_wide,lost_price_coarse,lost_price] with
    L hL hwide hcoarse hlin k η test F hη hstop hF x A t Δ hx ht htx hAΔ
  have hf : F ⊆ ps η L := mem_powerset.mp (mem_filter.mp hstop).1
  have hw : 0 ≤ ∏ q ∈ F, 1 / ((q:ℝ)-1) :=
    prod_nonneg fun p h => (phiWeight_bounds (band_gt (hf h)).2).1
  have hp := rosserDensityProduct_nonneg (ps η L) fun p h => (band_gt h).2
  have hA : 0 ≤ A := stop_gap_nonneg hL hstop hF
  have hx' : 0 < x := by linarith
  have ht' : 0 < t := by linarith
  unfold fee
  rcases min_choice (1.126/t) (if Δ ≤ 0.99*t then (4.01*(Δ/(t+Δ))+0.009)/(2*t)
      else (4.01*(Δ/t)+0.009)/(2*t)) with h | h
  · rw [h]
    exact le_trans (hcoarse hstop hF hx) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hx' ht').mpr (by linarith)) hw) hp)
  rw [h]
  split
  · have hd : A ≤ 0.999*x := by linarith
    exact le_trans (hwide hη hstop hF hx hA hd) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (tight_round hx ht htx hA hAΔ) hw) hp)
  exact le_trans (hlin hη hstop hF hx) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Wang2.Cut.price_round hx ht htx hA hAΔ) hw) hp)

theorem fee_anti {a t δ Δ : ℝ} (ha : 0 < a) (hat : a ≤ t) (hΔ : 0 ≤ Δ) (hδ : Δ ≤ δ) :
    fee t Δ ≤ fee a δ := by
  have ht : 0 < t := ha.trans_le hat
  have hd : 0 ≤ δ := hΔ.trans hδ
  unfold fee
  apply min_le_min (div_le_div_of_nonneg_left (by norm_num) ha hat)
  split_ifs with h h'
  · have hr : Δ/(t+Δ) ≤ δ/(a+δ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hat hΔ, mul_le_mul_of_nonneg_right hδ ht.le]
    exact div_le_div₀ (by positivity) (by linarith only [hr]) (by positivity) (by linarith)
  · have hr : Δ/(t+Δ) ≤ δ/a := div_le_div₀ hd hδ ha (by linarith)
    exact div_le_div₀ (by positivity) (by linarith only [hr]) (by positivity) (by linarith)
  · linarith
  · have hr : Δ/t ≤ δ/a := div_le_div₀ hd hδ ha hat
    exact div_le_div₀ (by positivity) (by linarith only [hr]) (by positivity) (by linarith)

end EXBrick.SW613.High
end

end
end
