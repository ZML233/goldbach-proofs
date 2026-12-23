import Conjectures.TriangleLogSaving.Fb05.Terminal

namespace Band
open Finset Filter
open Real (log)

private theorem slack_save {n d k K : ℕ} (hL : 10000 ≤ log n) (hd : 1 ≤ d)
    (hk : k+1 ≤ K) : 10000 * slack n d K ≤ slack n d k := by
  have hl : 1 ≤ log n := by linarith
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hpow : 10000 * (log n)^k ≤ (log n)^K := by
    refine le_trans ?_ (pow_le_pow_right₀ hl hk)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  unfold slack
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hpow (mul_nonneg
    (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) hp.le)]

private theorem combine_errors {x y a S e z : ℝ} (hs : 0 ≤ S) (hs' : S ≤ 1)
    (hr : |x-S*y| ≤ e) (hw : |y-a| ≤ e) (he : 10000*e ≤ z) :
    |x-S*a| ≤ z := by
  refine (abs_sub_le _ (S*y) _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg hs]
  have hsmall := mul_le_of_le_one_left (abs_nonneg (y-a)) hs'
  linarith only [hr,hw,he,hsmall,(abs_nonneg _).trans hw]

private theorem cancel_aim {n : ℕ} (hn : 0 < n) (he : 1 ≤ euler n) (d : ℕ) :
    scal n * aim n d = li n / d.totient := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hq : 0 < euler n := zero_lt_one.trans_le he
  unfold scal aim
  field_simp

private theorem rough_errors {n K : ℕ} {S : Finset ℕ} (hL : 10000 ≤ log n)
    (hK : 3 ≤ K) (hs : 1/(2*log n) ≤ scal n)
    (hR : |amount S (R n) - ∑ x ∈ R n, prob n x| ≤ slack n 1 K)
    (hH : |amount S (H n) - ∑ x ∈ H n, prob n x| ≤ slack n 1 K)
    (hg : cap n ≤ ∑ x ∈ R n, wt n x)
    (hgap : (101/100:ℝ)*(∑ x ∈ R n, wt n x) ≤ 4*(∑ x ∈ H n, wt n x)) :
    scale n / 10000 ≤ amount S (R n) ∧
    amount S (R n) - 4*amount S (H n) ≤ -(amount S (R n)/10000) := by
  simp only [prob, ← mul_sum] at hR hH
  have hp : 0 ≤ scal n := (show 0 ≤ 1/(2*log n) by positivity).trans hs
  have hlo : scale n / 8 ≤ scal n * ∑ x ∈ R n, wt n x := by
    have hconst : scale n/8 = 1/(2*log n) * cap n := by unfold scale cap; ring
    rw [hconst]
    exact mul_le_mul hs hg (by unfold cap; positivity) hp
  have he : 10000*slack n 1 K ≤ scale n := by
    simpa only [slack,scale,Nat.cast_one,one_mul] using
      slack_save (k := 2) hL (le_refl 1) hK
  have hpos : 0 ≤ scale n := by unfold scale; positivity
  obtain ⟨h₁,h₂⟩ := abs_le.mp hR
  have h₃ := (abs_le.mp hH).1
  constructor
  · linarith only [h₁,hpos,he,hlo]
  · linarith only [h₂,h₃,hpos,he,hlo,mul_le_mul_of_nonneg_left hgap hp]

theorem ready (h : Rounded) (hw : GoodWt) (hg : GapWt) (hn : Normal) : Ready := by
  obtain ⟨U,hU⟩ := h
  refine ⟨U,?_⟩
  intro k
  let K := max (k+1) 4
  have hk : k+1 ≤ K := le_max_left _ _
  have hK : 3 ≤ K := le_trans (by decide : 3 ≤ 4) (le_max_right _ _)
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hU K,hw K,hg,hn,eventually_gt_atTop 0,
    ht.eventually_ge_atTop 10000] with n hr hwt hgap hnorm hn' hL
  obtain ⟨hpool,hR,hH,hAP⟩ := hr
  obtain ⟨hs,hu,he,_⟩ := hnorm
  obtain ⟨h₁,h₂⟩ := rough_errors hL hK hs hR hH hgap.1 hgap.2
  have hp : 0 ≤ scal n := (show 0 ≤ 1/(2*log n) by positivity).trans hs
  have hq : scal n ≤ 1 := hu.trans (by
    rw [div_le_iff₀ (by positivity : 0 < log n)]
    linarith)
  refine ⟨hpool,h₁,h₂,?_,?_⟩
  · intro d hd hdn
    have hd' : 1 ≤ d := by obtain ⟨j,hj⟩ := hd; omega
    have hround := (hAP d hd' hdn).1
    simp only [prob, ← mul_sum] at hround
    rw [← cancel_aim hn' he d]
    exact combine_errors hp hq hround (hwt.1 d hd hdn) (slack_save hL hd' hk)
  · intro d hd hdn
    have hd' : 1 ≤ d := by obtain ⟨j,hj⟩ := hd; omega
    have hd2 : d^2 ≤ n := (pow_le_pow_right₀ hd' (by decide : 2 ≤ 3)).trans hdn
    have hround := (hAP d hd' hd2).2
    simp only [prob, mul_assoc, ← mul_sum] at hround
    have hbound := combine_errors (a := 0) hp hq hround
      (by rw [sub_zero]; exact hwt.2 d hd hdn) (slack_save hL hd' hk)
    simpa only [mul_zero,sub_zero] using hbound

end Band
