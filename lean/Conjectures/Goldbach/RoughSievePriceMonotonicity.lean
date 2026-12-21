import Mathlib

open Real

private theorem priceTerm (d s t : ℝ) (hd : 0 < d) (hs : 0 < s) (hst : s < t)
    (ha : 1/4 ≤ d*s) (hb : d*t < 1) :
    t * log ((1-d*t)/(d*t)) < s * log ((1-d*s)/(d*s)) := by
  have ht := hs.trans hst
  have hu : 0 < 1-d*t := sub_pos.mpr hb
  have hv : 0 < 1-d*s := sub_pos.mpr ((mul_lt_mul_of_pos_left hst hd).trans hb)
  let A := (1-d*t)/(d*t)
  let B := (1-d*s)/(d*s)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hl : log B < 4/3 := by
    have hh : B ≤ 3 := (div_le_iff₀ (by positivity : 0 < d*s)).mpr (by linarith)
    exact (log_le_log hB hh).trans_lt (by linarith [log_three_lt_d9])
  have hi := log_le_sub_one_of_pos (div_pos hA hB)
  rw [log_div hA.ne' hB.ne'] at hi
  have he : t * (A/B-1) = -(t-s)/(1-d*s) := by
    unfold A B
    field_simp
    <;> ring
  have hj : -(t-s)/(1-d*s) ≤ -(t-s)*(4/3) := by
    rw [div_le_iff₀ hv]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hst.le) (sub_nonneg.mpr ha)]
  change t * log A < s * log B
  linarith only [mul_le_mul_of_nonneg_left hi ht.le, he, hj,
    mul_lt_mul_of_pos_left hl (sub_pos.mpr hst)]

theorem Conjectures.Goldbach.RoughSievePriceMonotonicity : (by
  classical
  exact ∀ (z c s t : ℝ), 0 < z → z ≤ c → s < t →
    1/4 ≤ z*s → c*t < 1 →
    let C : ℝ → ℝ := fun r =>
      r * Real.log ((1-z*r)/(z*r)) -
        (r/2) * Real.log ((c*(1-z*r))/(z*(1-c*r)))
    C t < C s) := by
  intro z c s t hz hzc hst hs ht C
  have hc := hz.trans_le hzc
  have hs' : 0 < s := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hz.le h]
  have ht' := hs'.trans hst
  have hz' := (mul_le_mul_of_nonneg_right hzc ht'.le).trans_lt ht
  have a := priceTerm z s t hz hs' hst hs hz'
  have b := priceTerm c s t hc hs' hst (hs.trans (mul_le_mul_of_nonneg_right hzc hs'.le)) ht
  have he (r : ℝ) (hr : 0 < r) (hcr : c*r < 1) :
      2 * C r = r * log ((1-z*r)/(z*r)) + r * log ((1-c*r)/(c*r)) := by
    have h1 := sub_pos.mpr hcr
    have h2 := sub_pos.mpr ((mul_le_mul_of_nonneg_right hzc hr.le).trans_lt hcr)
    unfold C
    rw [log_div h2.ne' (by positivity), log_div (by positivity : c*(1-z*r) ≠ 0)
      (by positivity : z*(1-c*r) ≠ 0), log_div h1.ne' (by positivity),
      log_mul hc.ne' h2.ne', log_mul hz.ne' h1.ne', log_mul hz.ne' hr.ne',
      log_mul hc.ne' hr.ne']
    ring
  linarith only [he t ht' ht, he s hs' ((mul_lt_mul_of_pos_left hst hc).trans ht), a, b]
