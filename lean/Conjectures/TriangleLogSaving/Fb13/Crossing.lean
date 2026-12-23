import Conjectures.TriangleLogSaving.Fb13.FBBase

noncomputable section
namespace FB
open scoped Classical
open Finset Filter
open Real (log)

private theorem crossing_model {n : ℕ} {b ε : ℝ} (hp : 0 < pc n)
    (hw : ∀ x ∈ window n,
      |log n * (3*(1+coeff (small n) x) - 4*(1+coeff (level center b n) x)) -
       (slope * log ((x:ℝ)/n) + factor*b)| ≤ ε) :
    |log n * (3*model n (small n) - 4*model n (level center b n)) -
      (slope * lgMean n + factor*b)*pc n| ≤ ε * pc n := by
  have hmean : lgMean n * pc n = ∑ x ∈ pairs n, log ((x:ℝ)/n) :=
    div_mul_cancel₀ _ hp.ne'
  have hconst (t : ℝ) : t * pc n = ∑ _x ∈ pairs n, t := by
    simp [pc, mul_comm]
  rw [add_mul, mul_assoc slope, hmean, hconst (factor * b), hconst ε]
  unfold model
  rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun x hx => hw x (mem_filter.mp hx).1)

private theorem crossing_error {a b c d L M s F μ y ε : ℝ} (hp : 0 < M)
    (hs : |L * (a - c)| ≤ ε * M) (hl : |L * (b - d)| ≤ ε * M)
    (hw : |L * (3*c - 4*d) - (s * μ + F*y)*M| ≤ ε * M)
    (hm : |μ + 1| ≤ ε) :
    |L * (3*a - 4*b) - (F*y - s)*M| ≤ (8 + |s|) * ε * M := by
  have he : |s * (μ+1) * M| ≤ |s| * ε * M := by
    rw [abs_mul, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (abs_nonneg _)) hp.le
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp hl
  obtain ⟨hw₁, hw₂⟩ := abs_le.mp hw
  obtain ⟨he₁, he₂⟩ := abs_le.mp he
  apply abs_le.mpr
  constructor
  · linarith only [hs₁, hl₂, hw₁, he₁]
  · linarith only [hs₂, hl₁, hw₂, he₂]

private theorem crossing_sign {L D F z M : ℝ} (hl : 0 < L) (hf : 0 < F) (hp : 0 < M)
    (hz : z ≠ 0) (h : |L * D - F*z*M| < |F*z*M|) : 0 < z * D := by
  rcases lt_or_gt_of_ne hz with hz | hz
  · rw [abs_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hf hz) hp)] at h
    have hd : L * D < 0 := by linarith only [(abs_lt.mp h).2]
    exact mul_pos_of_neg_of_neg hz (neg_of_mul_neg_right hd hl.le)
  · rw [abs_of_pos (mul_pos (mul_pos hf hz) hp)] at h
    have hd : 0 < L * D := by linarith only [(abs_lt.mp h).1]
    exact mul_pos hz (pos_of_mul_pos_right hd hl.le)

theorem crossing (h0 : 1/3 < center) (h1 : center < 1/2)
    (hw : WeightLimit) (hp : Many) (hm : LogMean) (hs : Ratio small)
    (hl : ∀ b : ℝ, Ratio (level center b)) : Cross := by
  intro b hb
  have hf : 0 < factor := by
    unfold factor
    exact div_pos (by norm_num) (mul_pos (by linarith only [h0]) (by linarith only [h1]))
  have hz := sub_ne_zero.mpr hb
  have hd := abs_pos.mpr (mul_ne_zero hf.ne' hz)
  let ε := (|factor * (b - shift)| / 2) / (8 + |slope|)
  have hk : 0 < 8 + |slope| := by positivity
  have he : 0 < ε := div_pos (half_pos hd) hk
  have hsize : (8 + |slope|) * ε < |factor * (b - shift)| := by
    unfold ε
    rw [mul_div_cancel₀ _ hk.ne']
    exact half_lt_self hd
  filter_upwards [(eventually_gt_atTop (1:ℕ)).filter_mono typical_le,
    (hw b ε he).filter_mono typical_le, hp, hm ε he, hs ε he, hl b ε he]
      with n hn hwn hpn hmn hsn hln
  have hnr : (1:ℝ) < n := by exact_mod_cast hn
  have hlog := Real.log_pos hnr
  have hpc : 0 < pc n := by
    have ht : 0 < 20 * pc n * (log n)^2 := lt_of_lt_of_le (by linarith only [hnr]) hpn
    exact pos_of_mul_pos_right (pos_of_mul_pos_left ht (sq_nonneg _)) (by norm_num)
  have hbound := crossing_error hpc hsn hln (crossing_model hpc hwn) hmn
  have heq : factor*b - slope = factor*(b-shift) := by
    rw [mul_sub, shift, mul_div_cancel₀ _ hf.ne']
  rw [heq] at hbound
  apply crossing_sign hlog hf hpc hz
  refine hbound.trans_lt ?_
  rw [abs_mul _ (pc n), abs_of_pos hpc]
  exact mul_lt_mul_of_pos_right hsize hpc

end FB
end
