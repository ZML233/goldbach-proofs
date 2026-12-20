import Mathlib

/- Adapted from TriangleLogSaving.Ir6.Magnitude by shioko-chan (6bcc0804c),
with local names for the full stationary phase estimate. -/

open Real MeasureTheory Finset
namespace SixteenSP
noncomputable section

lemma large {δ C : ℝ} (hd : 0 < δ) (hc : 0 < C) :
    ∃ X₀ : ℝ, 10 ≤ X₀ ∧ ∀ X T : ℝ, X₀ ≤ X → δ*X ≤ T →
      2 ≤ δ*X ∧ X^((1/2:ℝ)+1/4) ≤ T ∧
      X / T^2 + 1/X ≤ 1/4 ∧ C*(X/T^2 + 1/X) ≤ 1/8 := by
  let R := 1/δ^2 + 1
  have rp : 0 < R := by unfold R; positivity
  refine ⟨max 10 (max (2/δ) (max ((1/δ)^4) (max (4*R) (8*C*R)))), le_max_left _ _, ?_⟩
  intro X T hx hT
  simp only [max_le_iff] at hx
  have xp : 0 < X := by linarith [hx.1]
  have hp : 0 < T := (by positivity : 0 < δ*X).trans_le hT
  have eq : X/(δ*X)^2 + 1/X = R/X := by unfold R; field_simp
  have hb : X/T^2 + 1/X ≤ R/X := by
    rw [← eq]
    exact add_le_add_left (div_le_div_of_nonneg_left xp.le (by positivity)
      (pow_le_pow_left₀ (by positivity) hT 2)) _
  refine ⟨by linarith [(div_le_iff₀ hd).mp hx.2.1],?_,hb.trans ?_,?_⟩
  · have h := Real.rpow_le_rpow (by positivity) hx.2.2.1 (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (1:ℝ)/δ)] at h
    norm_num at h
    apply le_trans _ hT
    have hm := mul_le_mul_of_nonneg_right h
      (show 0 ≤ X^((1/2:ℝ)+1/4) by positivity)
    rw [← Real.rpow_add xp,show (1/4:ℝ)+(1/2+1/4)=1 by norm_num,Real.rpow_one,
      one_div,inv_mul_le_iff₀ hd] at hm
    simpa only [one_div] using hm
  · rw [div_le_iff₀ xp]
    linarith [hx.2.2.2.1]
  · apply (mul_le_mul_of_nonneg_left hb hc.le).trans
    rw [← mul_div_assoc,div_le_iff₀ xp]
    linarith [hx.2.2.2.2]

lemma length_cap {X a b T : ℝ} (hx : 0 < X)
    (ha : X/2 ≤ exp (-a)) (hb : exp (-b) ≤ 2*X)
    (hs : 5 / (28*π*X)*T ≤ a-b) : T ≤ 100*X := by
  have h : exp (a-b) ≤ 4 := by
    rw [show a-b = -b - -a by ring,exp_sub,div_le_iff₀ (exp_pos _)]
    linarith
  have hl : a-b ≤ 3 := by linarith [Real.add_one_le_exp (a-b)]
  have h' := hs.trans hl
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h'
  linarith [mul_le_mul_of_nonneg_right Real.pi_le_four hx.le]

end
end SixteenSP
