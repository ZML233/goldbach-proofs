import Mathlib

/- The squared transition has its quarter-height crossing at one half.
The two factors below therefore give the central half of the window. -/
namespace Winding
open Real Set
noncomputable section

def win (x : ℝ) := (smoothTransition (2*x) * smoothTransition (2*(1-x)))^2

lemma win_smooth (n : ℕ) : ContDiff ℝ n win := by
  have ht : ContDiff ℝ n smoothTransition := smoothTransition.contDiff
  unfold win
  fun_prop

lemma win_mid : win (1/2) = 1 := by
  norm_num [win]

lemma win_pos (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < win x :=
  pow_pos (mul_pos (smoothTransition.pos_of_pos (by linarith [hx.1]))
    (smoothTransition.pos_of_pos (by linarith [hx.2]))) _

lemma win_zero (x : ℝ) (hx : x ∉ Ioo (0:ℝ) 1) : win x = 0 := by
  unfold win
  by_cases h : 0 < x
  · have h' : 1 ≤ x := le_of_not_gt fun h' => hx ⟨h,h'⟩
    rw [smoothTransition.zero_of_nonpos (show 2*(1-x) ≤ 0 by linarith)]
    ring
  rw [smoothTransition.zero_of_nonpos (show 2*x ≤ 0 by linarith)]
  ring

lemma win_left {x : ℝ} (hx : x ≤ 1/2) : win x = smoothTransition (2*x)^2 := by
  unfold win
  rw [smoothTransition.one_of_one_le (show 1 ≤ 2*(1-x) by linarith), mul_one]

lemma win_right {x : ℝ} (hx : 1/2 ≤ x) : win x = smoothTransition (2*(1-x))^2 := by
  unfold win
  rw [smoothTransition.one_of_one_le (show 1 ≤ 2*x by linarith), one_mul]

lemma win_inc : MonotoneOn win (Icc 0 (1/2)) := by
  intro x hx y hy h
  rw [win_left hx.2, win_left hy.2]
  exact pow_le_pow_left₀ (smoothTransition.nonneg _) (smoothTransition.monotone (by linarith)) _

lemma win_dec : AntitoneOn win (Icc (1/2) 1) := by
  intro x hx y hy h
  rw [win_right hx.1, win_right hy.1]
  exact pow_le_pow_left₀ (smoothTransition.nonneg _) (smoothTransition.monotone (by linarith)) _

lemma win_bounds (x : ℝ) : 0 ≤ win x ∧ win x ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  rcases le_total x (1/2) with h|h
  · rw [win_left h]
    exact pow_le_one₀ (smoothTransition.nonneg _) (smoothTransition.le_one _)
  rw [win_right h]
  exact pow_le_one₀ (smoothTransition.nonneg _) (smoothTransition.le_one _)

lemma transition_cross (x : ℝ) : 1/4 ≤ smoothTransition x ^ 2 ↔ 1/2 ≤ x := by
  have h : 1/4 ≤ smoothTransition x ^ 2 ↔ 1/2 ≤ smoothTransition x := by
    rw [show (1:ℝ)/4 = (1/2:ℝ)^2 by norm_num,
      sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/2) (smoothTransition.nonneg x)]
  rw [h, smoothTransition, le_div_iff₀ (smoothTransition.pos_denom x)]
  constructor
  · intro he
    by_contra! hx
    have hl : expNegInvGlue x < expNegInvGlue (1-x) := by
      by_cases hp : 0 < x
      · have hp' : 0 < 1-x := by linarith
        simp only [expNegInvGlue, not_le.mpr hp, not_le.mpr hp', ite_false,
          Real.exp_lt_exp, neg_lt_neg_iff, inv_lt_inv₀ hp' hp]
        linarith
      rw [expNegInvGlue.zero_of_nonpos (le_of_not_gt hp)]
      exact expNegInvGlue.pos_of_pos (by linarith)
    linarith
  · intro hx
    linarith [expNegInvGlue.monotone (show 1-x ≤ x by linarith)]

lemma win_cross (x : ℝ) : 1/4 ≤ win x ↔ 1/4 ≤ x ∧ x ≤ 3/4 := by
  rcases le_total x (1/2) with hx|hx
  · rw [win_left hx, transition_cross]
    constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨h,_⟩
      linarith
  rw [win_right hx, transition_cross]
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨_,h⟩
    linarith

end
end Winding
