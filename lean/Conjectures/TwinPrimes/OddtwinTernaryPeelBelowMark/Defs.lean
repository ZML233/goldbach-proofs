import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable.Bridge

namespace Below
open EightSecondProof Finset
open scoped Classical
noncomputable section

def peeled (n : ℕ) (m : Multiset ℕ) : ℝ :=
  if ∃ i : ↥(mLabels m), mWt n m i < 61/200 then
    let T := ∑ S : Finset ↥(mLabels m),
      let t := ∑ a ∈ S, mWt n m a
      if 0 < t ∧ t ≤ 79/200 then (-1:ℝ)^S.card else 0
    6 * (if m.card = 1 then (1:ℝ) else 0) - (1 - (-1:ℝ)^m.card) * (3 + T)
  else 0

def side (n : ℕ) (a m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    let t := (∑ a ∈ S, mWt n m a)
    if t ∈ Set.Ioc 0 (17/50) then
      if decide (∃ i : ↥(mLabels a), mWt n a i ≤ t) = true then t * (-1:ℝ)^Sᶜ.card else 0
    else 0

private lemma label_sum_bound (m : Multiset ℕ) (g : Finset ↥(mLabels m) → ℝ)
    (hg : ∀ S, |g S| ≤ 1) : |∑ S, g S| ≤ (2:ℝ)^m.card := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun S _ => hg S).trans ?_)
  rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_mLabels,
    nsmul_eq_mul, mul_one]
  norm_cast

private lemma peel_estimate {p s T K : ℝ} (hp : |p| ≤ 1) (hs : |s| = 1)
    (hT : |T| ≤ K) (hK : 1 ≤ K) :
    |6 * p - (1 - s) * (3 + T)| ≤ 14 * K := by
  have hp' : |6 * p| ≤ 6 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    linarith
  have hs' : |1 - s| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, hs]
    norm_num
  have hT' : |3 + T| ≤ 3 + K := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact add_le_add le_rfl hT
  have hprod : |(1 - s) * (3 + T)| ≤ 2 * (3 + K) := by
    rw [abs_mul]
    exact mul_le_mul hs' hT' (abs_nonneg _) (by norm_num)
  refine (abs_sub _ _).trans ?_
  linarith only [hp', hprod, hK]

lemma peel_bound (n : ℕ) (m : Multiset ℕ) : |peeled n m| ≤ 14 * (2:ℝ)^m.card := by
  unfold peeled
  split
  · dsimp only
    refine peel_estimate ?_ ?_ ?_ (one_le_pow₀ (by norm_num))
    · split <;> norm_num
    · rw [abs_pow, abs_neg, abs_one, one_pow]
    · refine label_sum_bound m _ fun S => ?_
      split <;> norm_num
  · rw [abs_zero]
    positivity

lemma side_bound (n : ℕ) (a m : Multiset ℕ) : |side n a m| ≤ (2:ℝ)^m.card := by
  unfold side
  refine label_sum_bound m _ fun S => ?_
  dsimp only
  split
  next ht =>
    split
    · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos ht.1]
      exact ht.2.trans (by norm_num)
    · norm_num
  next => norm_num

end
end Below
