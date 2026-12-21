import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.BaseDefs

namespace BoxBase
open EightSecondProof Finset
open scoped Classical
noncomputable section

def T0 (l e dY : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ U : Finset ↥(mLabels m),
    if (∀ x ∈ U, dY < mWt n m x) ∧ (∑ x ∈ U, mWt n m x) ∈ Set.Ico l e then
      ((∑ x ∈ U, mWt n m x)-425/1000) * (-1:ℝ)^Uᶜ.card else 0

def baseZ (n : ℕ) (I : Set ℝ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    let t := ∑ x ∈ S, mWt n m x
    if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * (t-425/1000) * (-1:ℝ)^Sᶜ.card else 0

def baseRaw (a b : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m), if (∑ x ∈ S, mWt n m x) ∈ Set.Ico a b then
    ((∑ x ∈ S, mWt n m x)-425/1000) * (-1:ℝ)^S.card else 0

def changed (a b w : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  baseZ n (Set.Ico a b) m - w * baseRaw a b n m

def peeled (a b w dX : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  changed a b w n m - if ∀ j ∈ m, dX * (n:ℝ) < (j:ℝ) then changed a b w n m else 0

private lemma label_sum_bound (m : Multiset ℕ) (g : Finset ↥(mLabels m) → ℝ)
    (hg : ∀ S, |g S| ≤ 1) : |∑ S, g S| ≤ (2:ℝ)^m.card := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun S _ => hg S).trans ?_)
  rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_mLabels,
    nsmul_eq_mul, mul_one]
  norm_cast

private lemma term_bound {l e t : ℝ} (hl : 0 < l) (he : e < 1/2)
    (ht : t ∈ Set.Ico l e) (k : ℕ) : |(t-425/1000) * (-1:ℝ)^k| ≤ 1 := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_le]
  constructor <;> linarith [ht.1, ht.2]

lemma T0_bound (l e dY : ℝ) (hl : 0 < l) (he : e < 1/2) (n : ℕ) (m : Multiset ℕ) :
    |T0 l e dY n m| ≤ (2:ℝ)^m.card := by
  unfold T0
  refine label_sum_bound m _ fun U => ?_
  split
  next ht => exact term_bound hl he ht.2 _
  next => norm_num

lemma peeled_bound (a b w dX : ℝ) (ha : 0 < a) (hb : b < 1/2) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (n : ℕ) (m : Multiset ℕ) :
    |peeled a b w dX n m| ≤ 6 * (2:ℝ)^m.card := by
  have hz : |baseZ n (Set.Ico a b) m| ≤ (2:ℝ)^m.card := by
    unfold baseZ
    refine label_sum_bound m _ fun S => ?_
    dsimp only
    split
    next ht =>
      have hne : (∑ x ∈ S, mWt n m x) ≠ 1/2 := ne_of_lt (ht.2.trans hb)
      rw [ite_eq_right hne, one_mul]
      exact term_bound ha hb ht _
    next => norm_num
  have hr : |w * baseRaw a b n m| ≤ (2:ℝ)^m.card := by
    rw [abs_mul, abs_of_nonneg hw0]
    refine (mul_le_of_le_one_left (abs_nonneg _) hw1).trans ?_
    unfold baseRaw
    refine label_sum_bound m _ fun S => ?_
    split
    next ht => exact term_bound ha hb ht _
    next => norm_num
  unfold peeled
  split
  · rw [sub_self, abs_zero]
    positivity
  · rw [sub_zero, changed]
    refine (abs_sub _ _).trans ?_
    linarith only [hz, hr, show 0 ≤ (2:ℝ)^m.card by positivity]

end
end BoxBase
