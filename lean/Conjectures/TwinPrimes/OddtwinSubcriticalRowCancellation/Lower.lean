import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Grid

namespace SubRow
open Hat SubRectSelected Finset
open scoped Classical

private lemma raw_congr (I : Set ℝ) (a b : ℝ → ℝ) (n : ℕ)
    (hab : ∀ t ∈ I, a t = b t) : raw I a n = raw I b n := by
  funext m
  unfold raw
  refine sum_congr rfl fun S _ => ?_
  split
  next h => rw [hab _ h]
  · rfl

private lemma low_weight (n : ℕ) :
    SubCompress.B (1/3) SubCompress.low n = marks low n := by
  refine raw_congr low (SubCompress.w (1/3)) center n fun t ht => ?_
  have ht' : t < 1/3 := ht.2
  have hn : t ≠ 1/2 := by linarith only [ht']
  rw [SubCompress.w, ite_eq_left ht', min_eq_right (by norm_num : (1:ℝ)/3 ≤ 1),
    center, ite_eq_right hn, one_mul]

private lemma high_weight (i : ℕ) (hi : 2400 ≤ i) (n : ℕ) :
    SubCompress.B (1/3) (Hat.box i) n = boxRow i n := by
  refine raw_congr (Hat.box i) (SubCompress.w (1/3)) (fun _ => 1) n fun t ht => ?_
  have ht' : (i:ℝ)/7200 ≤ t := ht.1
  have hi' : (2400:ℝ) ≤ i := by exact_mod_cast hi
  rw [SubCompress.w, ite_eq_right (by linarith only [ht', hi'] : ¬ t < 1/3)]

lemma lower (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (i : ℕ) (hi : 2400 ≤ i) (hi' : i ≤ 2698) :
    Hat.Vanish (F:=F) (row i low) := by
  have hj : SubCompress.Inside (Hat.box i) := by
    intro t ht
    have hl : (2400:ℝ) ≤ i := by exact_mod_cast hi
    have hr : (i:ℝ) ≤ 2698 := by exact_mod_cast hi'
    change (i:ℝ)/7200 ≤ t ∧ t < ((i:ℝ)+1)/7200 at ht
    constructor <;> linarith only [ht.1, ht.2, hl, hr]
  have hv := SubCompress.grid F h2 (1/3) (by norm_num) (Hat.box i) hj
  rw [SubCompress.grid_symm] at hv
  unfold SubCompress.pair at hv
  simp only [low_weight, high_weight i hi] at hv
  exact hv

end SubRow
