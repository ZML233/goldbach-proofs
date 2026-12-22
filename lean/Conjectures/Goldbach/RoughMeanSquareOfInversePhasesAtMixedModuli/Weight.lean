import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
open Finset BettinChandee
noncomputable section
open scoped ComplexConjugate
namespace Mixed

def var (W : ℕ) (a : ℕ → ℂ) := ‖a 1‖ + ∑ i ∈ Ico 1 W, ‖a (i+1)-a i‖
def combine (a b : ℕ → ℂ) (i : ℕ) := a (i+1)*conj (b (i+1))

lemma jumps (a : ℕ → ℂ) (W : ℕ) :
    var W a = ‖a 1‖ + ∑ i ∈ range (W-1), ‖a (i+1+1)-a (i+1)‖ := by
  rw [var,sum_Ico_eq_sum_range]
  simp only [add_comm 1]

lemma val_le {a : ℕ → ℂ} {W i : ℕ} (A : var W a ≤ 1) (hi : i < W) :
    ‖a (i+1)‖ ≤ 1 := by
  have H (n : ℕ) : ‖a (n+1)‖ ≤ ‖a 1‖ + ∑ j ∈ range n, ‖a (j+1+1)-a (j+1)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← add_assoc]
      calc
        _ = ‖a (n+1)+ (a (n+1+1)-a (n+1))‖ := by rw [add_comm (a (n+1)),sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add ih le_rfl)
  rw [jumps] at A
  exact (H i).trans ((add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
    (range_mono (show i ≤ W-1 by omega)) (by intros;exact norm_nonneg _))).trans A)

lemma combVar {a b : ℕ → ℂ} {W : ℕ} (A : var W a ≤ 1) (B : var W b ≤ 1) :
    ∑ i ∈ range (W-1), ‖combine a b (i+1)-combine a b i‖ ≤ 2 := by
  calc
    _ ≤ ∑ i ∈ range (W-1), (‖a (i+1+1)-a (i+1)‖ + ‖b (i+1+1)-b (i+1)‖) := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      rw [show combine a b (i+1)-combine a b i =
        (a (i+1+1)-a (i+1))*conj (b (i+1+1)) + a (i+1)*conj (b (i+1+1)-b (i+1)) by
        unfold combine;rw [map_sub];ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
      exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (val_le B (by omega)))
        (mul_le_of_le_one_left (norm_nonneg _) (val_le A (by omega)))
    _ ≤ _ := by
      rw [sum_add_distrib]
      rw [jumps] at A B
      linarith only [A,B,norm_nonneg (a 1),norm_nonneg (b 1)]

lemma abel {a b K : ℕ → ℂ} {W : ℕ} {R : ℝ} (hW : 1 ≤ W)
    (A : var W a ≤ 1) (B : var W b ≤ 1)
    (H : ∀ n ≤ W, ‖∑ i ∈ range n, K i‖ ≤ R) :
    ‖∑ i ∈ range W, combine a b i * K i‖ ≤ 3*R := by
  have h := sum_range_by_parts (combine a b) K W
  simp only [smul_eq_mul] at h
  rw [h]
  have hr := (norm_nonneg _).trans (H W le_rfl)
  apply (norm_sub_le _ _).trans
  rw [show (3:ℝ)*R = 1*R+2*R by ring]
  apply add_le_add
  · rw [norm_mul]
    apply mul_le_mul _ (H W le_rfl) (norm_nonneg _) (by norm_num)
    rw [combine,norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (val_le A (by omega)) (norm_nonneg _) (val_le B (by omega))
  · refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (combVar A B) hr))
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (H _ (by have := mem_range.mp hi;omega)) (norm_nonneg _)

end Mixed
