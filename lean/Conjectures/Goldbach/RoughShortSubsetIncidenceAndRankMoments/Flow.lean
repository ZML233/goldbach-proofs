import Conjectures.Goldbach.RoughShortSubsetIncidenceAndRankMoments.Marked
open Finset
namespace ShortRank

variable {I J : Finset ℕ} {D : Finset (Finset ℕ)} {F : ℕ → Finset ℕ}
  {b : ℕ → ℝ} {M G : Finset ℕ → ℝ}

lemma transport (sub : J ⊆ I) (bn : ∀ i ∈ I, 0 ≤ b i)
    (cost : ∀ S ∈ D, (∑ i ∈ I.filter (fun i => S ⊆ F i), b i) ≤ M S)
    (gn : ∀ S ∈ D, 0 ≤ G S) :
    ∑ i ∈ J, b i * (∑ S ∈ D.filter (fun S => S ⊆ F i), G S) ≤ ∑ S ∈ D, G S * M S := by
  calc
    _ ≤ ∑ i ∈ I, b i * (∑ S ∈ D.filter (fun S => S ⊆ F i), G S) :=
      sum_le_sum_of_subset_of_nonneg sub fun i h _ =>
        mul_nonneg (bn i h) (sum_nonneg fun S g => gn S (mem_filter.mp g).1)
    _ = ∑ S ∈ D, G S * ∑ i ∈ I.filter (fun i => S ⊆ F i), b i := by
      simp only [sum_filter,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      simp only [mul_comm]
    _ ≤ _ := sum_le_sum fun S h => mul_le_mul_of_nonneg_left (cost S h) (gn S h)

lemma drop_long (W : Finset (Finset ℕ)) (R : Finset ℕ)
    (sub : D.filter (fun S => S ⊆ R) ⊆ W)
    (h : ∀ S ∈ W, S ∉ D.filter (fun S => S ⊆ R) → G S ≤ 0) :
    ∑ S ∈ W, G S ≤ ∑ S ∈ D.filter (fun S => S ⊆ R), G S :=
  sum_le_sum_of_subset_of_nonpos sub h

end ShortRank
