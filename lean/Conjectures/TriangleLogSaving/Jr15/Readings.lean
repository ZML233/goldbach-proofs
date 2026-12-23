import Conjectures.TriangleLogSaving.Jr15.Sums

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

noncomputable section

def total (L : Layout) (d : Pos → ℝ) := ∑ z ∈ pts L, d z
def score (L : Layout) (d : Pos → ℝ) (a : Pos) :=
  total L d - 2 * ∑ z ∈ region L a, d z

lemma weighted (L : Layout) (d f : Pos → ℝ) (g : ℝ)
    (h : ∀ z ∈ pts L, ∑ a ∈ column z, f a = g) :
    (∑ a ∈ readers L, f a * score L d a) =
      ((∑ a ∈ readers L, f a) - 2*g) * total L d := by
  have hu (z) (hz : z ∈ pts L) : (readers L).filter (fun a => a ∈ column z) = column z := by
    ext a
    rw [mem_filter]
    exact ⟨And.right,fun hc => ⟨col_in hz hc,hc⟩⟩
  have he : (∑ a ∈ readers L, f a * (∑ z ∈ region L a, d z)) = g * total L d := by
    simp only [region,sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm,total,mul_sum]
    apply sum_congr rfl
    intro z hz
    rw [← sum_filter,hu z hz,← sum_mul,h z hz]
  simp only [score,mul_sub,sum_sub_distrib,← sum_mul]
  simp_rw [mul_left_comm (f _) 2]
  rw [← mul_sum,he,sub_mul,mul_assoc]

def countRow (r : ℕ) : ℤ := if r < 287 then 1 else 0

lemma count_link (i r : ℕ) : countRow (link i r).2 = countRow r := by
  by_cases h : r < 287
  · simp [countRow,h,link_lt h i]
  · rw [link_spare (by omega : 5 ≤ r)]

lemma count_column {L : Layout} {z : Pos} (h : z ∈ pts L) :
    ∑ a ∈ column z, (countRow a.2 : ℝ) = 3 := by
  rw [col_sum]
  simp only [count_link]
  simp only [countRow,Int.cast_ite,Int.cast_one,Int.cast_zero]
  rw [← sum_filter]
  change (∑ _i ∈ parents z.2, (1 : ℝ)) = 3
  rw [sum_const,parent_three (pt_mem h)]
  norm_num

lemma count_total (L : Layout) :
    (∑ a ∈ readers L, (countRow a.2 : ℝ)) = 4 + 283 * (L.K : ℝ) := by
  rw [sum_readers]
  have h (i : ℕ) : (∑ r ∈ portion L i, (countRow (link i r).2 : ℝ)) = 283 := by
    simp only [count_link]
    simp only [countRow,Int.cast_ite,Int.cast_one,Int.cast_zero]
    rw [← sum_filter,show (portion L i).filter (fun r => r < 287) = Ico 4 287 from by
      ext x; simp only [portion,mem_filter,mem_Ico,includes]; omega]
    norm_num
  have hs (r : ℕ) (hr : r ∈ range 4) : (countRow r : ℝ) = 1 := by
    have := mem_range.mp hr
    simp [countRow,show r < 287 by omega]
  rw [sum_congr rfl hs,sum_congr rfl (fun i _ => h i)]
  simp [mul_comm]

lemma parent_equation (L : Layout) (d : Pos → ℝ) :
    (∑ a ∈ readers L, (countRow a.2 : ℝ) * score L d a) = (283*L.K-2) * total L d := by
  rw [weighted L d (fun a => (countRow a.2 : ℝ)) 3 (fun _ => count_column),count_total]
  ring

end

end TLS09.J15
