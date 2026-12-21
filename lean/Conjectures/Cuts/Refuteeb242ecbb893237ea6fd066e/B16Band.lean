import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Defs

namespace V16
open V17 Finset MeasureTheory Filter
noncomputable section

def bandIndex (K : ℕ) (ε : ℝ) (l : ℕ × ℕ) : ℕ := 4 * M K ε + l.1 - l.2

lemma L_eq_bandIndex {K : ℕ} {ε : ℝ} {l : ℕ × ℕ} (hl : l ∈ pairs K ε) :
    L K ε l.1 l.2 = 2 * h K + (bandIndex K ε l : ℝ) * delta K := by
  have hj : l.2 < M K ε := mem_range.mp (mem_product.mp hl).2
  have hsub : l.2 ≤ 4 * M K ε + l.1 := by omega
  unfold L u bandIndex
  rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

lemma bandIndex_mem {K : ℕ} {ε : ℝ} {l : ℕ × ℕ} (hl : l ∈ pairs K ε) :
    bandIndex K ε l ∈ Ico (3 * M K ε) (5 * M K ε) := by
  have hi : l.1 < M K ε := mem_range.mp (mem_product.mp hl).1
  have hj : l.2 < M K ε := mem_range.mp (mem_product.mp hl).2
  rw [mem_Ico, bandIndex]
  omega

lemma sum_bandIndex_single_le (K : ℕ) (ε : ℝ) (U : ℕ → ℝ)
    (hU : ∀ n, 0 ≤ U n) (hM : 0 < M K ε) :
    (∑ l ∈ pairs K ε, U (bandIndex K ε l)) / (M K ε : ℝ) ≤
      ∑ n ∈ Ico (3 * M K ε) (5 * M K ε), U n := by
  have hMr : 0 < (M K ε : ℝ) := by exact_mod_cast hM
  rw [div_le_iff₀ hMr, pairs, sum_product, sum_comm]
  calc
    _ ≤ ∑ _j ∈ range (M K ε), ∑ n ∈ Ico (3 * M K ε) (5 * M K ε), U n := by
      refine sum_le_sum fun j hj => ?_
      refine sum_le_sum_of_injOn (fun i => bandIndex K ε (i, j)) ?_ ?_
        (fun _ _ => le_rfl) (fun n _ _ => hU n)
      · intro i _ i' _ heq
        have hj' := mem_range.mp hj
        change 4 * M K ε + i - j = 4 * M K ε + i' - j at heq
        omega
      · intro n hn
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
        exact bandIndex_mem (mem_product.mpr ⟨hi, hj⟩)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

lemma sum_bandIndex_le (K : ℕ) (E : Finset ℝ) (m : ℕ) (U : ℕ → ℝ)
    (hU : ∀ n, 0 ≤ U n)
    (hE : ∀ ε ∈ E, 0 < M K ε ∧ 5 * M K ε < m ∧ 10 ≤ 3 * (M K ε : ℝ) * delta K)
    (hsep : ∀ ε ∈ E, ∀ η ∈ E, ε < η → 5 * M K ε < 3 * M K η) :
    (∑ ε ∈ E, (∑ l ∈ pairs K ε, U (bandIndex K ε l)) / (M K ε : ℝ)) ≤
      ∑ n ∈ (range m).filter (fun n : ℕ => 10 ≤ (n : ℝ) * delta K), U n := by
  let S := fun ε : ℝ => Ico (3 * M K ε) (5 * M K ε)
  have hd : Set.PairwiseDisjoint (↑E) S := by
    intro ε hε η hη hne
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    obtain ⟨ha, hb⟩ := mem_Ico.mp hn
    obtain ⟨hc, hd'⟩ := mem_Ico.mp hn'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (not_lt_of_ge hc) (hb.trans (hsep ε hε η hη hlt))
    · exact (not_lt_of_ge ha) (hd'.trans (hsep η hη ε hε hgt))
  have hs : E.biUnion S ⊆ (range m).filter (fun n : ℕ => 10 ≤ (n : ℝ) * delta K) := by
    intro n hn
    obtain ⟨ε, hε, hnε⟩ := mem_biUnion.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hnε
    obtain ⟨_, hm, hmin⟩ := hE ε hε
    have hδ : 0 ≤ delta K := by
      by_contra! hneg
      have hnp := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 3 * (M K ε : ℝ) by positivity) hneg.le
      exact (by norm_num : ¬ (10 : ℝ) ≤ 0) (hmin.trans hnp)
    have hcast : 3 * (M K ε : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
    exact mem_filter.mpr ⟨mem_range.mpr (hhi.trans hm),
      hmin.trans (mul_le_mul_of_nonneg_right hcast hδ)⟩
  calc
    _ ≤ ∑ ε ∈ E, ∑ n ∈ S ε, U n :=
      sum_le_sum fun ε hε => sum_bandIndex_single_le K ε U hU (hE ε hε).1
    _ = ∑ n ∈ E.biUnion S, U n := (sum_biUnion hd).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => hU n)

end
end V16
