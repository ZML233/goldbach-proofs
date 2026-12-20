import Conjectures.TriangleLogSaving.SI16V2.Dilation

/- Count the samples near the boundaries of the logarithmic cells. -/
namespace Sixteen
open Real Finset
noncomputable section

def edge (Q P i : ℕ) (h : ℝ) := (box P).filter fun n => |slot Q i (coord P n)| ≤ h

variable {Q P i j m n : ℕ} {h t : ℝ}

lemma locate (hQ : 1 ≤ Q) (ht : 0 ≤ t) (ht' : t ≤ 1/4) (h : ℝ) :
    (∃ j ∈ range Q, h ≤ slot Q j t ∧ slot Q j t ≤ 1-h) ∨
    (∃ i ∈ range (Q+1), |slot Q i t| ≤ h) := by
  let j := ⌊(Q:ℝ)*t⌋₊
  have hq : 0 < (Q:ℝ) := by positivity
  have h₁ : (j:ℝ) ≤ Q*t := Nat.floor_le (by positivity)
  have h₂ : Q*t < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j < Q := by
    exact_mod_cast (show (j:ℝ) < Q by nlinarith)
  by_cases hl : h ≤ slot Q j t
  · by_cases hu : slot Q j t ≤ 1-h
    · exact Or.inl ⟨j,mem_range.mpr hj,hl,hu⟩
    · refine Or.inr ⟨j+1,mem_range.mpr (by omega),?_⟩
      unfold slot at *
      rw [abs_le,Nat.cast_add,Nat.cast_one]
      constructor <;> linarith
  · refine Or.inr ⟨j,mem_range.mpr (by omega),?_⟩
    unfold slot at *
    rw [abs_le]
    constructor <;> linarith

lemma edge_spread (hQ : 1 ≤ Q) (hP : 1 ≤ P) (hh : 0 < h)
    (hm : m ∈ edge Q P i h) (hn : n ∈ edge Q P i h) (hmn : m ≤ n) :
    ((n-m:ℕ):ℝ) ≤ 4*(P:ℝ)*h := by
  rcases hmn.eq_or_lt with he|he
  · subst n; rw [Nat.sub_self,Nat.cast_zero]; positivity
  obtain ⟨hm',hm₁⟩ := mem_filter.mp hm
  obtain ⟨hn',hn₁⟩ := mem_filter.mp hn
  obtain ⟨hm₂,_⟩ := box_data hP hm'
  obtain ⟨hn₂,hn₃,_⟩ := box_data hP hn'
  have ht : (Q:ℝ)*(log n-log m) ≤ 2*h := by
    unfold slot coord at hm₁ hn₁
    rw [log_div (by positivity) (by positivity),abs_le] at hm₁ hn₁
    linarith
  have hq : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hh' : 0 ≤ log n-log m :=
    sub_nonneg.mpr (log_le_log (by positivity) (by exact_mod_cast hmn))
  have h₁ := (le_mul_of_one_le_left hh' hq).trans ht
  apply (log_sep hm₂ he hn₃).trans
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) P)]

lemma edge_count (hQ : 1 ≤ Q) (hP : 1 ≤ P) (i : ℕ) (hh : 0 < h) :
    ((edge Q P i h).card:ℝ) ≤ 4*(P:ℝ)*h + 1 := by
  let S := edge Q P i h
  rcases S.eq_empty_or_nonempty with he|he
  · change (S.card:ℝ) ≤ _
    rw [he,card_empty,Nat.cast_zero]
    positivity
  let m := S.min' he
  let n := S.max' he
  have hm : m ∈ S := S.min'_mem he
  have hn : n ∈ S := S.max'_mem he
  have hmn : m ≤ n := S.min'_le _ hn
  have hs : S ⊆ Icc m n := fun k hk => mem_Icc.mpr ⟨S.min'_le _ hk,S.le_max' _ hk⟩
  have hc : S.card ≤ n-m+1 := (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
  apply le_trans (by exact_mod_cast hc : (S.card:ℝ) ≤ ((n-m:ℕ):ℝ)+1)
  exact add_le_add_left (edge_spread hQ hP hh hm hn hmn) _

end
end Sixteen
