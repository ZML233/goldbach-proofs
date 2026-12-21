import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Support
open Finset Filter
open scoped Classical
noncomputable section
namespace LowFour
def lo (n i : ℕ) : ℝ := (i:ℝ)/n
def hi (n : ℕ) : ℝ :=
  (⌈(6/25:ℝ)*n⌉₊ - 1 : ℕ) / (n:ℝ)
lemma hi_le (n : ℕ) (hn : 0 < n) : hi n ≤ (24/100:ℝ) := by
  unfold hi
  have ht : (0:ℝ) < 6/25*n := by positivity
  have hp : 0 < ⌈(6/25:ℝ)*n⌉₊ := Nat.ceil_pos.mpr ht
  have hh : ((⌈(6/25:ℝ)*n⌉₊-1 : ℕ):ℝ) < 6/25*n :=
    Nat.lt_ceil.mp (by omega)
  rw [div_le_iff₀ (by positivity)]
  linarith

def box (n i : ℕ) (m : Multiset ℕ) : ℝ :=
  if (m.sum:ℝ)/n ∈ Set.Icc (lo n i) (hi n) then 1 else 0

lemma box_eq (n i : ℕ) (hn : 0 < n) (m : Multiset ℕ) :
    box n i m = if (m.sum:ℝ)/n < 6/25 ∧ i ≤ m.sum then 1 else 0 := by
  have hn' : (0:ℝ) < n := by positivity
  have hh : (m.sum:ℝ)/n < 6/25 ↔ m.sum < ⌈(6/25:ℝ)*n⌉₊ := by
    rw [div_lt_iff₀ hn',Nat.lt_ceil]
  have hp : 0 < ⌈(6/25:ℝ)*n⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have he : (m.sum:ℝ)/n ∈ Set.Icc (lo n i) (hi n) ↔
      (m.sum:ℝ)/n < 6/25 ∧ i ≤ m.sum := by
    rw [Set.mem_Icc,lo,hi,div_le_div_iff_of_pos_right hn',div_le_div_iff_of_pos_right hn',
      Nat.cast_le,Nat.cast_le,hh]
    omega
  simp only [box,he]

lemma line_sum (n : ℕ) (hn : 0 < n) (c : ℝ) (m : Multiset ℕ) :
    RemainderLift.band c n m = (∑ i ∈ range n, box n (i+1) m) / n - c * box n 0 m := by
  have hn0 : 0 ≤ (m.sum:ℝ)/n := by positivity
  simp only [RemainderLift.band,Set.mem_Ico,hn0,true_and,box_eq n _ hn]
  by_cases h : (m.sum:ℝ)/n < 6/25
  · have hs : m.sum ≤ n := by
      have hlt := (div_lt_iff₀ (show (0:ℝ)<n by positivity)).mp h
      exact_mod_cast (show (m.sum:ℝ) ≤ (n:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have eq : (range n).filter (fun i => i+1 ≤ m.sum) = range m.sum := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    simp only [h,true_and,ite_true,Nat.zero_le,mul_one]
    rw [← sum_filter,eq]
    simp
  · simp only [h,false_and,ite_false,sum_const_zero,zero_div,mul_zero,sub_zero]
end LowFour
