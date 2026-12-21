import Mathlib

open Set

namespace AntimagicResearch.RegularOdd
namespace EdgeWindow

/-- Range of positions choosing the high end is the specified parity. -/
def highBit (startHigh : Bool) := if startHigh then 0 else 1

def zig (startHigh : Bool) (s l j : ℕ) : ℕ :=
  if j % 2 = highBit startHigh then l - j/2 else s + j/2

def highCount (startHigh : Bool) (n : ℕ) := (n + (1 - highBit startHigh)) / 2
def lowCount (startHigh : Bool) (n : ℕ) := (n + highBit startHigh) / 2

def used (startHigh : Bool) (s l n : ℕ) : Set ℕ :=
  Ico s (s + lowCount startHigh n) ∪ Ioc (l - highCount startHigh n) l

theorem high_add_low (b : Bool) (n : ℕ) : highCount b n + lowCount b n = n := by
  cases b <;> simp [highCount,lowCount,highBit] <;> omega

theorem high_offset (b : Bool) (n i : ℕ) (hi : i < n)
    (h : i % 2 = highBit b) : i/2 < highCount b n := by
  cases b <;> simp [highCount,highBit] at h ⊢ <;> omega

theorem low_offset (b : Bool) (n i : ℕ) (hi : i < n)
    (h : i % 2 ≠ highBit b) : i/2 < lowCount b n := by
  cases b <;> simp [lowCount,highBit] at h ⊢ <;> omega

theorem high_position (b : Bool) (n j : ℕ) (hj : j < highCount b n) :
    2*j+highBit b < n := by
  cases b <;> simp [highCount,highBit] at hj ⊢ <;> omega

theorem low_position (b : Bool) (n j : ℕ) (hj : j < lowCount b n) :
    2*j+(1-highBit b) < n := by
  cases b <;> simp [lowCount,highBit] at hj ⊢ <;> omega

theorem zig_split (b : Bool) (s l n : ℕ) (hs : 1 ≤ s) (hn : s+n ≤ l+1) :
    Set.BijOn (zig b s l) (Iio n) (used b s l n) := by
  have hcount := high_add_low b n
  have hH : highCount b n ≤ l := by omega
  have hd : s + lowCount b n ≤ l-highCount b n+1 := by omega
  refine ⟨?_,?_,?_⟩
  · intro i hi
    change i<n at hi
    by_cases h : i % 2 = highBit b
    · exact Or.inr (show l-highCount b n < zig b s l i ∧ zig b s l i ≤ l by
        have hhi := high_offset b n i hi h
        simp only [zig,ite_eq_left h]
        omega)
    · exact Or.inl (show s ≤ zig b s l i ∧ zig b s l i < s+lowCount b n by
        have hlo := low_offset b n i hi h
        simp only [zig,ite_eq_right h]
        omega)
  · intro i hi j hj he
    change i<n at hi
    change j<n at hj
    by_cases h₁ : i % 2=highBit b <;> by_cases h₂ : j % 2=highBit b
    · have hhi := high_offset b n i hi h₁
      have hhj := high_offset b n j hj h₂
      simp only [zig,ite_eq_left h₁,ite_eq_left h₂] at he
      omega
    · have hhi := high_offset b n i hi h₁
      have hlj := low_offset b n j hj h₂
      simp only [zig,ite_eq_left h₁,ite_eq_right h₂] at he
      omega
    · have hli := low_offset b n i hi h₁
      have hhj := high_offset b n j hj h₂
      simp only [zig,ite_eq_right h₁,ite_eq_left h₂] at he
      omega
    · have hb : highBit b = 0 ∨ highBit b = 1 := by cases b <;> simp [highBit]
      simp only [zig,ite_eq_right h₁,ite_eq_right h₂] at he
      omega
  · intro x hx
    rcases hx with h | h
    · have hx' : x-s < lowCount b n := by
        change s≤x ∧ x<s+lowCount b n at h
        omega
      refine ⟨2*(x-s)+(1-highBit b),low_position b n _ hx',?_⟩
      cases b <;> simp [zig,highBit] <;> change s ≤ x ∧ x < _ at h <;> omega
    · have hx' : l-x < highCount b n := by
        change l-highCount b n < x ∧ x≤l at h
        omega
      refine ⟨2*(l-x)+highBit b,high_position b n _ hx',?_⟩
      cases b <;> simp [zig,highBit] <;> change _ < x ∧ x ≤ l at h <;> omega

/-- Between consecutive edges, a visit to the far layer has sum at most
s+l and one to the near layer at least s+l; the integer parity is explicit. -/
theorem zig_pair (b : Bool) (s l j : ℕ) (hn : (j+1)/2 ≤ l) :
    (j % 2 = 0 → (if b then s+l ≤ zig b s l j + zig b s l (j+1)
      else zig b s l j + zig b s l (j+1) ≤ s+l)) ∧
    (j % 2 = 1 → (if b then zig b s l j + zig b s l (j+1) ≤ s+l
      else s+l ≤ zig b s l j + zig b s l (j+1))) := by
  constructor <;> intro h <;> cases b <;> simp [zig,highBit] <;> split_ifs <;> omega

end EdgeWindow
end AntimagicResearch.RegularOdd
