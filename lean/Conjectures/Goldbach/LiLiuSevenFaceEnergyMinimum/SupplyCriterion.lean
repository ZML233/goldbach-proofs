import Conjectures.Goldbach.LiLiuSevenFaceEnergyMinimum.SevenFaces

namespace GoldbachSupply

open GoldbachSevenFaces

/-- A per-target certificate for the seven selected classes. -/
theorem budget_of_reciprocal (m f : Seven) (hm : Positive m)
    (hf : alternating f = 1) (hs : reciprocalMass m ≤ 1 / 2) :
    2 ≤ energy m f := by
  have hd := dual m f 2 hm
  rw [hf] at hd
  linarith

/-- Fourteen actual rows in each of the seven classes suffice for a budget of two,
independently of the six real divisor weights. -/
theorem fourteen_each (m : Seven)
    (h : 14 ≤ m.a ∧ 14 ≤ m.b ∧ 14 ≤ m.c ∧ 14 ≤ m.ab ∧
         14 ≤ m.ac ∧ 14 ≤ m.bc ∧ 14 ≤ m.abc)
    (a b c ab ac bc : ℝ) :
    2 ≤ energy m (divisorRows a b c ab ac bc 0) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  have invBound (u : ℝ) (hu : 14 ≤ u) : 1/u ≤ 1/14 :=
    one_div_le_one_div_of_le (by norm_num) hu
  apply budget_of_reciprocal
  · exact ⟨by linarith, by linarith, by linarith, by linarith,
           by linarith, by linarith, by linarith⟩
  · simpa using alternating_rows a b c ab ac bc 0
  · unfold reciprocalMass
    linarith only [invBound _ h₁, invBound _ h₂, invBound _ h₃, invBound _ h₄,
                   invBound _ h₅, invBound _ h₆, invBound _ h₇]

/-- Sharpness when all seven class counts are equal: in particular thirteen per
class leaves a legal six-weight vector with selected energy 13/7 < 2. -/
theorem equal_class_minimum (t : ℝ) (ht : 0 < t) :
    ExactMinimum ⟨t,t,t,t,t,t,t⟩ (t/7) := by
  apply exactMinimum
  · exact ⟨ht,ht,ht,ht,ht,ht,ht⟩
  · simp only [reciprocalMass]
    field_simp [ne_of_gt ht]
    ring

end GoldbachSupply
