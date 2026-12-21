import Conjectures.Goldbach.FctBalanced.RatioPull

/-
SPDX-License-Identifier: Apache-2.0
Newton polygon at the prime two, derived directly by valuations.
-/
noncomputable section
namespace SquareProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
variable {p : ℕ} [Fact p.Prime] {Y a e : PadicAlgCl p}
    {x y n h k b : ℝ}

lemma lower_at_half (h2 : VExact p (2 : PadicAlgCl p) 1)
    (ha : VExact p a (1/2)) : VBound p (A a) 1 := by
  have hx := (ha.pow 2).bound
  norm_num at hx
  exact (hx.sub ((h2.mul ha).bound.mono (by norm_num))).add h2.bound

lemma below (u : Entry Y x y n) (v : Point Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) 1) (h3 : VExact p (3 : PadicAlgCl p) 0)
    (ha : VExact p a h) (hA : VExact p (A a) k) (hB : VExact p (B a) b)
    (hh : h < 1/2) :
    k = 2*h ∧ n = 0 ∧ (h = 0 ∧ y = 0 ∧ b = 0 ∨
      0 < y ∧ (h = -3/4 ∨ h ≤ -3/2)) := by
  have hk := hA.unique (vA_small h2 zero_le_one ha (by linarith))
  have he := equation u v ha hA hB
  refine ⟨hk,?_⟩
  by_cases hg : -2 < h
  · have hb := hB.unique (vB_right h2 h3 ha hA (by linarith))
    have hn : n = 0 := by
      rcases u.n0.eq_or_lt with g|g
      · exact g.symm
      linarith [(u.at_n g).2,u.high g]
    refine ⟨hn,?_⟩
    rcases u.sy with g|g|g|g
    · exact .inl ⟨by linarith,g,by linarith⟩
    · exact .inr ⟨by linarith,.inl (by linarith)⟩
    · exact .inr ⟨by linarith,.inr (by linarith)⟩
    linarith
  have hb := vB_lower h2 h3 ha hA hB
  rw [min_eq_left (by linarith)] at hb
  have hy : 0 < y := by linarith [u.n0]
  exact ⟨(u.at_y hy).2,.inr ⟨hy,.inr (by linarith)⟩⟩

lemma middle (u : Entry Y x y n) (v : Point Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) 1) (h3 : VExact p (3 : PadicAlgCl p) 0)
    (ha : VExact p a (1/2)) (hA : VExact p (A a) k) (hB : VExact p (B a) b) :
    n = 0 ∧ (k = 3/2 ∧ b = 3/2 ∧ y = 0 ∨ 0 < y ∧ (k = 9/4 ∨ 3 ≤ k)) := by
  have hk := hA.bound_iff.mp (lower_at_half h2 ha)
  have he := equation u v ha hA hB
  have hb := vB_lower h2 h3 ha hA hB
  have hb' : 1 ≤ b := le_trans (le_min (by norm_num) (by linarith)) hb
  have hn : n = 0 := by
    rcases u.n0.eq_or_lt with g|g
    · exact g.symm
    linarith [(u.at_n g).2,u.high g]
  refine ⟨hn,?_⟩
  by_cases hd : k < 7/2
  · have hq := hB.unique (vB_right h2 h3 ha hA (by linarith))
    rcases u.sy with g|g|g|g
    · exact .inl ⟨by linarith,by linarith,g⟩
    · exact .inr ⟨by linarith,.inl (by linarith)⟩
    · exact .inr ⟨by linarith,.inr (by linarith)⟩
    linarith
  exact .inr ⟨by linarith,.inr (by linarith)⟩

lemma above (u : Entry Y x y n) (v : Point Y a e)
    (h2 : VExact p (2 : PadicAlgCl p) 1) (h3 : VExact p (3 : PadicAlgCl p) 0)
    (ha : VExact p a h) (hA : VExact p (A a) k) (hB : VExact p (B a) b)
    (hh : 1/2 < h) : k = 1 ∧ b = 1 ∧ 0 < n ∧ 12*h=n+4 := by
  have hk := hA.unique (vA_large h2 ha (by linarith) (by linarith))
  have hb := hB.unique (vB_right h2 h3 ha hA (by linarith))
  have he := equation u v ha hA hB
  have hn : 0 < n := by linarith [u.y0]
  exact ⟨hk,by linarith,hn,by linarith [(u.at_n hn).2]⟩

end SquareProfile.Dyad
end
