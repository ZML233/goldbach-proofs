import Conjectures.Goldbach.FctBalanced.OddPositive

/-
SPDX-License-Identifier: Apache-2.0
Summing the local estimates over the twelve roots with multiplicities.
-/
noncomputable section
namespace SquareProfile.Odd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Finset
variable {p : Nat.Primes} {Y i : PadicAlgCl p.val} {x y n z : ℝ}
    {a e : Index → PadicAlgCl p.val}

lemma negative_sum (u : Entry Y x y n) (f : Family Y a e)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : z = 0 ∨ z = 1) :
    ∑ j, min 0 (padVal (a j)) = -y := by
  rcases u.y0.eq_or_lt with hy|hy
  · have hh (j) : 0 ≤ padVal (a j) := by
      by_contra! h
      have ha := val (f.pt j).nz
      have hA := vA_small h2 le_rfl ha (by linarith)
      have hz' : 0 ≤ z := by rcases hz with h|h <;> linarith
      have hB := vB_left h2 h3 ha hA (by linarith)
      linarith [equation u (f.pt j) ha hA hB,u.n0]
    simp only [fun j => min_eq_left (hh j),sum_const_zero,← hy,neg_zero]
  rcases hz with hz|hz
  · have hn := (u.at_y hy).2
    have hh (j) : padVal (a j) ≤ 0 := by
      by_contra! h
      have ha := val (f.pt j).nz
      have hB := val ((f.pt j).ne u.cube.val.ne).2
      rcases classify (p:=p) u (f.pt j) h2 h3 (.inl hz) ha h hB with v|v
      · linarith [v.1]
      linarith [v.1]
    simp only [fun j => min_eq_right (hh j),prod_constant u f h2 h3]
    linarith
  exact neg_product u f hy h2 h3 (.inr ⟨rfl,hz⟩)

lemma total (u : Entry Y x y n) (f : Family Y a e) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : z = 0 ∨ z = 1) :
    Earnings p (fun j => mark i (a j) (e j))
      (0.09266*y - 27/7*z - (if n=11 then 3/7 else 0)) := by
  refine ⟨fun j => score (padVal (a j)) (padVal (A (a j))) n,
    fun j => at_point u (f.pt j) hi h2 h3 hz,?_⟩
  have hs := negative_sum (p:=p) u f h2 h3 hz
  simp only [score,sum_add_distrib,sum_sub_distrib,← mul_sum,prod_A u f h2,
    prod_constant u f h2 h3,hs,sum_const,card_univ,Fintype.card_fin,Index,nsmul_eq_mul]
  norm_num
  split <;> linarith

end SquareProfile.Odd
end
