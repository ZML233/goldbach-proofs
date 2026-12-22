import Conjectures.Goldbach.FerrLagBalancedClass.ParityEnergy

/- Select one orientation and one parity word, with opposite
   signs in the two left slots. On the right use a pure triple
   for residue zero, and a two-to-one triple otherwise. -/
noncomputable section
open Finset
namespace LagBalanced.Cross

variable {J : Type} (S : Finset J)

def cost (u v w x y : J → ℝ) := ∑ j ∈ S, u j * v j * w j * x j * y j

def triple (zero r b c : Bool) : Prop :=
  if zero then r = b ∧ b = c else r.toNat + b.toNat + c.toNat = 2

def first (x y : Bool → J → ℝ) (swap : Bool) := if swap then y else x

set_option maxHeartbeats 750000 in
theorem choose (u x y : Bool → J → ℝ)
    (hu : ∀ d, ∀ j ∈ S, 0 ≤ u d j ∧ u d j ≤ 1)
    (hx : ∀ d, small S (u true) (u false) (x d))
    (hy : ∀ d, small S (u true) (u false) (y d)) (zero : Bool) :
    ∃ swap l r b c : Bool, triple zero r b c ∧
      cost S (u (!l)) (u b) (u c) (first x y swap l) (first y x swap r) ≤ 0.944 := by
  have ht := total_mix (hu true) (hu false) (hx true) (hx false) (hy true) (hy false) zero
  by_contra hn
  have hl (swap l r b c : Bool) (h : triple zero r b c) :
      0.944 < cost S (u (!l)) (u b) (u c) (first x y swap l) (first y x swap r) :=
    lt_of_not_ge (fun he => hn ⟨swap,l,r,b,c,h,he⟩)
  cases zero
  · have h1 := hl false true true true false (by simp [triple])
    have h2 := hl false true false true true (by simp [triple])
    have h3 := hl false false true true false (by simp [triple])
    have he :
        (∑ j ∈ S, mix false (u true j) (u false j) (x true j) (x false j) (y true j) (y false j)) =
          (2*cost S (u false) (u true) (u false) (x true) (y true) +
            cost S (u false) (u true) (u true) (x true) (y false) +
            cost S (u true) (u true) (u false) (x false) (y true))/4 := by
      rw [cost,cost,cost,mul_sum,← sum_add_distrib,← sum_add_distrib,div_eq_mul_inv,sum_mul]
      exact sum_congr rfl fun j _ => by simp [mix]; ring
    simp only [first, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false] at h1 h2 h3
    linarith only [ht,he,h1,h2,h3]
  · have h1 := hl false true true true true (by simp [triple])
    have h2 := hl false false false false false (by simp [triple])
    have h3 := hl false true false false false (by simp [triple])
    have h4 := hl false false true true true (by simp [triple])
    have h5 := hl true false true true true (by simp [triple])
    have h6 := hl true true false false false (by simp [triple])
    have he :
        (∑ j ∈ S, mix true (u true j) (u false j) (x true j) (x false j) (y true j) (y false j)) =
          (4*cost S (u false) (u true) (u true) (x true) (y true) +
           4*cost S (u true) (u false) (u false) (x false) (y false) +
            cost S (u false) (u false) (u false) (x true) (y false) +
            cost S (u true) (u true) (u true) (x false) (y true) +
            cost S (u true) (u true) (u true) (y false) (x true) +
            cost S (u false) (u false) (u false) (y true) (x false))/12 := by
      simp only [cost,mul_sum,← sum_add_distrib,div_eq_mul_inv,sum_mul]
      exact sum_congr rfl fun j _ => by simp [mix]; ring
    simp only [first, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
      at h1 h2 h3 h4 h5 h6
    linarith only [ht,he,h1,h2,h3,h4,h5,h6]

end LagBalanced.Cross
