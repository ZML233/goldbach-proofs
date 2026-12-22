import Conjectures.ChromaticTrees.FourBranchingReconstruction.Shift

noncomputable section
namespace FourHub
open Polynomial
open scoped Polynomial

open TwigTree
variable {L M N P : Multiset ℕ} {g h k l : ℕ}

def fringe (g : ℕ) (L : Multiset ℕ) := (u0^g)⁻¹ * ((1-u0^g) / decay u0 L)

lemma arms_nonzero (a : good L) : decay u0 L ≠ 0 := (decay_at a).ne one_ne_zero

lemma fringe_first (p : 0 < g) (a : good L) : First (fringe g L) (-(g:ℤ)) 1 := by
  have d := (AtZero.delta p).div (decay_at a) one_ne_zero
  have q := (First.unit (-(g:ℤ))).right d
  simpa [fringe,zpow_neg] using q

lemma fringe_ne (p : 0 < g) (a : good L) : fringe g L ≠ 0 :=
  (fringe_first p a).ne one_ne_zero

lemma fringe_eq (p : 0 < g) (q : 0 < h) (a : good L) (b : good M)
    (e : fringe g L = fringe h M) : g = h ∧ L = M := by
  have r := fringe_first p a
  rw [e] at r
  have j := (r.eq_of_ne (fringe_first q b) one_ne_zero one_ne_zero).1
  obtain rfl : g = h := by omega
  refine ⟨rfl,decay_injective a b ?_⟩
  have n := delta_ne p
  have m := pow_ne_zero g u0_ne
  unfold fringe at e
  have f := mul_left_cancel₀ (inv_ne_zero m) e
  have x := (div_eq_div_iff (arms_nonzero a) (arms_nonzero b)).mp f
  exact mul_left_cancel₀ n x.symm

lemma fringe_pair_first (p : 0 < g) (q : 0 < h) (a : good L) (b : good M) :
    First (fringe g L + fringe h M) (-((max g h:ℕ):ℤ)) (if g=h then 2 else 1) := by
  rcases lt_trichotomy g h with lt|rfl|gt
  · rw [add_comm,max_eq_right lt.le,ite_eq_right lt.ne]
    exact (fringe_first q b).sum_left (fringe_first p a) (by omega)
  · rw [max_self,ite_eq_left rfl]
    convert (fringe_first p a).add (fringe_first p b) using 1
    norm_num
  rw [max_eq_left gt.le,ite_eq_right gt.ne']
  exact (fringe_first p a).sum_left (fringe_first q b) (by omega)

end FourHub
