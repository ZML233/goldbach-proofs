import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Enumeration
import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Shapes

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R] (a b : R)

def row (k : ℕ) := ∑ i ∈ range k, a^i

theorem row_succ (k : ℕ) : row a (k+1) = row a k + a^k := sum_range_succ _ _

theorem row_succ' (k : ℕ) : row a (k+1) = 1 + a * row a k := by
  rw [row,sum_range_succ',row,mul_sum,add_comm]
  simp_rw [pow_succ',pow_zero]

def leg (k : ℕ) := a^k + b * row a k
def fan (L : Multiset ℕ) := (L.map (leg a b)).prod

def rest : ℕ → R
  | 0 => 0
  | k+1 => rest k + b * (leg a b (k+1) - b)

def loose (L : Multiset ℕ) := (L.map (rest a b)).sum

def spine : ℕ → R
  | 0 => 0
  | k+1 => spine k + a*b^2*row a (k+1)

theorem leg_next (k : ℕ) : leg a b (k+1) = b + a * leg a b k := by
  rw [leg,leg,pow_succ,row_succ']
  ring

theorem stick_formula (ht : G.IsTree) (c : Stick G A x l) :
    b + st a b G A x = leg a b l ∧
    away a b G A x + b * st a b G A x = rest a b l := by
  induction c with
  | one =>
    simp [leg,row,rest,add_comm]
  | @step B x y k c h ih =>
    rw [h.root_sum a b ht,h.other_sum a b ht,point_st,point_away,ih.1,zero_add,ih.2,rest,leg_next]
    constructor <;> ring

theorem spider_formula (ht : G.IsTree) {L : Multiset ℕ} (c : Spider G x A L) :
    st a b G A x = a * fan a b L ∧ away a b G A x = loose a b L := by
  induction c with
  | one => simp [fan,loose]
  | @add A B y L l c d h ih =>
    obtain ⟨hl,hr⟩ := stick_formula a b ht d
    rw [h.root_sum a b ht,h.other_sum a b ht,hl,add_assoc,hr,ih.1,ih.2]
    simp only [fan,loose,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
    constructor <;> ring

theorem span_formula (ht : G.IsTree) (h : Span G A x B y U k) :
    gen a b G U = away a b G A x + away a b G B y + spine a b k +
      b * row a (k+1) * (st a b G A x + st a b G B y) +
      a^k * st a b G A x * st a b G B y := by
  induction h with
  | @direct B y h =>
    rw [gen_split a b G _ x,h.root_sum a b ht,h.other_sum a b ht]
    simp [row,spine]
    ring
  | @step B y U z k h _ ih =>
    rw [ih,h.root_sum a b ht,h.other_sum a b ht,point_st,point_away,spine]
    have h1 := row_succ a (k+1)
    have h2 := row_succ' a (k+1)
    linear_combination -b * st a b G A x * h1 - b * st a b G B y * h2

end
end TwigTree
