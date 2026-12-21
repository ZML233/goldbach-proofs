import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Weights
import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Subsets

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R] (a b : R)

theorem Join.root_sum (ht : G.IsTree) (h : Join G A B x y) :
    st a b G (A ∪ B) x = st a b G A x * (b + st a b G B y) := by
  rw [TwigTree.st,subsets h.dj]
  unfold TwigTree.st
  rw [sum_mul]
  apply sum_congr rfl
  intro C hc
  rw [sum_congr rfl (fun D hd => h.fronts a b ht (mem_powerset.mp hc) (mem_powerset.mp hd)),
    ← mul_sum,sum_add_distrib]
  simp

theorem Join.other_sum (ht : G.IsTree) (h : Join G A B x y) :
    away a b G (A ∪ B) x = away a b G A x + away a b G B y + b * st a b G B y := by
  rw [TwigTree.away,subsets h.dj]
  have h1 (C : Finset (Fin n)) (hc : C ∈ A.powerset) :
      (∑ D ∈ B.powerset, back a b G (A ∪ B) x (C ∪ D)) =
        back a b G A x C + if C = ∅ then away a b G B y + b * st a b G B y else 0 := by
    rw [sum_congr rfl (fun D hd => h.backs a b ht (mem_powerset.mp hc) (mem_powerset.mp hd)),
        sum_add_distrib]
    by_cases he : C = ∅ <;> simp [he,TwigTree.away,TwigTree.st,sum_add_distrib,mul_sum]
  rw [sum_congr rfl h1,sum_add_distrib]
  simp [TwigTree.away,add_assoc]

theorem gen_split (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :
    gen a b G A = st a b G A x + away a b G A x := by
  rw [gen,st,away,← sum_add_distrib]
  apply sum_congr rfl
  intro C _
  by_cases hx : x ∈ C <;> simp [front,back,hx]

@[simp] theorem point_st (G : SimpleGraph (Fin n)) (x : Fin n) : st a b G {x} x = a := by
  rw [st,show ({x} : Finset (Fin n)) = insert x ∅ from rfl,sum_powerset_insert (notMem_empty x)]
  simp [front,single,cut]

@[simp] theorem point_away (G : SimpleGraph (Fin n)) (x : Fin n) : away a b G {x} x = 0 := by
  rw [away,show ({x} : Finset (Fin n)) = insert x ∅ from rfl,sum_powerset_insert (notMem_empty x)]
  simp [back]

end
end TwigTree
