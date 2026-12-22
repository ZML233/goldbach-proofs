import Conjectures.ChromaticTrees.FourBranchingReconstruction.Formula
noncomputable section
namespace FourHub
open Finset SimpleGraph ForestSignature TwigTree Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R]

open FourBoughs
variable {K : Type} [CommRing K]
variable (f : R →+* K) (p v t : R)

lemma cone_map (L : Multiset ℕ) (i : Bool) :
    f (cone p v t L i) = cone (f p) (f v) (f t) L i := by
  induction L using Multiset.induction_on with
  | empty => simp [cone]
  | cons l L ih =>
    unfold cone at *
    have a : f (leg p v t i l) = leg (f p) (f v) (f t) i l := by cases i <;> simp [leg,I,O]
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,ih,a,Multiset.map_cons,Multiset.prod_cons]

lemma center_map (b : ℕ) (L : Multiset ℕ) (i : Bool) :
    f (center p v t b L i) = center (f p) (f v) (f t) b L i := by
  cases i <;> simp [center,cone_map]

theorem eval_map (d : Data) : f (evalTree p v t d) = evalTree (f p) (f v) (f t) d := by
  unfold evalTree
  split <;> simp only [pathValue,starValue,sumEnds,attach,wire,map_add,
    map_mul,center_map,ker,map_sub,map_pow,map_one]

end FourHub
