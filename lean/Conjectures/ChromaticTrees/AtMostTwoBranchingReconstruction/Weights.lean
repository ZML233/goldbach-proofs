import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Boundary

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R] (a b : R)

def front (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) (C : Finset (Fin n)) :=
  if full G C ∧ x ∈ C then a ^ C.card * b ^ cut G A C else 0
def back (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) (C : Finset (Fin n)) :=
  if full G C ∧ x ∉ C then a ^ C.card * b ^ cut G A C else 0

def st (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :=
  ∑ C ∈ A.powerset, front a b G A x C
def away (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :=
  ∑ C ∈ A.powerset, back a b G A x C
def gen (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  ∑ C ∈ A.powerset, if full G C then a^C.card * b^cut G A C else 0

@[simp] theorem not_full_empty (G : SimpleGraph (Fin n)) : ¬full G ∅ :=
  fun h => not_nonempty_empty h.nonempty

theorem Join.fronts (ht : G.IsTree) (h : Join G A B x y) (hc : C ⊆ A) (hd : D ⊆ B) :
    front a b G (A ∪ B) x (C ∪ D) =
      front a b G A x C * ((if D = ∅ then b else 0) + front a b G B y D) := by
  have hn : x ∉ D := fun e => h.nright (hd e)
  rcases C.eq_empty_or_nonempty with rfl|hp
  · simp [front,hn]
  rcases D.eq_empty_or_nonempty with rfl|hq
  · rw [union_empty]
    unfold front
    rw [h.cut_one ht hc]
    by_cases hx : x ∈ C <;> by_cases hf : full G C <;> simp [hx,hf,pow_add,mul_assoc]
  have h0 := hq.ne_empty
  unfold front
  rw [h.both ht hc hd hp hq,card_union_of_disjoint (h.dj.mono hc hd),h.cut_pair ht hc hd]
  by_cases hx : x ∈ C
  · by_cases hy : y ∈ D
    · by_cases hf : full G C <;> by_cases hg : full G D <;>
        simp [h0,hf,hg,hx,hy,pow_add] <;> ring
    simp [hx,hy,h0]
  simp [hx,hn]

theorem Join.backs (ht : G.IsTree) (h : Join G A B x y) (hc : C ⊆ A) (hd : D ⊆ B) :
    back a b G (A ∪ B) x (C ∪ D) =
      (if D = ∅ then back a b G A x C else 0) +
      (if C = ∅ then back a b G B y D + b * front a b G B y D else 0) := by
  have hn : x ∉ D := fun e => h.nright (hd e)
  rcases C.eq_empty_or_nonempty with rfl|hp
  · rw [empty_union,union_comm A B]
    unfold back front
    rw [h.flip.cut_one ht hd]
    by_cases hy : y ∈ D <;> by_cases hf : full G D <;> simp [hn,hy,hf,pow_add] <;> ring
  rcases D.eq_empty_or_nonempty with rfl|hq
  · rw [union_empty]
    unfold back
    rw [h.cut_one ht hc]
    by_cases hx : x ∈ C <;> simp [hx,hp.ne_empty]
  unfold back
  rw [h.both ht hc hd hp hq]
  by_cases hx : x ∈ C <;> simp [hx,hp.ne_empty,hq.ne_empty]

end
end TwigTree
