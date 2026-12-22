import Conjectures.ChromaticTrees.FourBranchingReconstruction.Pieces

noncomputable section
namespace FourHub
open Finset SimpleGraph ForestSignature TwigTree Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R]

open FourBoughs
variable (p v t : R)

def pathValue (A B C D : Multiset ℕ) (g k h : ℕ) :=
  sumEnds (attach p t k
    (attach p t g (center p v t 2 B) (center p v t 1 A))
    (attach p t h (center p v t 2 C) (center p v t 1 D)))

def starValue (A B C D : Multiset ℕ) (g k h : ℕ) :=
  sumEnds (attach p t h
    (attach p t k
      (attach p t g (center p v t 3 B) (center p v t 1 A))
      (center p v t 1 C))
    (center p v t 1 D))

def evalTree (d : Data) : R :=
  (if d.star then starValue p v t else pathValue p v t) d.a d.b d.c d.d d.g d.k d.h

def arms (d : Data) := d.a + d.b + d.c + d.d
def gaps (d : Data) : Multiset ℕ := {d.g,d.k,d.h}

def overhead (d : Data) :=
  v^8 * twigCost p v (arms d) * scale p v ^ ((d.g-1)+(d.k-1)+(d.h-1))

lemma twig_add (P Q : Multiset ℕ) :
    twigCost p v (P + Q) = twigCost p v P * twigCost p v Q := by simp [twigCost]

theorem formula (ht : G.IsTree) {d : Data} (a : Realizes G d) :
    (pair p v t).partition G = overhead p v d * evalTree p v t d := by
  rcases d with ⟨s,ma,mb,mc,md,g,k,h⟩
  cases s
  · change PathForm G ma mb mc md g k h at a
    obtain ⟨g0,k0,h0,ha,hb,hc,hd,x,y,z,w,P,Q,T,W,L,M,_,a,b,c,d,j,r,e⟩ := a
    have s := spider_pieces p v t ht a 1 (by omega)
    have u := spider_pieces p v t ht b 2 (by omega)
    have q := spider_pieces p v t ht c 2 (by omega)
    have o := spider_pieces p v t ht d 1 (by omega)
    have j' := pieces.more ht g0 j (a := 1) u s
    have r' := pieces.more ht h0 r (a := 1) q o
    rw [(pieces.more ht k0 e (a := 0) j' r').total]
    simp only [overhead,arms,twig_add,pow_add,evalTree,Bool.false_eq_true,ite_false,pathValue]
    ring
  · change StarForm G ma mb mc md g k h at a
    obtain ⟨g0,k0,h0,ha,hc,hd,x,y,z,w,P,Q,T,W,L,M,_,a,b,c,d,j,r,e⟩ := a
    have s := spider_pieces p v t ht a 1 (by omega)
    have u := spider_pieces p v t ht b 3 (by omega)
    have q := spider_pieces p v t ht c 1 (by omega)
    have o := spider_pieces p v t ht d 1 (by omega)
    have j' := pieces.more ht g0 j (a := 2) u s
    have r' := pieces.more ht k0 r (a := 1) j' q
    rw [(pieces.more ht h0 e (a := 0) r' o).total]
    simp only [overhead,arms,twig_add,pow_add,evalTree,ite_true,starValue]
    ring

theorem span_size (h : Span G A x B y U k) :
    U.card = A.card + B.card + k := by
  induction h with
  | direct h => rw [card_union_of_disjoint h.dj,Nat.add_zero]
  | step j _ ih => rw [ih,card_union_of_disjoint j.dj,card_singleton]; omega

theorem spider_size {L : Multiset ℕ} (h : Spider G x A L) :
    A.card = 1 + L.sum := by
  induction h with
  | one => simp
  | add _ b j ih => rw [card_union_of_disjoint j.dj,b.size,ih,Multiset.sum_cons]; omega

theorem data_size {d : Data} (a : Realizes G d) :
    n = 4 + (arms d).sum + ((d.g-1)+(d.k-1)+(d.h-1)) := by
  rcases d with ⟨s,ma,mb,mc,md,g,k,h⟩
  cases s
  · change PathForm G ma mb mc md g k h at a
    obtain ⟨_,_,_,_,_,_,_,x,y,z,w,P,Q,T,W,L,M,_,a,b,c,d,j,r,e⟩ := a
    have ht := span_size e
    rw [span_size j,span_size r,spider_size a,spider_size b,spider_size c,spider_size d,
      card_univ,Fintype.card_fin] at ht
    simp only [arms, Multiset.sum_add]
    omega
  · change StarForm G ma mb mc md g k h at a
    obtain ⟨_,_,_,_,_,_,x,y,z,w,P,Q,T,W,L,M,_,a,b,c,d,j,r,e⟩ := a
    have ht := span_size e
    rw [span_size r,span_size j,spider_size a,spider_size b,spider_size c,spider_size d,
      card_univ,Fintype.card_fin] at ht
    simp only [arms, Multiset.sum_add]
    omega

end FourHub
