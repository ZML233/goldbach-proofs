import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Shapes

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}

variable {L R : Multiset ℕ}

theorem Spider.take (ht : G.IsTree) (a : Spider G x A L) (hl : l ∈ L) :
    ∃ P Q z M, A = P ∪ Q ∧ L = l ::ₘ M ∧ Spider G x P M ∧ Stick G Q z l ∧ Join G P Q x z := by
  induction a with
  | one => simp at hl
  | @add A B y L k a b h ih =>
    rcases Multiset.mem_cons.mp hl with e|he
    · subst k
      exact ⟨_,_,_,_,rfl,rfl,a,b,h⟩
    obtain ⟨P,Q,z,M,rfl,rfl,c,d,h'⟩ := ih he
    obtain ⟨hd1,hd2⟩ := Finset.disjoint_union_left.mp h.dj
    have e1 : Join G P B x y := ⟨h'.left,h.right,hd1,h'.fst,h.snd,h.edge⟩
    have e2 : Join G (P ∪ B) Q x z :=
      ⟨(e1.edges ht).2,h'.right,Finset.disjoint_union_left.mpr ⟨h'.dj,hd2.symm⟩,
        mem_union_left _ h'.fst,h'.snd,h'.edge⟩
    refine ⟨P ∪ B,Q,z,k ::ₘ M,?_,Multiset.cons_swap _ _ _,.add c b e1,d,e2⟩
    ac_rfl

theorem Spider.split (ht : G.IsTree) (a : Spider G x A (l ::ₘ L)) :
    ∃ P Q z, A = P ∪ Q ∧ Spider G x P L ∧ Stick G Q z l ∧ Join G P Q x z := by
  obtain ⟨P,Q,z,M,e,h,c,d,f⟩ := a.take ht (Multiset.mem_cons_self _ _)
  have hh : L = M := by simpa using h
  subst M
  exact ⟨P,Q,z,e,c,d,f⟩

end
end TwigTree
