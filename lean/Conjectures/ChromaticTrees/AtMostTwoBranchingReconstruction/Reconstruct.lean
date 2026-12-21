import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Hubs
import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Invariant
import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Separation

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}

variable {L M : Multiset ℕ}

theorem Layout.formula (ht : G.IsTree) (c : Layout G L M k) :
    gen Xv Yv G univ = model L M k ∧ good L ∧ good M := by
  obtain ⟨A,B,x,y,h1,h2,h3⟩ := c
  refine ⟨?_,h1.pos,h2.pos⟩
  obtain ⟨a1,a2⟩ := spider_formula Xv Yv ht h1
  obtain ⟨b1,b2⟩ := spider_formula Xv Yv ht h2
  rw [span_formula Xv Yv ht h3,a1,a2,b1,b2,model,tailSum]
  simp only [loose,fan,Multiset.map_add,Multiset.prod_add,Multiset.sum_add]
  ring

theorem classify (ht : G.IsTree) (hu : J.IsTree)
    (he : gen Xv Yv G univ = gen Xv Yv J univ)
    (hg : (hubs G).card = (hubs J).card) (hb : (hubs G).card ≤ 2)
    (hn : n = m) : Nonempty (G ≃g J) := by
  subst m
  by_cases h0 : (hubs G).card = 0
  · obtain ⟨x,hx⟩ := no_hub ht h0
    obtain ⟨y,hy⟩ := no_hub hu (hg.symm.trans h0)
    exact (stick_fits ht hu hx hy).iso
  by_cases h1 : (hubs G).card = 1
  · obtain ⟨x,L,hl,hL⟩ := one_hub ht h1
    obtain ⟨y,M,hm,hM⟩ := one_hub hu (hg.symm.trans h1)
    obtain ⟨a,b⟩ := spider_formula Xv Yv ht hl
    obtain ⟨c,d⟩ := spider_formula Xv Yv hu hm
    rw [gen_split Xv Yv G univ x,gen_split Xv Yv J univ y,a,b,c,d] at he
    have hp := one_leading L hL
    rw [he] at hp
    have eq := (hp.read (one_leading M hM) hl.pos hm.pos).2
    subst M
    exact (spider_fits ht hu hl hm).iso
  obtain ⟨L,M,k,c,hL,hM⟩ := two_hubs ht (by omega)
  obtain ⟨N,P,l,d,hN,hP⟩ := two_hubs hu (by omega)
  obtain ⟨e,hl,hm⟩ := Layout.formula ht c
  obtain ⟨f,hn,hp⟩ := Layout.formula hu d
  rw [e,f] at he
  obtain ⟨rfl,h⟩ := separate hl hm hn hp hL hM hN hP he
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Layout.iso ht hu c d
  exact Layout.iso ht hu c (d.reverse hu)

theorem reconstruct (ht : G.IsTree) (hu : J.IsTree)
    (hb : (hubs G).card ≤ 2) (hc : UniformPendant.same G J) : Nonempty (G ≃g J) := by
  have h := same_order hc
  subst m
  have he := stats ht hu (recover ht hu hc)
  exact classify ht hu (invariance Xv Yv he) (he.degrees (3 ≤ ·)) hb rfl

end
end TwigTree
