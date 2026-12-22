import Conjectures.ChromaticTrees.FourBranchingReconstruction.CutShapes
import Conjectures.ChromaticTrees.FourBranchingReconstruction.CutEndpoints

noncomputable section
namespace FourCuts
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs FourBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z w : Fin n} {k l : ℕ}
variable {L M N P : Multiset ℕ}

open FourHub
variable {d : Data} {e r : ℕ} {T J : Uni}

theorem Readout.total (a : Readout G univ x e r T J) :
    Trace G univ x e r T J := by
  obtain ⟨p,q,a,rfl,rfl⟩ := a
  simpa only [card_univ,Fintype.card_fin,tsub_self,pow_zero,one_mul] using a

def armT (n : ℕ) (L : Multiset ℕ) := bank n L - L.card*u^n
def armJ (n : ℕ) (L : Multiset ℕ) := -2*bank n L

set_option maxHeartbeats 700000 in
theorem read_layout (ht : G.IsTree) (a : Realizes G d) :
    ∃ x ∈ hubs G, ∃ e, Trace G univ x e (arms d).card
      (trunkT n d + armT n (arms d)) (trunkJ n d + armJ n (arms d)) := by
  rcases d with ⟨t,ma,mb,mc,md,g,k,h⟩
  cases t
  · change PathForm G ma mb mc md g k h at a
    obtain ⟨g0,k0,h0,ha,hb,hc,hd,x,y,z,w,P,Q,R,W,L,M,hubs_eq,a,b,c,d,j,r,v⟩ := a
    have j' := Readout.span ht j g0 (spider ht b) (spider ht a) ha
    have r' := Readout.span ht r h0 (spider ht c) (spider ht d) hd
    have v' := Readout.span ht v k0 j' r' (by omega)
    have m : M.card = 1+md.sum+h+mc.sum := by
      rw [span_size r,spider_size c,spider_size d]
      omega
    refine ⟨y,by rw [hubs_eq];simp,mb.card+1+1,?_⟩
    rw [spider_size a,spider_size d,m] at v'
    simp only [Nat.cast_add] at v'
    simp only [arms,trunkT,trunkJ,armT,armJ,across,pktT,pktJ,thirdStart,thirdLeaves,
      bank_add,Multiset.card_add,Nat.cast_add,Bool.false_eq_true,ite_false]
    convert v'.total using 1 <;> ring
  · change StarForm G ma mb mc md g k h at a
    obtain ⟨g0,k0,h0,ha,hc,hd,x,y,z,w,P,Q,R,W,L,M,hubs_eq,a,b,c,d,j,r,v⟩ := a
    have j' := Readout.span ht j g0 (spider ht b) (spider ht a) ha
    have r' := Readout.span ht r k0 j' (spider ht c) hc
    have v' := Readout.span ht v h0 r' (spider ht d) hd
    refine ⟨y,by rw [hubs_eq];simp,mb.card+1+1+1,?_⟩
    rw [spider_size a,spider_size c,spider_size d] at v'
    simp only [arms,trunkT,trunkJ,armT,armJ,across,pktT,pktJ,thirdStart,thirdLeaves,
      bank_add,Multiset.card_add,Nat.cast_add,ite_true]
    convert v'.total using 1 <;> ring

end FourCuts
end
