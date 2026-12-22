import Conjectures.ChromaticTrees.FourBranchingReconstruction.ResidualCuts
import Conjectures.ChromaticTrees.FourBranchingReconstruction.ResidualPole
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Pool

noncomputable section
namespace Cross
open Finset SimpleGraph ForestSignature TwigTree FourBoughs FourHub FourCuts
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D M O Z N : Multiset ℕ} {g k h s t r : ℕ}

lemma small_size
    (x : Same ⟨false,A,B,C,D,g,k,h⟩ ⟨true,M,O,Z,N,s,1,r⟩)
    (ha : A.card=2) (hb : B.card=1) (hc : C.card=2) (hd : D.card=2)
    (hm : M.card=2) (ho : O.card=0) (hz : Z.card=3) (hn : N.card=2)
    (e : Z.sum = B.sum + C.sum) :
    B.sum = k+h-1 := by
  have q := x.first_layer (n:=1)
    (by simp [Above,freeAll,ha,hb,hc,hd]) (by simp [Above,freeAll,hm,ho,hz,hn])
  have f := congrArg Multiset.sum (x.incidence q).2
  have p := congrArg Multiset.sum x.lengths.1
  have l := congrArg Multiset.sum x.lengths.2
  simp [pool,pick,freeAll,ha,hb,hc,hd,hm,ho,hz,hn] at f
  simp [arms] at p
  simp [gaps] at l
  omega

set_option maxHeartbeats 700000 in
lemma close_case (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : Realizes G ⟨false,A,B,C,D,g,k,1⟩) (b : Realizes H ⟨true,M,O,Z,N,s,1,r⟩)
    (x : Same ⟨false,A,B,C,D,g,k,1⟩ ⟨true,M,O,Z,N,s,1,r⟩)
    (ha : A.card=2) (hb : B.card=1) (hc : C.card=2) (hd : D.card=2)
    (hm : M.card=2) (ho : O.card=0) (hz : Z.card=3) (hn : N.card=2)
    (e1 : Z.sum=B.sum+C.sum) (e2 : C.sum=A.sum+g+k-1)
    (pg : 1 < g) (pk : 1 < k) (size : B.sum=k) (sizeD : D.sum=g-1+(k-1)) : False := by
  have o : O = 0 := Multiset.card_eq_zero.mp ho
  have y := data_size a
  have p := congrArg Multiset.sum x.lengths.1
  simp only [arms,Multiset.sum_add,o,Multiset.sum_zero] at p y
  apply cut_impossible (n+1) (1+A.sum) (1+D.sum) (1+M.sum) (1+N.sum)
    (1+A.sum+g) (1+D.sum+1) (1+M.sum+s) (1+N.sum+r)
    (1+A.sum+g+B.sum) (1+Z.sum) (by omega) (by omega) (by omega) (by omega) (by omega)
  intro z
  have t := FourCuts.tables ht hu hs a b x.lengths.1 z
  simp only [first,second,across,thirdStart,thirdLeaves,arms,Multiset.card_add,
    Bool.false_eq_true,ite_false,ite_true,ha,hb,hc,hd,hm,ho,hz,hn] at t
  exact cut_read (n+1) z _ _ _ _ _ _ _ _ _ _ (1+D.sum+1+C.sum)
    (by omega) (by omega) (1+D.sum+1+C.sum+k) (by omega) t.1 t.2

theorem last (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : PathForm G A B C D g k h) (b : StarForm H M O Z N s t r)
    (ha : A.card=2) (hb : B.card=1) (hc : C.card=2) (hd : D.card=2)
    (hm : M.card=2) (ho : O.card=0) (hz : Z.card=3) (hn : N.card=2)
    (e1 : Z.sum=B.sum+C.sum) (e2 : C.sum=A.sum+g+k-1) (e3 : t=1) : False := by
  subst t
  have ap : Realizes G ⟨false,A,B,C,D,g,k,h⟩ := a
  have bp : Realizes H ⟨true,M,O,Z,N,s,1,r⟩ := b
  have x := same_of_csf ht hu ap bp hs
  have q := read_pole x ha hb hc hd hm ho hz hn
  have size := small_size x ha hb hc hd hm ho hz hn e1
  have pg : 0 < g := a.1
  have pk : 0 < k := a.2.1
  have ph : 0 < h := a.2.2.1
  obtain ⟨ga,gb,_,gd⟩ := a.good
  have l : 1 ∈ ({g,k,h} : Multiset ℕ) := by
    change 1 ∈ gaps (⟨false,A,B,C,D,g,k,h⟩ : Data)
    rw [x.lengths.2]
    simp [gaps]
  simp at l
  by_cases ek : k = 1
  · subst k; exact no_middle q pg ph gb size
  have k' : 1 < k := by omega
  by_cases eg : g = 1
  · subst g; exact no_left q k' ph ga gb
  have g' : 1 < g := by omega
  have eh : h = 1 := by omega
  subst h
  have d := right_pair q g' k' gd
  apply close_case ht hu hs ap bp x ha hb hc hd hm ho hz hn e1 e2 g' k' (by omega)
  simp [d]

end Cross
