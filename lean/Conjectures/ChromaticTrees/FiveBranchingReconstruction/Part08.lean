import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part07
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part02
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part05

/- Swaps -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


lemma Track.back {a b c d e : ℕ} {x : Counts} (h : Track (rowP a b c d e) x) :
    Track (rowP e d c b a) x := by
  obtain ⟨L,s,v,k⟩ := h
  refine ⟨L,?_,v,?_⟩
  · simp only [mass,rowP] at s ⊢; omega
  · rw [← k]
    simp only [rowP,sides,quad,Multiset.cons_swap,Nat.add_comm]

lemma bonesBack (a b c d e : ℕ) : bones (rowP a b c d e) = bones (rowP e d c b a) := by
  simp only [bones,rowP,pair,Multiset.cons_swap]

lemma commonMiddle {a b c d i : ℕ}
    (h : pair a b ::ₘ pair c d ::ₘ 0 = pair a c ::ₘ pair b i ::ₘ 0) :
    b = c ∨ a = d := by
  rcases twin h with ⟨s,q⟩|⟨s,q⟩ <;>
    have u := twin s <;> have v := twin q <;> omega

lemma swapLeft {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hd : 2 ≤ d) (he : 2 ≤ e)
    (t : Track (rowP a b c d e) (rowP a c b d e))
    (u : bones (rowP a b c d e) = bones (rowP a c b d e)) :
    Agreement (rowP a b c d e) (rowP a c b d e) := by
  have z := pathTrack t rfl
  have w : pair b c ::ₘ pair d e ::ₘ pair a b ::ₘ pair c d ::ₘ 0 =
      pair b c ::ₘ pair d e ::ₘ pair a c ::ₘ pair b d ::ₘ 0 := by
    simpa only [bones,rowP,pair,Multiset.cons_swap] using u
  have r := commonMiddle (takeOut (takeOut w))
  have : b = c := by omega
  subst c
  exact .same _

lemma swapRight {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hd : 2 ≤ d) (he : 2 ≤ e)
    (t : Track (rowP a b c d e) (rowP a b d c e))
    (u : bones (rowP a b c d e) = bones (rowP a b d c e)) :
    Agreement (rowP a b c d e) (rowP a b d c e) := by
  have v := swapLeft he hd hc hb ha t.back.turn.back.turn
    ((bonesBack ..).symm.trans (u.trans (bonesBack ..)))
  exact .orient (.rev ..) (.orientR (.rev ..) v)

lemma swapWide {a b c d e : ℕ}
    (u : bones (rowP a b c d e) = bones (rowP a d c b e)) :
    Agreement (rowP a b c d e) (rowP a d c b e) := by
  have w : pair b c ::ₘ pair c d ::ₘ pair a b ::ₘ pair d e ::ₘ 0 =
      pair b c ::ₘ pair c d ::ₘ pair a d ::ₘ pair b e ::ₘ 0 := by
    simpa only [bones,rowP,pair,Multiset.cons_swap] using u
  have z := takeOut (takeOut w)
  have f : b = d ∨ a = e := by
    rcases twin z with ⟨p,_⟩|⟨p,_⟩ <;> have h := twin p <;> omega
  rcases f with rfl|rfl
  · exact .same _
  · exact .pathRev ..

lemma seeEdge {a b c d e x y : ℕ}
    (u : pair x y ∈ bones (rowP a b c d e)) :
    (x = a ∧ y = b ∨ x = b ∧ y = a) ∨
    (x = b ∧ y = c ∨ x = c ∧ y = b) ∨
    (x = c ∧ y = d ∨ x = d ∧ y = c) ∨
    (x = d ∧ y = e ∨ x = e ∧ y = d) := by
  simp only [rowP,bones,Multiset.mem_cons,Multiset.notMem_zero,or_false] at u
  rcases u with f|f|f|f
  · exact .inl (twin f)
  · exact .inr (.inl (twin f))
  · exact .inr (.inr (.inl (twin f)))
  · exact .inr (.inr (.inr (twin f)))

lemma spinLeft {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hd : 2 ≤ d) (he : 2 ≤ e)
    (t : Track (rowP a b c d e) (rowP a c d b e))
    (u : bones (rowP a b c d e) = bones (rowP a c d b e)) :
    Agreement (rowP a b c d e) (rowP a c d b e) := by
  by_cases bc : b = c
  · subst c; exact swapRight ha hb hb hd he t u
  by_cases bd : b = d
  · subst d; exact swapLeft ha hb hc hb he t u
  by_cases cd : c = d
  · subst d; exact swapWide u
  by_cases ae : a = e
  · subst e
    have h := swapRight ha hb hc hd ha t.turn.back.turn (u.trans (bonesBack ..))
    exact .orientR (.rev ..) h
  have r := seeEdge (a:=a) (b:=c) (c:=d) (d:=b) (e:=e) (x:=a) (y:=b)
    (by rw [← u]; simp [bones,rowP])
  have ad : a = d := by omega
  have s := seeEdge (a:=a) (b:=c) (c:=d) (d:=b) (e:=e) (x:=b) (y:=c)
    (by rw [← u]; simp [bones,rowP])
  have ce : c = e := by omega
  have z := pathTrack t rfl
  have f : b = a+e := by omega
  subst d c b
  exact (.diagonal ae : Agreement _ _).turn

end Counts

end Bough
end LeafSplit
end

/- LargeMatch -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


lemma orderedPath {a b c d e j k l : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e)
    (t : Track (rowP a b c d e) (rowP a j k l e))
    (u : bones (rowP a b c d e) = bones (rowP a j k l e))
    (s : trio b c d = trio j k l) :
    Agreement (rowP a b c d e) (rowP a j k l e) := by
  rcases triple s with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact .same _
  · exact swapRight ha hb hc hd he t u
  · exact swapLeft ha hb hc hd he t u
  · exact (spinLeft ha hd hb hc he t.turn u.symm).turn
  · exact spinLeft ha hb hc hd he t u
  · exact swapWide u

lemma fixedPath {a b c d e i j k l m : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e)
    (t : Track (rowP a b c d e) (rowP i j k l m))
    (q : Plenty (rowP a b c d e) (rowP i j k l m)) :
    Agreement (rowP a b c d e) (rowP i j k l m) := by
  have r : trio b c d = trio j k l := q.centers
  have z : pair a e = pair i m := pathEnds q.masses r
  rcases twin z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact orderedPath ha hb hc hd he t q.edges r
  · exact Agreement.orientR (.rev ..) (orderedPath ha hb hc hd he t.turn.back.turn
      (q.edges.trans (bonesBack ..)) (by simpa only [trio,Multiset.cons_swap] using r))

theorem allLarge {x y : Counts} {t u : Board} (s : Sample 0 x t) (r : Sample 0 y u)
    (q : t = u) : Agreement x y := by
  have h := abundance s r q
  have w := h.kind
  have z := tracking s r q
  cases s with
  | PNNN ha hb hc hd he =>
    cases r <;> try contradiction
    exact fixedPath ha hb hc hd he z h
  | FNNN ha hb hc hd he =>
    cases r <;> try contradiction
    exact fixedBranch hd he z h
  | SNNN =>
    cases r <;> try contradiction
    exact fixedStar h

end Counts

end Bough
end LeafSplit
end

/- Middle -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


def Repeated (t : Board) := ∃ R : Block, t.g4 = R ::ₘ R ::ₘ 0

/-- Two distinct terms. The last three indices list the four nonsmall masses,
the neighbors of the unique unit mass, and the two remaining shifts. -/
inductive Different : Counts → Board → Block → Block → Block → Prop
  | inner {a b d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e) (ne : b ≠ d) :
      Different (rowP a b 1 d e) (drawPN1N a b d e) (quad a b d e) (pair d b) (pair b d)
  | outer {a c d e : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) (ne : a ≠ c) :
      Different (rowP a 1 c d e) (drawP1NN a c d e) (quad a c d e) (pair c a) (pair c d)
  | fork {a c d e : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) (ne : a ≠ c) :
      Different (rowF a 1 c d e) (drawF1NN a c d e) (quad a c d e) (pair c a) (pair c (c+1))

/-- One repeated term. The final index is recoverable by one shift. -/
inductive Single : Counts → Board → Block → ℕ → Prop
  | bare {x : Counts} {a b d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e)
      (p : Bent x b (trio a d e) (pair (a+b) (d+e))) :
      Single x (drawFN0N a b d e) (quad a b d e) b
  | fork {a d e : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (he : 2 ≤ e) :
      Single (rowF a 1 a d e) (drawF1NN a a d e) (quad a (a+1) d e) (a+1)
  | inner {a b e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (he : 2 ≤ e) :
      Single (rowP a b 1 b e) (drawPN1N a b b e) (quad a b (b+1) e) b

lemma bend_eq (a d e : ℕ) :
    drawP1NN a a d e = drawFN0N e d a (a+1) := by
  simp only [drawP1NN,drawFN0N,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,
    Multiset.cons_swap]

lemma middle_eq {X R S : Block} {t : Board} {a b : ℕ}
    (h : Bump X a R) (k : Bump X b S) (r : t.g4 = R ::ₘ S ::ₘ 0) :
    Repeated t ↔ a = b := by
  constructor
  · rintro ⟨U,f⟩
    have z := twin (r.symm.trans f)
    have q : R = S := by rcases z with ⟨p,g⟩|⟨p,g⟩ <;> exact p.trans g.symm
    subst S
    exact h.read k
  · intro p
    subst b
    unfold Bump at h k
    have z := add_right_cancel (h.trans k.symm)
    exact ⟨S,by rw [r,z]⟩

lemma bumpOuter (a c d e : ℕ) : Bump (quad a c d e) c (quad a (1+c) d e) := by
  rw [Nat.add_comm 1 c]
  exact forkBase ..

lemma repInner (a b d e : ℕ) : Repeated (drawPN1N a b d e) ↔ b = d := by
  exact (middle_eq (t := drawPN1N a b d e) (forkRight a b d e) (forkBase a b d e) rfl).trans eq_comm

lemma repOuter (a c d e : ℕ) : Repeated (drawP1NN a c d e) ↔ a = c := by
  exact (middle_eq (t := drawP1NN a c d e) (bumpOuter a c d e) (Bump.direct a c d e) rfl).trans eq_comm

lemma repFork (a c d e : ℕ) : Repeated (drawF1NN a c d e) ↔ a = c := by
  exact (middle_eq (t := drawF1NN a c d e) (bumpOuter a c d e) (Bump.direct a c d e) rfl).trans eq_comm

lemma Sample.diverse {x : Counts} {t : Board} (s : Sample 3 x t) (z : ¬ Repeated t) :
    ∃ M N K, Different x t M N K := by
  cases s with
  | PN1N ha hb hd he => exact ⟨_,_,_,.inner ha hb hd he (mt (repInner ..).mpr z)⟩
  | P1NN ha hc hd he => exact ⟨_,_,_,.outer ha hc hd he (mt (repOuter ..).mpr z)⟩
  | F1NN ha hc hd he => exact ⟨_,_,_,.fork ha hc hd he (mt (repFork ..).mpr z)⟩
  | FN0N => exact (z ⟨_,rfl⟩).elim

lemma Sample.single {x : Counts} {t : Board} (s : Sample 3 x t) (z : Repeated t) :
    ∃ M k, Single x t M k := by
  cases s with
  | PN1N ha hb hd he =>
    obtain rfl := (repInner ..).mp z
    exact ⟨_,_,.inner ha hb he⟩
  | P1NN ha hc hd he =>
    obtain rfl := (repOuter ..).mp z
    rw [bend_eq]
    exact ⟨_,_,.bare he hd ha (by omega) (.path ..)⟩
  | F1NN ha hc hd he =>
    obtain rfl := (repFork ..).mp z
    exact ⟨_,_,.fork ha hd he⟩
  | FN0N ha hb hd he => exact ⟨_,_,.bare ha hb hd he (.fork ..)⟩

end Counts

end Bough
end LeafSplit
end

/- StepMatch -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


variable {x y : Counts} {t u : Board} {M N K M' N' K' : Block} {v' z' : ℕ}

lemma Single.sign (s : Single x t M v') :
    t.g4 = M ::ₘ M ::ₘ 0 ∧ t.w + (v' ::ₘ 0) = (2 ::ₘ M) + succs (v' ::ₘ 0) := by
  cases s <;> simp only [drawFN0N,drawF1NN,drawPN1N,quad,succs,Multiset.map_cons,
    Multiset.map_zero,Multiset.cons_add,Multiset.zero_add,Nat.succ_eq_add_one,Multiset.cons_swap,
    Nat.add_comm, Nat.add_assoc, Nat.add_left_comm, and_self, true_and, show (1:ℕ)+1=2 by rfl]

lemma Single.compare (s : Single x t M v') (r : Single y u N z') (p : t = u) :
    M = N ∧ v' = z' := by
  subst u
  have h := s.sign.1.symm.trans r.sign.1
  have w : M = N := (twin h).elim And.left And.left
  subst N
  exact ⟨rfl,lonely (transfer s.sign.2 r.sign.2)⟩

lemma Different.steps (s : Different x t M N K) :
    (∃ (a b : ℕ) (P Q : Block), N = pair a b ∧ t.g4 = P ::ₘ Q ::ₘ 0 ∧
      Bump M a P ∧ Bump M b Q ∧ a ≠ b) ∧ t.w + K = (2 ::ₘ M) + succs K := by
  cases s with
  | @inner a b d e _ _ _ _ ne =>
    exact ⟨⟨_,_,_,_,rfl,rfl,forkRight a b d e,forkBase a b d e,ne.symm⟩,by
      simp only [drawPN1N,quad,pair,succs,Multiset.map_cons,Multiset.map_zero,
        Multiset.cons_add,Multiset.zero_add,Nat.succ_eq_add_one,Multiset.cons_swap]⟩
  | @outer a c d e _ _ _ _ ne =>
    exact ⟨⟨_,_,_,_,rfl,rfl,bumpOuter a c d e,Bump.direct a c d e,ne.symm⟩,by
      simp only [drawP1NN,quad,pair,succs,Multiset.map_cons,Multiset.map_zero,
        Multiset.cons_add,Multiset.zero_add,Nat.succ_eq_add_one,Multiset.cons_swap]⟩
  | @fork a c d e _ _ _ _ ne =>
    exact ⟨⟨_,_,_,_,rfl,rfl,bumpOuter a c d e,Bump.direct a c d e,ne.symm⟩,by
      simp only [drawF1NN, Nat.add_assoc, show (1:ℕ)+1=2 by rfl,quad,pair,succs,Multiset.map_cons,Multiset.map_zero,
        Multiset.cons_add,Multiset.zero_add,Nat.succ_eq_add_one,Multiset.cons_swap]⟩

lemma Different.compare (s : Different x t M N K) (r : Different y u M' N' K')
    (p : t = u) : M = M' ∧ N = N' ∧ K = K' := by
  subst u
  obtain ⟨⟨a,b,P,Q,rfl,v,h,k,g⟩,f⟩ := s.steps
  obtain ⟨⟨i,j,U,V,rfl,w,l,m,_⟩,s2⟩ := r.steps
  rcases lookup2 h k l m (v.symm.trans w) with ⟨rfl,zy⟩|z
  · exact ⟨rfl,zy,transfer f s2⟩
  · exact (g z.1).elim

end Counts

end Bough
end LeafSplit
end

/- Turnings -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


lemma quadEnds {a b d e i k l m : ℕ}
    (h : quad a b d e = quad i k l m)
    (q : pair b d = pair k l) : pair a e = pair i m := by
  have u : quad b d a e = quad k l i m := by
    simpa only [quad,Multiset.cons_swap] using h
  exact cancelTwo u q

lemma unitCenter {a b d e i j l m : ℕ}
    (ha : 2 ≤ a) (he : 2 ≤ e) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (t : Track (rowP a b 1 d e) (rowP i j 1 l m))
    (p : quad a b d e = quad i j l m) (q : pair b d = pair j l) :
    Agreement (rowP a b 1 d e) (rowP i j 1 l m) := by
  have f := quadEnds p q
  have r := pathTrack t f
  have z := twin q
  have w := twin f
  have v : (a=i ∧ b=j ∧ d=l ∧ e=m) ∨ (a=m ∧ b=l ∧ d=j ∧ e=i) := by
    rcases w with ⟨w₁,w₂⟩|⟨w₁,w₂⟩ <;> rcases z with ⟨z₁,z₂⟩|⟨z₁,z₂⟩ <;> omega
  rcases v with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact .same _
  · exact .pathRev ..


lemma missingRow {k : ℕ} (hk : 2 ≤ k) :
    trio (k+1) (k+2) (k+2) ∉ (drawP1NN (k+1) k (k+1) 2).g3 := by
  intro h
  simp only [drawP1NN,Multiset.mem_cons,Multiset.notMem_zero,or_false] at h
  rcases h with z|z|z|z|z <;> have p := triple z <;> omega

lemma flippedRow (a b d e : ℕ) :
    (drawPN1N a b d e).g3 = (drawPN1N e d b a).g3 := by
  simp only [drawPN1N,Multiset.cons_swap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

lemma matchOnly {a b d e i k l m : ℕ}
    (ha : 2 ≤ a) (he : 2 ≤ e) (hb : 2 ≤ b) (hd : 2 ≤ d) (ne : b ≠ d)
    (t : Track (rowP a b 1 d e) (rowP i 1 k l m))
    (q : pair b d = pair k l) (r : pair d b = pair k i) (end₁ : a=i) (end₂ : e=m)
    (V : (drawPN1N a b d e).g3 = (drawP1NN i k l m).g3) : False := by
  subst i m
  have z := pathTrack t rfl
  have g := twin r
  have f := twin q
  have u : a=k+1 ∧ b=k+1 ∧ d=k ∧ e=2 ∧ l=k+1 := by
    rcases g with ⟨w₁,w₂⟩|⟨w₁,w₂⟩ <;> rcases f with ⟨z₁,z₂⟩|⟨z₁,z₂⟩ <;> omega
  obtain ⟨ha1,hb1,hd1,he1,hl1⟩ := u
  subst a b d e l
  apply missingRow hd
  rw [← V]
  simp only [drawPN1N,Multiset.mem_cons]
  exact Or.inr (Or.inl trivial)
lemma unitMixed {a b d e i k l m : ℕ}
    (ha : 2 ≤ a) (he : 2 ≤ e) (hb : 2 ≤ b) (hd : 2 ≤ d) (ne : b ≠ d)
    (t : Track (rowP a b 1 d e) (rowP i 1 k l m))
    (p : quad a b d e = quad i k l m)
    (q : pair b d = pair k l) (r : pair d b = pair k i)
    (H : drawPN1N a b d e = drawP1NN i k l m) :
    Agreement (rowP a b 1 d e) (rowP i 1 k l m) := by
  have f := quadEnds p q
  have V := congrArg Board.g3 H
  exfalso
  rcases twin f with ⟨u,v⟩|⟨u,v⟩
  · exact matchOnly ha he hb hd ne t q r u v V
  · exact matchOnly he ha hd hb ne.symm t.back ((Multiset.cons_swap ..).trans q)
      ((Multiset.cons_swap ..).trans r) v u ((flippedRow ..).trans V)

lemma unitOuter {a c d e i k l m : ℕ}
    (ha : 2 ≤ a) (he : 2 ≤ e) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (t : Track (rowP a 1 c d e) (rowP i 1 k l m))
    (p : quad a c d e = quad i k l m)
    (q : pair c d = pair k l) (r : pair c a = pair k i) :
    Agreement (rowP a 1 c d e) (rowP i 1 k l m) := by
  have f := quadEnds p q
  have z := pathTrack t f
  have g := twin r
  have h : a=i ∧ c=k ∧ d=l ∧ e=m := by
    rcases twin f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases twin q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  exact .same _

lemma unitFork {a c d e i k l m : ℕ}
    (p : quad a c d e = quad i k l m)
    (q : pair c (c+1) = pair k (k+1)) (r : pair c a = pair k i) :
    Agreement (rowF a 1 c d e) (rowF i 1 k l m) := by
  have x := twin q
  have : c = k := by omega
  subst k
  obtain rfl := lonely (takeOut r)
  exact Agreement.forkEq (takeOut (takeOut p))

end Counts

end Bough
end LeafSplit
end

/- Plain -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


lemma bareMatch {x y : Counts} {a b d e i j l m : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hl : 2 ≤ l) (hm : 2 ≤ m)
    (p : Bent x b (trio a d e) (pair (a+b) (d+e)))
    (q : Bent y j (trio i l m) (pair (i+j) (l+m)))
    (h : drawFN0N a b d e = drawFN0N i j l m)
    (r : quad a b d e = quad i j l m) (w : b = j) : Agreement x y := by
  subst j
  have t := tracking (.FN0N ha hb hd he) (.FN0N hi hj hl hm) h
  have v : trio a d e = trio i l m := by
    unfold quad at r
    rw [Multiset.cons_swap a b,Multiset.cons_swap i b] at r
    exact takeOut r
  obtain ⟨L,af,ag,s⟩ := t
  simp only [rowF,mass,sides,quad,Multiset.map_cons,Multiset.map_zero] at af ag s
  have eqn := lonely (cancelThree s (liftTriple (rim L) v))
  exact Agreement.elbows p q v
    ((rim_left (l := L) (by omega) rfl).trans (eqn.trans (rim_left (by omega) rfl).symm))

lemma forkAgainstMiddle {a b c d e i j m : ℕ} (hi : 2 ≤ i) (hm : 2 ≤ m)
    (t : Track (rowF a b c d e) (rowP i j 1 j m))
    (r : trio a d e = trio i m (j+1)) : False := by
  obtain ⟨L,f,g,h⟩ := t
  simp only [rowP,rowF,mass,sides,quad,Multiset.map_cons,Multiset.map_zero] at f g h
  have q := liftTriple (rim L) r
  have z := congrArg (fun s : Bag => s + (rim L (a+b) ::ₘ 0)) q
  simp only [Multiset.cons_add,Multiset.zero_add] at z
  have u := takeOut (takeOut (z.symm.trans h))
  have v := splitPair u (by omega) (by omega) (by omega) (by omega)
  omega

lemma againstBare {a b d e i j m : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hm : 2 ≤ m)
    (h : drawFN0N a b d e = drawPN1N i j j m)
    (r : quad a b d e = quad i j (j+1) m) (w : b = j) : False := by
  subst j
  apply forkAgainstMiddle hi hm (tracking (.FN0N ha hb hd he) (.PN1N hi hj hj hm) h)
  unfold quad at r
  rw [Multiset.cons_swap a b,Multiset.cons_swap i b] at r
  simpa only [trio,Multiset.cons_swap] using takeOut r

lemma againstFork {a d e i j m : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (he : 2 ≤ e)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hm : 2 ≤ m)
    (h : drawF1NN a a d e = drawPN1N i j j m)
    (r : quad a (a+1) d e = quad i j (j+1) m) (w : a+1 = j) : False := by
  subst j
  apply forkAgainstMiddle hi hm (tracking (.F1NN ha ha hd he) (.PN1N hi hj hj hm) h)
  unfold quad at r
  rw [Multiset.cons_swap a (a+1),Multiset.cons_swap i (a+1)] at r
  simpa only [trio,Multiset.cons_swap] using takeOut r

lemma middlePair {a b e i j m : ℕ} (p : quad a b (b+1) e = quad i j (j+1) m)
    (w : b = j) : Agreement (rowP a b 1 b e) (rowP i j 1 j m) := by
  subst j
  have u := quadEnds p rfl
  rcases twin u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .same _
  · exact .pathRev ..

lemma forkPair {a d e i l m : ℕ} (p : quad a (a+1) d e = quad i (i+1) l m)
    (w : a+1 = i+1) : Agreement (rowF a 1 a d e) (rowF i 1 i l m) := by
  have z : a = i := by omega
  subst i
  exact Agreement.forkEq (takeOut (takeOut p))

end Counts

end Bough
end LeafSplit
end

/- TwinMatch -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


lemma noForkRow {a d e : ℕ} (hd : d < a) (he : e < a) :
    trio a (a+1) (a+1) ∉ (drawF1NN a a d e).g3 := by
  intro h
  have u : d ∉ trio a (a+1) (a+1) := by simp [trio]; omega
  have v : e ∉ trio a (a+1) (a+1) := by simp [trio]; omega
  simp only [drawF1NN,Multiset.mem_cons,Multiset.notMem_zero,or_false] at h
  rcases h with p|p|p|p|p
  · apply u; rw [p]; simp
  · apply u; rw [p]; simp
  · apply v; rw [p]; simp
  · apply v; rw [p]; simp
  · apply u; rw [p]; simp

lemma forkAgainstBare {a d e i j l m : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (he : 2 ≤ e)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hl : 2 ≤ l) (hm : 2 ≤ m)
    (h : drawF1NN a a d e = drawFN0N i j l m)
    (r : quad a (a+1) d e = quad i j l m) (w : a+1 = j) : False := by
  subst j
  have t := tracking (.F1NN ha ha hd he) (.FN0N hi hj hl hm) h
  have v : trio a d e = trio i l m := by
    unfold quad at r
    rw [Multiset.cons_swap a (a+1),Multiset.cons_swap i (a+1)] at r
    exact takeOut r
  obtain ⟨L,af,ag,s⟩ := t
  simp only [rowF,mass,sides,quad,Multiset.map_cons,Multiset.map_zero] at af ag s
  have eqn := lonely (cancelThree s (liftTriple (rim L) v))
  have f := rim_test eqn (by omega) (by omega)
  have g := triple v
  have z : i = a := by omega
  subst i
  have y : l+m = a+1 := by omega
  apply noForkRow (a := a) (d := d) (e := e) (by omega) (by omega)
  rw [h]
  simp [drawFN0N,trio,y]

theorem singleAgree {x y : Counts} {s r : Board} {M N : Block} {v z : ℕ}
    (u : Single x s M v) (w : Single y r N z) (p : s = r) : Agreement x y := by
  obtain ⟨h,q⟩ := u.compare w p
  cases u with
  | bare ha hb hd he b =>
    cases w with
    | bare hi hj hl hm c => exact bareMatch ha hb hd he hi hj hl hm b c p h q
    | fork hi hl hm => exact (forkAgainstBare hi hl hm ha hb hd he p.symm h.symm q.symm).elim
    | inner hi hj hm => exact (againstBare ha hb hd he hi hj hm p h q).elim
  | fork ha hd he =>
    cases w with
    | bare hi hj hl hm => exact (forkAgainstBare ha hd he hi hj hl hm p h q).elim
    | fork => exact forkPair h q
    | inner hi hj hm => exact (againstFork ha hd he hi hj hm p h q).elim
  | inner ha hb he =>
    cases w with
    | bare hi hj hl hm => exact (againstBare hi hj hl hm ha hb he p.symm h.symm q.symm).elim
    | fork hi hl hm => exact (againstFork hi hl hm ha hb he p.symm h.symm q.symm).elim
    | inner => exact middlePair h q

end Counts

end Bough
end LeafSplit
end

/- CrossUnit -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


lemma reachFork {a b c d e i k l m x : ℕ}
    (t : Track (rowP a b c d e) (rowF i 1 k l m))
    (r : trio a e x = trio i l m) :
    let L := a+b+c+d+e
    ((a+b = x ∨ a+b+x = L) ∧ (d+e = i+1 ∨ d+e+(i+1) = L)) ∨
    ((a+b = i+1 ∨ a+b+(i+1) = L) ∧ (d+e = x ∨ d+e+x = L)) := by
  obtain ⟨L,p,q,h⟩ := t
  simp only [rowP,rowF,mass,sides,quad,Multiset.map_cons,Multiset.map_zero] at p q h
  have y := liftTriple (rim L) r
  have f := congrArg (fun s : Bag => s + (rim L (i+1) ::ₘ 0)) y
  simp only [Multiset.cons_add,Multiset.zero_add] at f
  have u := takeOut (takeOut (h.trans f.symm))
  have z := triple r
  have v := splitPair u (by omega) (by omega) (by omega) (by omega)
  rw [← p] at v
  exact v

lemma noCenterFork {a b d e i k l m : ℕ}
    (ha : 2 ≤ a) (he : 2 ≤ e)
    (t : Track (rowP a b 1 d e) (rowF i 1 k l m))
    (p : quad a b d e = quad i k l m)
    (q : pair b d = pair k (k+1)) (r : pair d b = pair k i) :
    Agreement (rowP a b 1 d e) (rowF i 1 k l m) := by
  have u := twin q
  have v := twin r
  have hi : i = k+1 := by omega
  have f : quad d b a e = quad k i l m := by
    simpa only [quad,Multiset.cons_swap] using p
  have g : pair a e = pair l m := cancelTwo f r
  have z : trio a e i = trio i l m := by
    have h := congrArg (Multiset.cons i) g
    simpa only [trio,pair,Multiset.cons_swap] using h
  have y := reachFork t z
  omega

lemma noThree {k l m : ℕ} (hk : 2 ≤ k) (hl : l ≤ k) (hm : m ≤ k)
    (h : drawP1NN k (k+1) k 2 = drawF1NN (k+1) k l m) : False := by
  let x := trio (k+1) (k+1) (k+2)
  have z : x ∈ (drawP1NN k (k+1) k 2).g3 := by
    simp [drawP1NN,x,trio]
  rw [h] at z
  have u : l ∉ x := by simp [x,trio]; omega
  have v : m ∉ x := by simp [x,trio]; omega
  simp only [drawF1NN,Multiset.mem_cons,Multiset.notMem_zero,or_false] at z
  rcases z with t|t|t|t|t
  · apply u; rw [t]; simp
  · apply u; rw [t]; simp
  · apply v; rw [t]; simp
  · apply v; rw [t]; simp
  · apply u; rw [t]; simp

lemma noOuterFork {a c d e i k l m : ℕ}
    (ha : 2 ≤ a) (he : 2 ≤ e) (hk : 2 ≤ k)
    (t : Track (rowP a 1 c d e) (rowF i 1 k l m))
    (p : quad a c d e = quad i k l m)
    (q : pair c d = pair k (k+1)) (r : pair c a = pair k i)
    (h : drawP1NN a c d e = drawF1NN i k l m) :
    Agreement (rowP a 1 c d e) (rowF i 1 k l m) := by
  have u := twin q
  have v := twin r
  have w : quad c a d e = quad k i l m := by
    simpa only [quad,Multiset.cons_swap] using p
  have f : pair d e = pair l m := cancelTwo w r
  have y : pair a (k+1) = pair i d := by
    rcases show (a = i ∧ d = k+1) ∨ (a = d ∧ i = k+1) by omega with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact Multiset.cons_swap ..
  have z : trio a e (k+1) = trio i l m := by
    calc
      _ = e ::ₘ pair a (k+1) := Multiset.cons_swap ..
      _ = e ::ₘ pair i d := by rw [y]
      _ = i ::ₘ pair d e := by simp only [pair,Multiset.cons_swap]
      _ = _ := by rw [f]
  have cut := reachFork t z
  have ii : i = k+1 := by omega
  have ak : a = k := by omega
  have ck : c = k+1 := by omega
  have dk : d = k := by omega
  have e2 : e = 2 := by omega
  subst i a c d e
  have z1 := twin f
  exact (noThree hk (by omega) (by omega) h).elim

theorem differentAgree {x y : Counts} {s r : Board} {M N K M' N' K' : Block}
    (u : Different x s M N K) (v : Different y r M' N' K') (p : s = r)
    (t : Track x y) : Agreement x y := by
  obtain ⟨masses,near,levels⟩ := u.compare v p
  cases u with
  | inner ha hb hd he w =>
    cases v with
    | inner => exact unitCenter ha he hb hd t masses levels
    | outer => exact unitMixed ha he hb hd w t masses levels near p
    | fork => exact noCenterFork ha he t masses levels near
  | outer ha hc hd he w =>
    cases v with
    | inner hi hj hl hm z =>
      exact (unitMixed hi hm hj hl z t.turn masses.symm levels.symm near.symm p.symm).turn
    | outer => exact unitOuter ha he hc hd t masses levels near
    | fork _ hk => exact noOuterFork ha he hk t masses levels near p
  | fork _ hc =>
    cases v with
    | inner hi hj hl hm => exact (noCenterFork hi hm t.turn masses.symm levels.symm near.symm).turn
    | outer hi hk hl hm => exact (noOuterFork hi hm hc t.turn masses.symm levels.symm near.symm p.symm).turn
    | fork => exact unitFork masses levels near

end Counts

end Bough
end LeafSplit
end

/- SkeletonCases -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


theorem middle {x y : Counts} {s r : Board} (a : Sample 3 x s) (b : Sample 3 y r)
    (p : s = r) : Agreement x y := by
  subst r
  by_cases h : Repeated s
  · obtain ⟨M,v,f⟩ := a.single h
    obtain ⟨N,z,g⟩ := b.single h
    exact singleAgree f g rfl
  · obtain ⟨M,N,K,f⟩ := a.diverse h
    obtain ⟨M',N',K',g⟩ := b.diverse h
    exact differentAgree f g rfl (tracking a b rfl)

theorem samples {j : ℕ} {x y : Counts} {v u : Board}
    (s : Sample j x v) (r : Sample j y u) (p : v = u) : Agreement x y := by
  match j with
  | 0 => exact allLarge s r p
  | 1 =>
    cases s with
    | SN1N ha hb hd he =>
      cases r with
      | SN1N ga gb gd ge => exact ruleSN1NSN1N ha hb hd he ga gb gd ge p
  | 2 =>
    have t := tracking s r p
    cases s with
    | FN1N ha hb hd he =>
      cases r with
      | FN1N ga gb gd ge => exact ruleFN1NFN1N ha hb hd he ga gb gd ge t p
      | SN0N ga gb gd ge => exact ruleFN1NSN0N ha hb hd he ga gb gd ge t p
    | SN0N ha hb hd he =>
      cases r with
      | FN1N ga gb gd ge => exact (ruleFN1NSN0N ga gb gd ge ha hb hd he t.turn p.symm).turn
      | SN0N ga gb gd ge => exact ruleSN0NSN0N ha hb hd he ga gb gd ge p
  | 3 => exact middle s r p
  | 4 =>
    have t := tracking s r p
    cases s with
    | F11N ha hd he =>
      cases r with
      | F11N ga gd ge => exact ruleF11NF11N ha hd he ga gd ge t p
  | 5 =>
    have t := tracking s r p
    cases s with
    | P11N ha hd he =>
      cases r with
      | P11N ga gd ge => exact ruleP11NP11N ha hd he ga gd ge t p
  | 6 =>
    have t := tracking s r p
    cases s with
    | P1N1 ha hc he =>
      cases r with
      | P1N1 ga gc ge => exact ruleP1N1P1N1 ha hc he ga gc ge t p
      | F10N ga gd ge => exact ruleP1N1F10N ha hc he ga gd ge t p
    | F10N ha hd he =>
      cases r with
      | P1N1 ga gc ge => exact (ruleP1N1F10N ga gc ge ha hd he t.turn p.symm).turn
      | F10N ga gd ge => exact ruleF10NF10N ha hd he ga gd ge t p
  | 7 =>
    cases s with
    | P111 ha he =>
      cases r with
      | P111 ga ge => exact ruleP111P111 ha he ga ge p
  | _+8 => cases s

lemma Match.agree {x y : Counts} (h : Match x y) : Agreement x y := by
  obtain ⟨a,f,s⟩ := select h.left
  obtain ⟨b,g,r⟩ := select h.right
  rw [h.boardEq] at s
  exact .orient f (.orientR g (samples s r rfl))

theorem classify {p q : Five} (h : Five.Pairing G H p q) :
    Agreement (load p) (load q) := (matching h).agree

end Counts

end Bough
end LeafSplit
end

/- Scale -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {K : Type} [Field K]

/-- t records vertices and r records leaves. -/
structure Scale (K : Type) [Field K] where
  t : K
  r : K
  a : K
  ht : t ≠ 0
  hr : r ≠ 0
  ha : a ≠ 0
  line : t + (a-1) = t*r*a

namespace Scale
variable (s : Scale K)

def c : Values K := ⟨1,s.t,s.a-1⟩
def term (n l : ℕ) : K := s.t^n*s.r^l
def delta (e : Cut) : K := 1 - s.t^(e.k+1)*s.r
def fw (e : Cut) : K := s.term e.a e.l * s.delta e
def bw (e : Cut) : K := s.delta e / s.term (e.a+e.k) e.l
def pre (i : ℕ) := (s.c.leg i).p / s.a^2
def post (i : ℕ) := (s.c.leg i).q / (s.a^2 * s.term i 1)

def marked (n l : ℕ) (p q : K) : Pair K :=
  ⟨s.a^l,s.a^l*s.term n l,s.a^l*s.a*p,s.a^l*s.term n l*s.a*q⟩

theorem nt (n l : ℕ) : s.term n l ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ s.ht) (pow_ne_zero _ s.hr)

theorem term_add (n l m j : ℕ) : s.term (n+m) (l+j) = s.term n l*s.term m j := by
  simp only [term,pow_add]
  ring

theorem natural (n l m j : ℕ) (p q u v : K) :
    Values.mul (s.marked n l p q) (s.marked m j u v) =
    s.marked (n+m) (l+j) (p+u) (q+v) := by
  simp only [Values.mul,marked,pow_add,term_add]
  congr 1 <;> ring

theorem tip : s.c.base = s.marked 1 0 0 0 := by
  simp [Values.base,marked,term,c]

theorem single {i : ℕ} (h : 0 < i) : s.c.leg i = s.marked i 1 (s.pre i) (s.post i) := by
  obtain ⟨a,b⟩ := s.c.leg_vals h
  have e : (s.c.leg i).u = s.a := by
    rw [a];simp [c]
  have f : (s.c.leg i).v = s.a * s.term i 1 := by
    rw [b]
    simp only [c,term,pow_one,s.line]
    rw [← mul_assoc,← mul_assoc,← pow_succ,Nat.sub_add_cancel h]
    ring
  have na := s.ha
  have nb := s.nt i 1
  unfold marked
  conv_lhs =>
    rw [← show Pair.mk (s.c.leg i).u (s.c.leg i).v
      (s.c.leg i).p (s.c.leg i).q = s.c.leg i from rfl]
  rw [e,f,pow_one]
  congr 1
  · unfold pre; field_simp
  · unfold post; field_simp

theorem lift (n l k : ℕ) (p q : K) :
    s.c.bridge (s.marked n l p q) k =
    s.marked (n+k) l (p+s.fw ⟨n,l,k⟩) (q+s.bw ⟨n,l,k⟩) := by
  have e : s.term (n+k) l = s.t^k*s.term n l := by
    simp only [term,pow_add]
    ring
  have h := s.nt (n+k) l
  simp only [Values.bridge,marked,fw,bw,delta,c,one_pow,one_mul,s.line]
  congr 1
  · rw [e]; ring
  · rw [pow_succ]; ring
  · field_simp
    rw [e,pow_succ]
    ring
end Scale
end LeafSplit
end

/- Collect -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {K : Type} [Field K]

namespace Scale
variable (s : Scale K)
variable {L M : Multiset ℕ} {E F : Multiset Cut} {i : ℕ}

def payload (n : ℕ) (L : Multiset ℕ) (E : Multiset Cut) :=
  s.marked n L.card ((L.map s.pre).sum + (E.map s.fw).sum)
    ((L.map s.post).sum + (E.map s.bw).sum)

theorem spider (ht : G.IsTree) (h : Spider G v A L) :
    s.c.reads (s.c.measure G A v) = s.payload A.card L 0 := by
  induction h with
  | one => simp [s.c.atTip,Values.reads_init,s.tip,payload]
  | @add A B w L i _ b j ih =>
    rw [s.c.combine_eq ht j,s.c.reads_join,ih,s.c.onStick ht b]
    change Values.mul _ (s.c.leg i) = _
    rw [s.single b.pos,payload,payload,s.natural,card_union_of_disjoint j.dj,b.size]
    simp [add_comm]

theorem collect (ht : G.IsTree) (h : Frame G A v i L E) :
    s.c.reads (s.c.measure G A v) = s.payload A.card L E := by
  induction h with
  | bud p => exact s.spider ht p
  | @grow A v B w D i j L M E F k p q hj r ih ig =>
    have z := (s.c.ready ht q).2.1 hj
    rw [s.c.across ht r,s.c.reads_join, (s.c.pass_stem z k).2.2.2,ih,ig,
      payload,payload,payload,span_order r,s.lift,s.natural]
    simp only [Multiset.card_add, Multiset.map_cons, Multiset.map_add,Multiset.sum_cons,
      Multiset.sum_add,add_assoc]
    congr 1 <;> ring

def cuts (n l : ℕ) (E : Multiset Cut) : K :=
  (E.map s.fw).sum + s.term n l * (E.map s.bw).sum

theorem formula (ht : G.IsTree) (h : Frame G A v i L E) (hi : 3 ≤ i) :
    (s.c.x - s.c.y)*ab (s.c.measure G A v).closed = s.a^L.card * s.a *
      ((L.map s.pre).sum + s.term A.card L.card * (L.map s.post).sum +
        s.cuts A.card L.card E) := by
  rw [s.c.read_closed ((s.c.ready ht h).2.2 hi) (s.collect ht h)]
  simp only [payload,marked,cuts]
  ring

theorem equality {j : ℕ} (ht : G.IsTree) (hu : H.IsTree)
    (hs : ∀ m, countS G m = countS H m)
    (f : Frame G univ v i L E) (g : Frame H univ w j L F) (hi : 3 ≤ i) (hj : 3 ≤ j) :
    s.cuts n L.card E = s.cuts n L.card F := by
  have a := s.formula ht f hi
  rw [s.c.fromShape ht hu hs v w,s.formula hu g hj] at a
  rw [card_univ,Fintype.card_fin] at a
  exact (add_left_cancel (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ s.ha) s.ha) a)).symm

end Scale
end LeafSplit
end

/- Grid -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Grid

abbrev P := ℤ[X][X]
abbrev K := FractionRing P
def includeP : P →+* K := algebraMap P K

theorem faithful : Function.Injective includeP := IsFractionRing.injective P K

private theorem nz {f : P} (h : f ≠ 0) : includeP f ≠ 0 :=
  fun e => h (faithful (by simpa using e))

private theorem tx : includeP X ≠ 0 := nz X_ne_zero
private theorem ry : includeP (C X) ≠ 0 := nz (C_ne_zero.mpr X_ne_zero)

private theorem one_t : 1 - includeP X ≠ 0 := by
  rw [← map_one includeP,← map_sub]
  apply nz
  intro e
  have a := congrArg (fun p : P => p.coeff 0) e
  simp at a

private theorem one_tr : 1 - includeP X*includeP (C X) ≠ 0 := by
  rw [← map_one includeP,← map_mul,← map_sub]
  apply nz
  intro e
  have a := congrArg (fun p : P => p.coeff 0) e
  simp at a

def std : Scale K where
  t := includeP X
  r := includeP (C X)
  a := (1-includeP X)/(1-includeP X * includeP (C X))
  ht := tx
  hr := ry
  ha := div_ne_zero one_t one_tr
  line := by
    have he := one_tr
    field_simp
    ring

def rev (n l : ℕ) (e : Cut) : Cut := ⟨n-(e.a+e.k),l-e.l,e.k⟩

def mark (a l : ℕ) : P := C (X^l) * X^a

def forward (e : Cut) : P := mark e.a e.l - mark (e.a+(e.k+1)) (e.l+1)
def entries (n l : ℕ) (E : Multiset Cut) : P :=
  (E.map fun e => forward e + forward (rev n l e)).sum

theorem mark_val (a l : ℕ) : includeP (mark a l) = std.term a l := by
  rw [mark,map_pow C,map_mul,map_pow,map_pow,mul_comm]
  rfl

theorem forwards (e : Cut) : includeP (forward e) = std.fw e := by
  rw [forward,map_sub,mark_val,mark_val,Scale.term_add]
  simp only [Scale.fw,Scale.delta,Scale.term,pow_one]
  ring

theorem backwards (n l : ℕ) (e : Cut) (h : e.a+e.k < n) (q : e.l ≤ l) :
    includeP (forward (rev n l e)) = std.term n l * std.bw e := by
  rw [forwards,Scale.fw,Scale.bw,← mul_div_assoc,eq_div_iff (std.nt _ _)]
  have k : std.delta (rev n l e) = std.delta e := rfl
  rw [k,mul_right_comm,← Scale.term_add]
  simp only [rev,Nat.sub_add_cancel h.le,Nat.sub_add_cancel q]

theorem mapped {n l : ℕ} {E : Multiset Cut} (h : ∀ e ∈ E, e.a+e.k < n ∧ e.l ≤ l) :
    includeP (entries n l E) = std.cuts n l E := by
  induction E using Multiset.induction_on with
  | empty => simp [entries,Scale.cuts]
  | cons e E ih =>
    have i := h e (Multiset.mem_cons_self _ _)
    have j := ih (fun d hd => h d (Multiset.mem_cons_of_mem hd))
    unfold entries Scale.cuts at j ⊢
    rw [Multiset.map_cons,Multiset.sum_cons,map_add,map_add,forwards,backwards n l e i.1 i.2,j,
      Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons]
    ring

theorem equal {i j : ℕ} {L : Multiset ℕ} {E F : Multiset Cut}
    (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ m, countS G m = countS H m)
    (f : Frame G univ v i L E) (g : Frame H univ w j L F) (hi : 3 ≤ i) (hj : 3 ≤ j) :
    entries n L.card E = entries n L.card F := by
  have a := f.holds.2
  have b := g.holds.2
  rw [card_univ,Fintype.card_fin] at a b
  apply faithful
  rw [mapped a,mapped b]
  exact std.equality ht hu hs f g hi hj

end Grid
end LeafSplit
end

/- Table -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Grid

def stepAt (d r : ℕ) (e : Cut) : ℤ :=
  (if e.a = d ∧ e.l = r then 1 else 0) -
    (if e.a+(e.k+1) = d ∧ e.l+1 = r then 1 else 0)

def tally (n l d r : ℕ) (E : Multiset Cut) : ℤ :=
  (E.map fun e => stepAt d r e + stepAt d r (rev n l e)).sum

lemma mark_coeff (a l d r : ℕ) :
    ((mark a l).coeff d).coeff r = if a = d ∧ l = r then 1 else 0 := by
  rw [mark,coeff_C_mul,coeff_X_pow]
  by_cases ha : a = d
  · subst d
    simp [coeff_X_pow, eq_comm]
  · simp [ha, Ne.symm ha]

lemma forward_coeff (e : Cut) (d r : ℕ) :
    ((forward e).coeff d).coeff r = stepAt d r e := by
  simp only [forward,stepAt,coeff_sub,mark_coeff]

lemma tally_eq (n l d r : ℕ) (E : Multiset Cut) :
    ((entries n l E).coeff d).coeff r = tally n l d r E := by
  induction E using Multiset.induction_on with
  | empty => simp [entries,tally]
  | cons e E ih =>
    unfold entries tally at ih ⊢
    simp only [Multiset.map_cons,Multiset.sum_cons,coeff_add,forward_coeff,ih]

end Grid

/-- Signed counts at each order and leaf count for both sides of every gap. -/
theorem tables {i j : ℕ} {L : Multiset ℕ} {E F : Multiset Cut}
    (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ m, countS G m = countS H m)
    (f : Frame G univ v i L E) (g : Frame H univ w j L F) (hi : 3 ≤ i) (hj : 3 ≤ j)
    (d r : ℕ) : Grid.tally n L.card d r E = Grid.tally n L.card d r F := by
  rw [← Grid.tally_eq,← Grid.tally_eq,Grid.equal ht hu hs f g hi hj]

end LeafSplit
end

/- Prune -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Prune
open Lens
variable {S : Type} [CommRing S] (ν : ℕ → S) (t : S) (φ : S →+* R)


def base : ℕ → S := fun i => (1 - t*ν 0) + t*(t^i*ν i)
def sample (p : S[X]) := p.comp (C t * X)

lemma sampled (p : S[X]) : mom (base ν t) p =
    (1-t*ν 0)*p.eval 1 + t*mom ν (sample t p) := by
  induction p using Polynomial.induction_on' with
  | add p q h i =>
    rw [map_add,h,i,eval_add]
    unfold sample
    rw [add_comp,map_add]
    ring
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,mom_mul,mom_pow,eval_mul,eval_C,eval_pow,
      eval_X,one_pow,sample,mul_comp,C_comp,pow_comp,X_comp,mul_pow,
      ← map_pow,mom_mul,mom_mul,mom_pow,base]
    ring

lemma balanced : base ν t 0 = 1 := by simp [base]

lemma centered (p : S[X]) : mom (base ν t) (center (base ν t) p) = 0 := by
  rw [center,map_sub,mom_const,balanced,mul_one,sub_self]

def scales (p : S[X]) (d w : ℕ) (b : R[X]) :=
  ∃ (F : S[X]) (z : S), sample t p = C (t^d)*F ∧ F.map φ = b ∧
      t*p.eval 1 = t^(d+w)*z

def wire (p : S[X]) (d : ℕ) (b : R[X]) :=
  scales t φ p d 2 b ∧ mom (base ν t) p = 0

variable {t φ} {p q : S[X]} {d w j : ℕ} {a b : R[X]}

lemma scales.root : scales t φ X 1 0 X := by
  refine ⟨X,1,?_,map_X _,?_⟩ <;> simp [sample]

lemma scales.attach (ht : IsLeftRegular t) (ha : scales t φ p d w a) (hb : scales t φ q j 2 b) :
    scales t φ (p*q) (d+j) (w+1) (a*b) := by
  obtain ⟨F,f,r,i,u⟩ := ha
  obtain ⟨G,g,s,k,v⟩ := hb
  refine ⟨F*G,f*g,?_,?_,?_⟩
  · rw [sample,mul_comp]
    change sample t p * sample t q = _
    rw [r,s,pow_add,map_mul]
    ring
  · rw [Polynomial.map_mul,i,k]
  · have y : q.eval 1 = t^(j+1)*g := by
      apply ht
      dsimp only
      rw [v,show j+2=j+1+1 by omega,pow_succ',mul_assoc]
    rw [eval_mul,← mul_assoc,u,y,show d+j+(w+1)=d+w+(j+1) by omega,pow_add]
    ring

end Prune
end LeafSplit
end
