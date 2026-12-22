import Conjectures.ChromaticTrees.FourBranchingReconstruction.Degrees

noncomputable section
namespace FourHub
open Polynomial
open scoped Polynomial

open FourBoughs

variable {R : Type} [CommRing R]

/-- In a tree with e edges each contribution has p^e, as well as an
extra factor p when the chosen root is in the distinguished state. -/
structure PairSum (R : Type) where
  off : R
  onState : R
  ghost : R
  missed : R

def nodeSum (p v t : R) (a : ℕ) (L : Multiset ℕ) : PairSum R :=
  let q := v^(L.card+a-2) * cone p v t L false
  ⟨q,cone p v t L true,q,0⟩

def link (p t : R) (g : ℕ) (A B : PairSum R) : PairSum R :=
  let raw := (1+p*t^g)*B.off + p*(1-t^g)*B.onState
  ⟨A.off * raw, A.onState * ((1-t^g)*B.off + (p+t^g)*B.onState),
    A.ghost * ((1+p*t^g)*B.ghost),
    A.missed * raw + A.ghost * ((1+p*t^g)*B.missed + (1-t^g)*B.onState)⟩

def totalPair (p v t : R) (d : Data) : PairSum R :=
  let left := nodeSum p v t 1 d.a
  let right := nodeSum p v t 1 d.d
  if d.star then
    link p t d.h (link p t d.k (link p t d.g (nodeSum p v t 3 d.b) left)
      (nodeSum p v t 1 d.c)) right
  else link p t d.k (link p t d.g (nodeSum p v t 2 d.b) left)
       (link p t d.h (nodeSum p v t 2 d.c) right)

def restSum (p v t : R) (d : Data) :=
  (totalPair p v t d).missed + (totalPair p v t d).onState

def connected (v t : R) (d : Data) := restSum 0 v t d

def W (v t : R) (L : Multiset ℕ) := cone 0 v t L true

def Holds (p : R) (e : ℕ) (f : Bool → R) (A : PairSum R) :=
  f false = p^e * A.off ∧ f true = (p^e*p) * A.onState ∧
    A.off = A.ghost + p*A.missed

variable {p : R} {j k : ℕ} {f g : Bool → R} {P Q : PairSum R}

lemma node_holds (p v t : R) (a : ℕ) (L : Multiset ℕ) :
    Holds p 0 (center p v t a L) (nodeSum p v t a L) := by
  simp [Holds,center,nodeSum]

lemma Holds.add_edge (h : Holds p j f P) (l : Holds p k g Q) (t : R) (s : ℕ) :
    Holds p (j+k+1) (attach p t s f g) (link p t s P Q) := by
  rcases h with ⟨a,b,c⟩
  rcases l with ⟨x,y,z⟩
  simp only [Holds,attach,wire,ker,a,b,x,y,link,pow_add,pow_one]
  exact ⟨by ring,by ring,by rw [c,z]; ring⟩

lemma total_holds (p v t : R) (d : Data) :
    evalTree p v t d =
      p^3 * (totalPair p v t d).ghost + p^4 * restSum p v t d := by
  have goal {f : Bool → R} {P : PairSum R} (h : Holds p 3 f P) :
      sumEnds f = p^3 * P.ghost + p^4 * (P.missed+P.onState) := by
    unfold sumEnds
    rw [h.1,h.2.1,h.2.2]
    ring
  let J := node_holds p v t
  unfold restSum evalTree totalPair
  split
  · exact goal ((((J 3 d.b).add_edge (J 1 d.a) t d.g).add_edge (J 1 d.c) t d.k).add_edge
      (J 1 d.d) t d.h)
  · exact goal (((J 2 d.b).add_edge (J 1 d.a) t d.g).add_edge
      ((J 2 d.c).add_edge (J 1 d.d) t d.h) t d.k)

lemma ghost_val (p v t : R) (d : Data) :
    (totalPair p v t d).ghost =
      v^(weights d).sum * cone p v t (arms d) false *
      ((gaps d).map (fun g => 1+p*t^g)).prod := by
  rcases d with ⟨s,A,B,U,D,g,k,h⟩
  cases s <;>
    simp [totalPair,link,nodeSum,weights,arms,gaps,cone,pow_add] <;> ring

def pairMap {S : Type} [CommRing S] (m : R →+* S) (P : PairSum R) : PairSum S :=
  ⟨m P.off,m P.onState,m P.ghost,m P.missed⟩

variable {S : Type} [CommRing S]
variable (m : R →+* S)

lemma node_map (p v t : R) (a : ℕ) (L : Multiset ℕ) :
    pairMap m (nodeSum p v t a L) = nodeSum (m p) (m v) (m t) a L := by
  simp [pairMap,nodeSum,cone_map]

lemma link_map (p t : R) (g : ℕ) (A B : PairSum R) :
    pairMap m (link p t g A B) = link (m p) (m t) g (pairMap m A) (pairMap m B) := by
  simp [pairMap,link]

lemma rest_map (p v t : R) (d : Data) :
    m (restSum p v t d) = restSum (m p) (m v) (m t) d := by
  have e : pairMap m (totalPair p v t d) = totalPair (m p) (m v) (m t) d := by
    unfold totalPair
    split <;> simp only [link_map,node_map]
  rw [restSum, restSum, ← e,map_add]
  rfl

theorem Same.connected {d e : Data} (r : Same d e) [IsDomain R] (v t : R) :
    FourHub.connected v t d = FourHub.connected v t e := by
  have q : (1:R[X]) + X ≠ 0 := by
    intro a
    have b := congrArg (eval (0:R)) a
    simp at b
  have a := r.eqn X (C v) (C t) X_ne_zero q
  rw [total_holds,total_holds,ghost_val,ghost_val,r.degrees,r.lengths.1,r.lengths.2] at a
  have b := mul_left_cancel₀ (pow_ne_zero 4 (X_ne_zero (R:=R))) (add_left_cancel a)
  have y := congrArg (evalRingHom (0:R)) b
  rw [rest_map,rest_map] at y
  simpa [FourHub.connected] using y

end FourHub
