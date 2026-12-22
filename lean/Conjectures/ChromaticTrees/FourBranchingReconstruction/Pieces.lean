import Conjectures.ChromaticTrees.FourBranchingReconstruction.Transfer
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Layout

noncomputable section
namespace FourHub
open Finset SimpleGraph ForestSignature TwigTree Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R]

open FourBoughs
variable (p v t : R)

def center (a : ℕ) (L : Multiset ℕ) (i : Bool) : R :=
  (if i then p else v^(L.card+a-2)) * cone p v t L i

def wire (p t : R) (k : ℕ) (f : Bool → R) (i : Bool) : R :=
  ker p t k i false * f false + ker p t k i true * f true

def attach (p t : R) (k : ℕ) (f h : Bool → R) (i : Bool) : R :=
  f i * wire p t k h i

def sumEnds (f : Bool → R) : R := f false + f true

def pieces (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n)
    (a : ℕ) (c : R) (f : Bool → R) :=
  ∀ i, (pair p v t).root G A x i * pad v i ^ a = c * f i

theorem spider_pieces (ht : G.IsTree) {L : Multiset ℕ} (h : Spider G x A L)
    (a : ℕ) (pos : 2 ≤ L.card + a) :
    pieces p v t G A x a (twigCost p v L * v^2) (center p v t a L) := by
  intro i
  rw [root_spider p v t ht h]
  cases i
  · have e : v^L.card * v^a = v^2 * v^(L.card + a - 2) := by
      rw [← pow_add,← pow_add,Nat.add_sub_of_le pos]
    simp only [pad,center,Bool.false_eq_true,ite_false]
    calc
      _ = twigCost p v L * (v^L.card * v^a) * cone p v t L false := by ring
      _ = _ := by rw [e]; ring
  · simp [center,pad]
    ring

variable {p v t}
theorem pieces.more (ht : G.IsTree) {g a : ℕ} (hg : 0 < g) (h : Span G A x B y U (g-1))
    {c d : R} {f q : Bool → R}
    (hf : pieces p v t G A x (a+1) c f)
    (hq : pieces p v t G B y 1 d q) :
    pieces p v t G U x a (c * d * scale p v ^ (g-1)) (attach p t g f q) := by
  intro i
  have e := hf i
  rw [pow_succ] at e
  have h0 := hq false
  have h1 := hq true
  simp [pad] at h0 h1
  rw [root_through p v t ht h, Nat.sub_add_cancel hg]
  have aux : jump p v t g i ((pair p v t).root G B y) = pad v i * d * wire p t g q i := by
    unfold jump wire
    rw [mul_assoc (ker p t g i false), mul_comm v ((pair p v t).root G B y false),
      h0,h1]
    ring
  rw [aux,attach]
  calc
    _ = ((pair p v t).root G A x i * (pad v i ^ a * pad v i)) *
        (d * scale p v ^ (g-1) * wire p t g q i) := by ring
    _ = _ := by rw [e]; ring

theorem pieces.total {c : R} {f : Bool → R} (h : pieces p v t G univ x 0 c f) :
    (pair p v t).partition G = c * sumEnds f := by
  have a := h false
  have b := h true
  rw [Spin.partition_split _ _ x,sumEnds,mul_add]
  simpa using congrArg₂ (· + ·) a b

end FourHub
