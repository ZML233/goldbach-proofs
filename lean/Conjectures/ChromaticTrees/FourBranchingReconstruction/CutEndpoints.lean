import Conjectures.ChromaticTrees.FourBranchingReconstruction.Formula

noncomputable section
namespace FourCuts
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs FourBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z w : Fin n} {k l : ℕ}
variable {L M N P : Multiset ℕ}

open FourHub

variable {d e : Data}

/-- The central gap of a path is directed from the last two blocks. -/
def thirdStart (d : Data) := if d.star then 1+d.c.sum else 1+d.d.sum+d.h+d.c.sum
def thirdLeaves (d : Data) := if d.star then d.c.card else d.c.card+d.d.card

def across {α : Type} [Add α] (d : Data) (f : ℕ → ℕ → ℕ → α) : α :=
  f (1+d.a.sum) (1+d.a.sum+d.g) d.a.card +
  f (1+d.d.sum) (1+d.d.sum+d.h) d.d.card +
  f (thirdStart d) (thirdStart d+d.k) (thirdLeaves d)

def atom (z i : ℕ) (a : ℤ) := if z = i then a else 0

def entry1 (z i j : ℕ) := atom z i 1 - atom z j 1
def entry2 (z i j : ℕ) (l : ℤ) := atom z i l - atom z j (l+1)

def pair1 (m z i j _l : ℕ) := entry1 z i j + entry1 z (m-j) (m-i)
def pair2 (m b z i j l : ℕ) :=
  entry2 z i j l + entry2 z (m-j) (m-i) ((b:ℤ) - l)

def first (n : ℕ) (d : Data) (z : ℕ) := across d (pair1 (n+1) z)
def second (n : ℕ) (d : Data) (z : ℕ) := across d (pair2 (n+1) (arms d).card z)

def pktT (m i j _l : ℕ) : Uni := u^(m-j) - u^(m-i)
def pktJ (m i j l : ℕ) : Uni := l*u^(m-i) - (l+1:Uni)*u^(m-j)
def trunkT (n : ℕ) (d : Data) : Uni := across d (pktT (n+1))
def trunkJ (n : ℕ) (d : Data) : Uni := across d (pktJ (n+1))

def fits (n : ℕ) (d : Data) : Prop :=
  1+d.a.sum+d.g ≤ n ∧ 1+d.d.sum+d.h ≤ n ∧
  1 ≤ thirdStart d ∧ thirdStart d+d.k ≤ n

theorem bounds (a : Realizes G d) : fits n d := by
  have e := data_size a
  simp only [arms,Multiset.sum_add] at e
  unfold fits thirdStart
  split <;> omega

theorem across_eq {α : Type} [Add α] (h : fits n d)
    (f g : ℕ → ℕ → ℕ → α) (e : ∀ i j l, 1 ≤ i → i ≤ j → j ≤ n → f i j l = g i j l) :
    across d f = across d g := by
  obtain ⟨a,b,c,t⟩ := h
  unfold across
  rw [e _ _ _ (by omega) (by omega) a,e _ _ _ (by omega) (by omega) b,
    e _ _ _ c (by omega) t]

theorem outside (h : fits n d) (z : ℕ) (hz : ¬ (1 ≤ z ∧ z ≤ n)) :
    first n d z = 0 ∧ second n d z = 0 := by
  constructor
  · rw [first,across_eq h _ (fun _ _ _ => (0:ℤ))]
    · simp [across]
    intro i j l hi hj hn
    simp [pair1,entry1,atom,show z ≠ i by omega,show z ≠ j by omega,
      show z ≠ n+1-i by omega,show z ≠ n+1-j by omega]
  · rw [second,across_eq h _ (fun _ _ _ => (0:ℤ))]
    · simp [across]
    intro i j l hi hj hn
    simp [pair2,entry2,atom,show z ≠ i by omega,show z ≠ j by omega,
      show z ≠ n+1-i by omega,show z ≠ n+1-j by omega]

end FourCuts
end
