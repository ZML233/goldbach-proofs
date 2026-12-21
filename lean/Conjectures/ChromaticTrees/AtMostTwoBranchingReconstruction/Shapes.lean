import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Join

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}

/-- A path on k vertices rooted at its first vertex. -/
inductive Stick (G : SimpleGraph (Fin n)) : Finset (Fin n) → Fin n → ℕ → Prop
  | one (x : Fin n) : Stick G {x} x 1
  | step {B : Finset (Fin n)} {x y : Fin n} {k : ℕ} (b : Stick G B y k) (h : Join G {x} B x y) :
      Stick G ({x} ∪ B) x (k+1)

/-- A spider with distinguished hub and a multiset of leg lengths. -/
inductive Spider (G : SimpleGraph (Fin n)) (x : Fin n) :
    Finset (Fin n) → Multiset ℕ → Prop
  | one : Spider G x {x} 0
  | add {A B : Finset (Fin n)} {y : Fin n} {L : Multiset ℕ} {l : ℕ} (a : Spider G x A L) (b : Stick G B y l) (h : Join G A B x y) :
      Spider G x (A ∪ B) (l ::ₘ L)

/-- Two rooted pieces joined by a path with k additional internal vertices. -/
inductive Span (G : SimpleGraph (Fin n)) :
    Finset (Fin n) → Fin n → Finset (Fin n) → Fin n → Finset (Fin n) → ℕ → Prop
  | direct {A : Finset (Fin n)} {x : Fin n} {B : Finset (Fin n)} {y : Fin n} (h : Join G A B x y) : Span G A x B y (A ∪ B) 0
  | step {A : Finset (Fin n)} {x : Fin n} {B : Finset (Fin n)} {y : Fin n} {U : Finset (Fin n)} {z : Fin n} {k : ℕ} (h : Join G {z} B z y) (s : Span G A x ({z} ∪ B) z U k) :
      Span G A x B y U (k+1)

variable {L R : Multiset ℕ}
theorem Stick.pos (a : Stick G A x l) : 0 < l := by cases a <;> omega

theorem Stick.size (a : Stick G A x l) : A.card = l := by
  induction a with
  | one => simp
  | step _ h ih => rw [card_union_of_disjoint h.dj,card_singleton,ih,add_comm]

theorem Spider.pos (a : Spider G x A L) : ∀ i ∈ L, 0 < i := by
  induction a with
  | one => simp
  | add _ b _ ih =>
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl|h
    · exact b.pos
    exact ih _ h

theorem Spider.tree (a : Spider G x A L) (ht : G.IsTree) : full G A := by
  cases a with
  | one => exact single G _
  | add _ _ h => exact (h.edges ht).2

theorem Spider.root (a : Spider G x A L) : x ∈ A := by
  cases a with
  | one => simp
  | add _ _ h => exact mem_union_left _ h.fst

theorem Span.prepend (ht : G.IsTree) (h : Join G {v} A v x) (s : Span G ({v} ∪ A) v B y U k) :
    Span G A x B y U (k+1) := by
  induction k generalizing B y with
  | zero =>
    cases s with
    | direct e =>
      have hd : Disjoint {v} B := e.dj.mono_left subset_union_left
      have hb : Join G {v} B v y := ⟨h.left,e.right,hd,h.fst,e.snd,e.edge⟩
      have ha : Join G A ({v} ∪ B) x v := ⟨h.right,(hb.edges ht).2,Finset.disjoint_union_right.mpr
        ⟨h.dj.symm,e.dj.mono_left subset_union_right⟩,h.snd,mem_union_left _ h.fst,h.edge.symm⟩
      rw [union_comm {v} A,union_assoc]
      exact .step hb (.direct ha)
  | succ k ih =>
    cases s with
    | step e p => exact .step e (ih p)

theorem Span.flip (s : Span G A x B y U k) : G.IsTree → Span G B y A x U k := by
  intro ht
  induction s with
  | direct h => rw [union_comm];exact .direct h.flip
  | step h _ ih => exact Span.prepend ht h ih

end
end TwigTree
