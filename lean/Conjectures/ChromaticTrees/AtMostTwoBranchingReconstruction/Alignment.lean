import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Legs
import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction.Pasting

namespace TwigTree
open Finset SimpleGraph ForestSignature
noncomputable section
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D U : Finset (Fin n)} {x y z v w : Fin n} {k l : ℕ}

variable {P Q V : Finset (Fin m)} {u v' : Fin m} {L : Multiset ℕ}

theorem stick_fits (ht : G.IsTree) (hu : J.IsTree) (a : Stick G A x l)
    (b : Stick J P u l) : Fits G J A P x u := by
  induction l generalizing A P x u with
  | zero => exact (Nat.lt_irrefl 0 a.pos).elim
  | succ l ih =>
    cases a with
    | one =>
      cases b with
      | one => exact point _ _ _ _
      | step b _ => exact (Nat.lt_irrefl 0 b.pos).elim
    | step a e =>
      cases b with
      | one => exact (Nat.lt_irrefl 0 a.pos).elim
      | step b f => exact Fits.glue ht hu (point _ _ _ _) (ih a b) e f

theorem empty_spider (a : Spider G x A L) (h : L = 0) : A = {x} := by
  cases a with
  | one => rfl
  | add _ _ _ => simp at h

theorem spider_fits (ht : G.IsTree) (hu : J.IsTree) (a : Spider G x A L)
    (b : Spider J u P L) : Fits G J A P x u := by
  induction L using Multiset.induction_on generalizing A P with
  | empty => rw [empty_spider a rfl,empty_spider b rfl]; exact point _ _ _ _
  | cons l L ih =>
    obtain ⟨A,B,y,rfl,ap,ab,h⟩ := a.split ht
    obtain ⟨C,D,z,rfl,bp,bb,e⟩ := b.split hu
    exact Fits.glue ht hu (ih ap bp) (stick_fits ht hu ab bb) h e

theorem span_fits (ht : G.IsTree) (hu : J.IsTree)
    (h : Span G A x B y U k) (e : Span J P u Q v' V k)
    (ha : Fits G J A P x u) (hb : Fits G J B Q y v') :
    Fits G J U V x u := by
  induction k generalizing B Q y v' with
  | zero =>
    cases h with
    | direct h => cases e with
      | direct e => exact Fits.glue ht hu ha hb h e
  | succ k ih =>
    cases h with
    | step f h =>
      cases e with
      | step g e => exact ih h e (Fits.glue ht hu (point _ _ _ _) hb f g)

end
end TwigTree
