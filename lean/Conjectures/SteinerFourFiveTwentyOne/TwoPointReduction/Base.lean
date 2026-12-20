import Mathlib
noncomputable section
open Finset
namespace Reduction21
abbrev Pt := Fin 21
abbrev Block := Finset Pt
abbrev Family := Finset Block
def Good (a b : Pt) (n : ℕ) (T : Block) : Prop := T.card = n ∧ a ∉ T ∧ b ∉ T
def Design (D : Family) : Prop := (∀ B ∈ D, B.card = 5) ∧
  (∀ T : Block, T.card = 4 → ∃! B : Block, B ∈ D ∧ T ⊆ B)
def Packing (a b : Pt) (P : Family) : Prop :=
  (∀ B ∈ P, Good a b 5 B) ∧ (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3)
def Hole (a b : Pt) (P : Family) (T : Block) : Prop :=
  Good a b 4 T ∧ ∀ B ∈ P, ¬ T ⊆ B
def Color (a b : Pt) (P : Family) (c : Block → Bool) : Prop :=
  ∀ Q R, Hole a b P Q → Hole a b P R → (Q ∩ R).card = 3 → c Q ≠ c R
def degree (P : Family) (T : Block) : ℕ := (P.filter fun B => T ⊆ B).card
def TripleLaw (a b : Pt) (P : Family) (c : Block → Bool) : Prop :=
  ∀ T, Good a b 3 T →
    (degree P T = 8 ∧ ∀ Q, Hole a b P Q → ¬ T ⊆ Q) ∨
    (degree P T = 7 ∧ ∀ i : Bool, ∃! Q, Hole a b P Q ∧ T ⊆ Q ∧ c Q = i)
def PairLaw (a b : Pt) (P : Family) : Prop :=
  ∀ R, Good a b 2 R → ∃! T, Good a b 3 T ∧ R ⊆ T ∧ degree P T = 8
def kept (a b : Pt) (D : Family) := D.filter fun B => a ∉ B ∧ b ∉ B
def Built (a b : Pt) (P : Family) (c : Block → Bool) (B : Block) : Prop :=
  B ∈ P ∨ (∃ Q, Hole a b P Q ∧ B = insert (if c Q then a else b) Q) ∨
    (∃ T, Good a b 3 T ∧ degree P T = 8 ∧ B = insert a (insert b T))
end Reduction21
