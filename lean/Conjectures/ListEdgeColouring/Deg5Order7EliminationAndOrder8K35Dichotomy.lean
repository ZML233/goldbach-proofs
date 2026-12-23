import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Bridge
import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Structure

theorem Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let DegBound : SetE → ℕ → Prop := fun S k => ∀ v : V, (Star S v).card ≤ k
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Simple : SetE → Prop := fun S => ∀ e ∈ S, (Par S e).card = 1
    let ActV : SetE → Finset V := fun S => S.biUnion (fun e => (ends e).toFinset)
    let HasEdge : SetE → V → V → Prop := fun S u v => ∃ e ∈ S, ends e = s(u, v)
    let HasCompM3 : SetE → Prop := fun S =>
      ∃ f : Fin 6 ↪ V, (∀ i, f i ∈ ActV S) ∧
        ¬ HasEdge S (f 0) (f 1) ∧ ¬ HasEdge S (f 2) (f 3) ∧ ¬ HasEdge S (f 4) (f 5)
    let HasCompM4 : SetE → Prop := fun S =>
      ∃ f : Fin 8 ↪ V, (∀ i, f i ∈ ActV S) ∧
        ¬ HasEdge S (f 0) (f 1) ∧ ¬ HasEdge S (f 2) (f 3) ∧
        ¬ HasEdge S (f 4) (f 5) ∧ ¬ HasEdge S (f 6) (f 7)
    let HasCompleteK35Cut : SetE → Prop := fun S =>
      ∃ A ⊆ ActV S, A.card = 3 ∧ ∀ a ∈ A, ∀ b ∈ ActV S \ A, HasEdge S a b
    (Loop →
      (∀ (S : SetE),
        Simple S → DegBound S 5 →
        (∀ e ∈ S, ∀ u v, ends e = s(u, v) → 8 ≤ (Star S u).card + (Star S v).card) →
        ((ActV S).card = 7 → HasCompM3 S) ∧
        ((ActV S).card = 8 → HasCompM4 S ∨ HasCompleteK35Cut S)) ∧
      (∀ (S : SetE) (L : Lists),
        Simple S → DegBound S 5 → Exact S 6 L →
        (∀ e ∈ S, ∀ u v, ends e = s(u, v) → 8 ≤ (Star S u).card + (Star S v).card) →
        ((ActV S).card = 7 → Sol S L) ∧
        ((ActV S).card = 8 → Sol S L ∨ HasCompleteK35Cut S)))) := by
  classical
  dsimp only
  intro V E inst g hl
  constructor
  · intro S hs mx large
    exact D5.structural DegFiveSmall.structure7 DegFiveSmall.structure8 hl hs mx large
  · intro S L hs mx hL large
    obtain ⟨seven,eight⟩ := D5.structural (g:=g) (S:=S) DegFiveSmall.structure7 DegFiveSmall.structure8 hl hs mx large
    constructor
    · intro c7
      exact D5.paint7 D5.host hl hs L hL c7 (seven c7)
    · intro c8
      rcases eight c8 with ok|cut
      · exact Or.inl (D5.paint8 D5.host hl hs L hL c8 ok)
      · exact Or.inr cut
