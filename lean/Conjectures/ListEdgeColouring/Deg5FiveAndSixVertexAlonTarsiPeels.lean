import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.Patterns
import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT35
import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT43
import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels.AT44

open D5Peel D5PeelAT

theorem Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels : (by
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
    let HasEdge : SetE → V → V → Prop := fun S u v => ∃ e ∈ S, ends e = s(u, v)
    let K4Ear35Red : SetE → Prop := fun S =>
      ∃ f : Fin 5 ↪ V,
        HasEdge S (f 0) (f 1) ∧ HasEdge S (f 0) (f 2) ∧ HasEdge S (f 0) (f 3) ∧
        HasEdge S (f 1) (f 2) ∧ HasEdge S (f 1) (f 3) ∧ HasEdge S (f 2) (f 3) ∧
        HasEdge S (f 2) (f 4) ∧ HasEdge S (f 3) (f 4) ∧
        (Star S (f 0)).card ≤ 3 ∧ (Star S (f 1)).card ≤ 5 ∧
        (Star S (f 2)).card ≤ 5 ∧ (Star S (f 3)).card ≤ 5 ∧ (Star S (f 4)).card ≤ 5
    let K4Ear43Red : SetE → Prop := fun S =>
      ∃ f : Fin 5 ↪ V,
        HasEdge S (f 0) (f 1) ∧ HasEdge S (f 0) (f 2) ∧ HasEdge S (f 0) (f 3) ∧
        HasEdge S (f 1) (f 2) ∧ HasEdge S (f 1) (f 3) ∧ HasEdge S (f 2) (f 3) ∧
        HasEdge S (f 2) (f 4) ∧ HasEdge S (f 3) (f 4) ∧
        (Star S (f 0)).card ≤ 4 ∧ (Star S (f 1)).card ≤ 5 ∧
        (Star S (f 2)).card ≤ 5 ∧ (Star S (f 3)).card ≤ 5 ∧ (Star S (f 4)).card ≤ 3
    let TwoK4EdgeRed : SetE → Prop := fun S =>
      ∃ f : Fin 6 ↪ V,
        HasEdge S (f 0) (f 1) ∧ HasEdge S (f 0) (f 2) ∧ HasEdge S (f 0) (f 3) ∧
        HasEdge S (f 1) (f 2) ∧ HasEdge S (f 1) (f 3) ∧ HasEdge S (f 2) (f 3) ∧
        HasEdge S (f 0) (f 4) ∧ HasEdge S (f 0) (f 5) ∧ HasEdge S (f 1) (f 4) ∧
        HasEdge S (f 1) (f 5) ∧ HasEdge S (f 4) (f 5) ∧
        (Star S (f 0)).card ≤ 5 ∧ (Star S (f 1)).card ≤ 5 ∧
        (Star S (f 2)).card ≤ 4 ∧ (Star S (f 3)).card ≤ 5 ∧
        (Star S (f 4)).card ≤ 4 ∧ (Star S (f 5)).card ≤ 5
    (Loop → ∀ (S : SetE) (L : Lists),
      Simple S → DegBound S 5 → Exact S 6 L →
      (∀ T ⊆ S, T.card < S.card → Sol T L) →
      (K4Ear35Red S ∨ K4Ear43Red S ∨ TwoK4EdgeRed S) → Sol S L)) := by
  classical
  dsimp only
  intro V E inst g hl S L hs maximum hL minimal config
  rcases config with a|a|a
  · obtain ⟨f,h0,h1,h2,h3,h4,h5,h6,h7,c0,c1,c2,c3,c4⟩ := a
    apply D5Peel.peel (g:=g) (S:=S) (cap:=cap35) f (by decide) each5 _ _ margin35 (col35 D5PeelAT.cert35) L hL minimal
    · intro i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
    · intro i; fin_cases i <;> first | exact c0 | exact c1 | exact c2 | exact c3 | exact c4
  · obtain ⟨f,h0,h1,h2,h3,h4,h5,h6,h7,c0,c1,c2,c3,c4⟩ := a
    apply D5Peel.peel (g:=g) (S:=S) (cap:=cap43) f (by decide) each5 _ _ margin43 (col43 D5PeelAT.cert43) L hL minimal
    · intro i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
    · intro i; fin_cases i <;> first | exact c0 | exact c1 | exact c2 | exact c3 | exact c4
  · obtain ⟨f,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,c0,c1,c2,c3,c4,c5⟩ := a
    apply D5Peel.peel (g:=g) (S:=S) (cap:=cap44) f (by decide) each6 _ _ margin44 (col44 D5PeelAT.cert44) L hL minimal
    · intro i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10
    · intro i; fin_cases i <;> first | exact c0 | exact c1 | exact c2 | exact c3 | exact c4 | exact c5
