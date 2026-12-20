import Mathlib
import Conjectures.ListEdgeColouring.DegreeFiveLocalSumAndBipartitePeel
import Conjectures.ListEdgeColouring.DegreeFiveMadFourElimination

set_option maxHeartbeats 3500000 in
theorem Conjectures.ListEdgeColouring.SimpleDegreeFiveVerticalAssembly : (by
  classical
  exact
    (∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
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
    let Cut : SetE → Finset V → SetE := fun S W => S.filter (fun e => (∃ u ∈ W, u ∈ ends e) ∧ ∃ v, v ∉ W ∧ v ∈ ends e)
    let Conn : SetE → Prop := fun S => S.Nonempty ∧ ∀ W ⊆ ActV S, W.Nonempty → W ≠ ActV S → (Cut S W).Nonempty
    let Bip : SetE → Prop := fun S => ∃ p : V → Bool, ∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → p u ≠ p v
    let BKWRed : SetE → Prop := fun S =>
      ∃ F ⊆ S, F.Nonempty ∧ Bip F ∧
        ∀ e ∈ F, ∀ u v, ends e = s(u, v) →
          (Star S u).card + (Star (S \ F) v).card ≤ 6 ∧
          (Star S v).card + (Star (S \ F) u).card ≤ 6
    (Loop → ∀ (S : SetE) (L : Lists),
      Simple S → DegBound S 5 → Exact S 6 L →
      Conn S →
      (∃ v ∈ ActV S, (Star S v).card = 5) →
      6 ≤ (ActV S).card →
      (∃ e ∈ S, ∀ u v, ends e = s(u, v) → 9 ≤ (Star S u).card + (Star S v).card) →
      (∀ e ∈ S, ∀ u v, ends e = s(u, v) → 8 ≤ (Star S u).card + (Star S v).card) →
      4 * (ActV S).card + 2 ≤ 2 * S.card →
      ¬ BKWRed S →
      Sol S L)) →
    (∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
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
    (Loop → ∀ (S : SetE) (L : Lists), Simple S → DegBound S 5 → Exact S 6 L → Sol S L))) := by
  classical
  intro core V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Exact Star DegBound Par Simple
  intro loop S L simple deg size
  by_contra bad
  let failures := S.powerset.filter (fun T => ¬ Sol T L)
  have hn : failures.Nonempty :=
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), bad⟩⟩
  obtain ⟨T, ht, least⟩ := Finset.exists_min_image failures Finset.card hn
  obtain ⟨inPow, noColor⟩ := Finset.mem_filter.mp ht
  have sub : T ⊆ S := Finset.mem_powerset.mp inPow
  have small : ∀ U ⊆ T, U.card < T.card → Sol U L := by
    intro U hU lt
    by_contra hu
    exact (Nat.not_le.mpr lt) (least U (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hU.trans sub), hu⟩))
  have simpleT : Simple T := by
    intro e he
    apply le_antisymm
    · exact (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans
        (simple e (sub he)).le
    · exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
  have degT : DegBound T 5 := fun v =>
    (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (deg v)
  have sizeT : Exact T 6 L := fun e he => size e (sub he)
  obtain ⟨conn, high, order, edge, localSum, irreducible⟩ :=
    Conjectures.ListEdgeColouring.DegreeFiveLocalSumAndBipartitePeel V E ends loop T L simpleT degT sizeT noColor small
  have count := (Conjectures.ListEdgeColouring.DegreeFiveMadFourElimination V E ends loop).1 T degT high localSum irreducible
  exact noColor (core V E ends loop T L simpleT degT sizeT conn high order edge
    localSum count irreducible)

