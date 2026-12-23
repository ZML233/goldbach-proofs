import Mathlib
import Conjectures.ListEdgeColouring.DegreeFiveLocalSumAndBipartitePeel
import Conjectures.ListEdgeColouring.DegreeFiveMadFourElimination
import Conjectures.ListEdgeColouring.Deg5Order6PfaffianAndNonbipartiteReduciblePeel

open Finset

theorem Conjectures.ListEdgeColouring.SimpleDegreeFiveNonpfaffianConditionalAssembly : (by
  classical
  let SetE (E : Type) : Type := Finset E
  let Lists (E : Type) : Type := E → Finset ℕ
  let Color (E : Type) : Type := E → ℕ
  let Loop (V E : Type) (ends : E → Sym2 V) : Prop := ∀ e, ¬ (ends e).IsDiag
  let Adj (V E : Type) (ends : E → Sym2 V) (e f : E) : Prop :=
    e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
  let Proper (V E : Type) (ends : E → Sym2 V) (S : SetE E) (c : Color E) : Prop :=
    ∀ e ∈ S, ∀ f ∈ S, Adj V E ends e f → c e ≠ c f
  let Fits (V E : Type) (ends : E → Sym2 V) (S : SetE E) (L : Lists E) (c : Color E) : Prop :=
    Proper V E ends S c ∧ ∀ e ∈ S, c e ∈ L e
  let Sol (V E : Type) (ends : E → Sym2 V) (S : SetE E) (L : Lists E) : Prop :=
    ∃ c, Fits V E ends S L c
  let Exact (E : Type) (S : SetE E) (k : ℕ) (L : Lists E) : Prop :=
    ∀ e ∈ S, (L e).card = k
  let Star (V E : Type) (ends : E → Sym2 V) (S : SetE E) (v : V) : SetE E :=
    S.filter (fun e => v ∈ ends e)
  let DegBound (V E : Type) (ends : E → Sym2 V) (S : SetE E) (k : ℕ) : Prop :=
    ∀ v : V, (Star V E ends S v).card ≤ k
  let Par (V E : Type) (ends : E → Sym2 V) (S : SetE E) (e : E) : SetE E :=
    S.filter (fun f => ends f = ends e)
  let Simple (V E : Type) (ends : E → Sym2 V) (S : SetE E) : Prop :=
    ∀ e ∈ S, (Par V E ends S e).card = 1
  let Full (V E : Type) (ends : E → Sym2 V) (S : SetE E) (k : ℕ) (e : E) : Prop :=
    (Par V E ends S e).card = 1 ∧ ∀ v ∈ ends e, (Star V E ends S v).card = k
  let Reg (V E : Type) (ends : E → Sym2 V) (S : SetE E) (k : ℕ) : Prop :=
    ∀ e ∈ S, Full V E ends S k e
  let ActV (V E : Type) (ends : E → Sym2 V) (S : SetE E) : Finset V :=
    S.biUnion (fun e => (ends e).toFinset)
  let Cut (V E : Type) (ends : E → Sym2 V) (S : SetE E) (W : Finset V) : SetE E :=
    S.filter (fun e => (∃ u ∈ W, u ∈ ends e) ∧ ∃ v, v ∉ W ∧ v ∈ ends e)
  let Conn (V E : Type) (ends : E → Sym2 V) (S : SetE E) : Prop :=
    S.Nonempty ∧ ∀ W ⊆ ActV V E ends S, W.Nonempty → W ≠ ActV V E ends S → (Cut V E ends S W).Nonempty
  let Bip (V E : Type) (ends : E → Sym2 V) (S : SetE E) : Prop :=
    ∃ p : V → Bool, ∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → p u ≠ p v
  let BKWRed (V E : Type) (ends : E → Sym2 V) (S : SetE E) : Prop :=
    ∃ F ⊆ S, F.Nonempty ∧ Bip V E ends F ∧
      ∀ e ∈ F, ∀ u v, ends e = s(u, v) →
        (Star V E ends S u).card + (Star V E ends (S \ F) v).card ≤ 6 ∧
        (Star V E ends S v).card + (Star V E ends (S \ F) u).card ≤ 6
  let IsPM (V E : Type) (ends : E → Sym2 V) (S M : SetE E) : Prop :=
    M ⊆ S ∧ (∀ e ∈ M, ∀ f ∈ M, ¬ Adj V E ends e f) ∧ ∀ v ∈ ActV V E ends S, ∃ e ∈ M, v ∈ ends e
  let OneFacts (V E : Type) [Fintype E] (ends : E → Sym2 V) (S : SetE E) (k : ℕ) :
      Finset (Finset (SetE E)) :=
    Finset.univ.filter (fun F : Finset (SetE E) =>
      F.card = k ∧ F.biUnion id = S ∧ (∀ M ∈ F, IsPM V E ends S M) ∧
      ∀ M ∈ F, ∀ N ∈ F, M ≠ N → Disjoint M N)
  let CrossPair (V E : Type) (ends : E → Sym2 V) {n : ℕ} (ord : Fin n ↪ V) (P : Finset E) : Prop :=
    ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
      ∃ e ∈ P, ∃ f ∈ P, ends e = s(ord a, ord c) ∧ ends f = s(ord b, ord d)
  let MatchSgn (V E : Type) (ends : E → Sym2 V) {n : ℕ} (ord : Fin n ↪ V) (M : SetE E) : ℤ :=
    (-1 : ℤ) ^ ((M.powersetCard 2).filter (CrossPair V E ends ord)).card
  let PfaffSum (V E : Type) [Fintype E] (ends : E → Sym2 V) {n : ℕ}
      (ord : Fin n ↪ V) (S : SetE E) (k : ℕ) : ℤ :=
    ∑ F ∈ OneFacts V E ends S k, ∏ M ∈ F, MatchSgn V E ends ord M
  let HasEdge (V E : Type) (ends : E → Sym2 V) (S : SetE E) (u v : V) : Prop :=
    ∃ e ∈ S, ends e = s(u, v)
  let K4Red (V E : Type) (ends : E → Sym2 V) (S : SetE E) : Prop :=
    ∃ a b c d : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      HasEdge V E ends S a b ∧ HasEdge V E ends S a c ∧ HasEdge V E ends S a d ∧
      HasEdge V E ends S b c ∧ HasEdge V E ends S b d ∧ HasEdge V E ends S c d ∧
      (Star V E ends S a).card ≤ 4 ∧ (Star V E ends S b).card ≤ 4 ∧
      (Star V E ends S c).card ≤ 5 ∧ (Star V E ends S d).card ≤ 5
  let DiamondRed (V E : Type) (ends : E → Sym2 V) (S : SetE E) : Prop :=
    ∃ a b c d : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      HasEdge V E ends S a b ∧ HasEdge V E ends S a c ∧ HasEdge V E ends S a d ∧
      HasEdge V E ends S b c ∧ HasEdge V E ends S b d ∧
      (((Star V E ends S a).card ≤ 4 ∧ (Star V E ends S b).card ≤ 5 ∧
        (Star V E ends S c).card ≤ 4 ∧ (Star V E ends S d).card ≤ 4) ∨
       ((Star V E ends S a).card ≤ 4 ∧ (Star V E ends S b).card ≤ 4 ∧
        (Star V E ends S c).card ≤ 4 ∧ (Star V E ends S d).card ≤ 5))
  let NonPfaffCore : Prop :=
    ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
      Loop V E ends → ∀ (S : SetE E) (L : Lists E),
        Simple V E ends S → DegBound V E ends S 5 → Exact E S 6 L →
        Conn V E ends S →
        (∃ v ∈ ActV V E ends S, (Star V E ends S v).card = 5) →
        7 ≤ (ActV V E ends S).card →
        (∃ e ∈ S, ∀ u v, ends e = s(u, v) →
          9 ≤ (Star V E ends S u).card + (Star V E ends S v).card) →
        (∀ e ∈ S, ∀ u v, ends e = s(u, v) →
          8 ≤ (Star V E ends S u).card + (Star V E ends S v).card) →
        4 * (ActV V E ends S).card + 2 ≤ 2 * S.card →
        ¬ BKWRed V E ends S →
        (∀ (n : ℕ) (ord : Fin n ↪ V),
          Reg V E ends S 5 → Even n → Finset.univ.map ord = ActV V E ends S →
          PfaffSum V E ends ord S 5 = 0) →
        ¬ K4Red V E ends S →
        ¬ DiamondRed V E ends S →
        Sol V E ends S L
  exact
    NonPfaffCore →
      ((∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
          Loop V E ends → ∀ (S : SetE E) (L : Lists E),
            Simple V E ends S → DegBound V E ends S 5 → Exact E S 6 L → Sol V E ends S L) ∧
       (∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
          Loop V E ends → ∀ (S : SetE E) (L : Lists E),
            Simple V E ends S → DegBound V E ends S 5 → Exact E S 6 L →
            Conn V E ends S →
            (∃ v ∈ ActV V E ends S, (Star V E ends S v).card = 5) →
            6 ≤ (ActV V E ends S).card →
            (∃ e ∈ S, ∀ u v, ends e = s(u, v) →
              9 ≤ (Star V E ends S u).card + (Star V E ends S v).card) →
            (∀ e ∈ S, ∀ u v, ends e = s(u, v) →
              8 ≤ (Star V E ends S u).card + (Star V E ends S v).card) →
            4 * (ActV V E ends S).card + 2 ≤ 2 * S.card →
            ¬ BKWRed V E ends S →
            Sol V E ends S L))) := by
  classical
  dsimp only
  intro core
  have all (V E : Type) [Fintype E] (g : E → Sym2 V)
      (hg : ∀ e, ¬ (g e).IsDiag) (S : Finset E) (L : E → Finset ℕ)
      (hs : ∀ e ∈ S, (S.filter fun f => g f = g e).card = 1)
      (hd : ∀ x : V, (S.filter fun e => x ∈ g e).card ≤ 5)
      (hl : ∀ e ∈ S, (L e).card = 6) :
      ∃ C : E → ℕ, (∀ e ∈ S, ∀ f ∈ S, (e ≠ f ∧ ∃ x, x ∈ g e ∧ x ∈ g f) → C e ≠ C f) ∧
        ∀ e ∈ S, C e ∈ L e := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_contra uncol
      have minS (T : Finset E) (ht : T ⊆ S) (hlt : T.card < S.card) :=
        ih T ⟨ht,fun h => hlt.not_ge (card_le_card h)⟩
          (fun e he => Nat.le_antisymm
            ((card_le_card (filter_subset_filter _ ht)).trans (hs e (ht he)).le)
            (card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩))
          (fun v => (card_le_card (filter_subset_filter _ ht)).trans (hd v))
          (fun e he => hl _ (ht he))
      obtain ⟨conn,peak,_,high,demand,irr⟩ :=
        Conjectures.ListEdgeColouring.DegreeFiveLocalSumAndBipartitePeel
          V E g hg S L hs hd hl uncol minS
      have density := (Conjectures.ListEdgeColouring.DegreeFiveMadFourElimination
        V E g hg).1 S hd peak demand irr
      obtain ⟨small,⟨pf,_,_⟩,local_step⟩ :=
        Conjectures.ListEdgeColouring.Deg5Order6PfaffianAndNonbipartiteReduciblePeel
          V E g hg S L hs hd hl
      apply uncol
      refine core V E g hg S L hs hd hl conn peak ?_ high demand density irr ?_ ?_ ?_
      · exact Nat.lt_of_not_ge (fun h => uncol (small h))
      · intro n o reg ev ho
        by_contra nz
        exact uncol (pf n o reg ev ho nz)
      · exact fun h => uncol (local_step minS (.inl h))
      · exact fun h => uncol (local_step minS (.inr h))
  refine ⟨all,?_⟩
  intro V E _ g hg S L hs hd hl _ _ _ _ _ _ _
  exact all V E g hg S L hs hd hl
