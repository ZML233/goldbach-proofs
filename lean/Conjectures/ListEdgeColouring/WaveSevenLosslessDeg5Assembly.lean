import Mathlib
import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy
import Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels
import Conjectures.ListEdgeColouring.Deg5Order6PfaffianAndNonbipartiteReduciblePeel
import Conjectures.ListEdgeColouring.DegreeFiveLocalSumAndBipartitePeel
import Conjectures.ListEdgeColouring.DegreeFiveMadFourElimination

/- The five verified reductions are applied to the same smallest counterexample. -/
theorem Conjectures.ListEdgeColouring.WaveSevenLosslessDeg5Assembly : (by
  classical
  let Sol {V E : Type} (ends : E → Sym2 V) (S : Finset E) (L : E → Finset ℕ) : Prop :=
    ∃ c : E → ℕ, (∀ e ∈ S, ∀ f ∈ S, (e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f) ∧
      ∀ e ∈ S, c e ∈ L e
  let St {V E : Type} (ends : E → Sym2 V) (S : Finset E) (v : V) : Finset E :=
    S.filter (fun e => v ∈ ends e)
  let AV {V E : Type} (ends : E → Sym2 V) (S : Finset E) : Finset V :=
    S.biUnion (fun e => (ends e).toFinset)
  let HE {V E : Type} (ends : E → Sym2 V) (S : Finset E) (u v : V) : Prop :=
    ∃ e ∈ S, ends e = s(u, v)
  let K4E {V E : Type} (ends : E → Sym2 V) (S : Finset E) (f : Fin 5 ↪ V) (P : Prop) : Prop :=
    HE ends S (f 0) (f 1) ∧ HE ends S (f 0) (f 2) ∧ HE ends S (f 0) (f 3) ∧
    HE ends S (f 1) (f 2) ∧ HE ends S (f 1) (f 3) ∧ HE ends S (f 2) (f 3) ∧
    HE ends S (f 2) (f 4) ∧ HE ends S (f 3) (f 4) ∧ P
  let CoreBkw (ordMin : ℕ)
      (tail : ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), Finset E → (E → Finset ℕ) → Prop) : Prop :=
    ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
      let Cut : Finset E → Finset V → Finset E := fun S W => S.filter (fun e => (∃ u ∈ W, u ∈ ends e) ∧ ∃ v, v ∉ W ∧ v ∈ ends e)
      let Bip : Finset E → Prop := fun S => ∃ p : V → Bool, ∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → p u ≠ p v
      (∀ e, ¬ (ends e).IsDiag) → ∀ (S : Finset E) (L : E → Finset ℕ),
        (∀ e ∈ S, (S.filter (fun f => ends f = ends e)).card = 1) →
        (∀ v : V, (St ends S v).card ≤ 5) → (∀ e ∈ S, (L e).card = 6) →
        (S.Nonempty ∧ ∀ W ⊆ AV ends S, W.Nonempty → W ≠ AV ends S → (Cut S W).Nonempty) →
        (∃ v ∈ AV ends S, (St ends S v).card = 5) →
        ordMin ≤ (AV ends S).card →
        (∃ e ∈ S, ∀ u v, ends e = s(u, v) → 9 ≤ (St ends S u).card + (St ends S v).card) →
        (∀ e ∈ S, ∀ u v, ends e = s(u, v) → 8 ≤ (St ends S u).card + (St ends S v).card) →
        4 * (AV ends S).card + 2 ≤ 2 * S.card →
        ¬ (∃ F ⊆ S, F.Nonempty ∧ Bip F ∧
            ∀ e ∈ F, ∀ u v, ends e = s(u, v) →
              (St ends S u).card + (St ends (S \ F) v).card ≤ 6 ∧
              (St ends S v).card + (St ends (S \ F) u).card ≤ 6) →
        tail V E ends S L
  let NonPfaffTail
      (tail : ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), Finset E → (E → Finset ℕ) → Prop) :
      ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), Finset E → (E → Finset ℕ) → Prop :=
    fun V E _ ends S L =>
      let IsPM : Finset E → Prop := fun M =>
        M ⊆ S ∧ (∀ e ∈ M, ∀ f ∈ M, ¬ (e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f)) ∧
        ∀ v ∈ AV ends S, ∃ e ∈ M, v ∈ ends e
      let OneFacts : Finset (Finset (Finset E)) :=
        Finset.univ.filter (fun F : Finset (Finset E) =>
          F.card = 5 ∧ F.biUnion id = S ∧ (∀ M ∈ F, IsPM M) ∧
          ∀ M ∈ F, ∀ N ∈ F, M ≠ N → Disjoint M N)
      let CrossPair {n : ℕ} (ord : Fin n ↪ V) (P : Finset E) : Prop :=
        ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
          ∃ e ∈ P, ∃ f ∈ P, ends e = s(ord a, ord c) ∧ ends f = s(ord b, ord d)
      (∀ (n : ℕ) (ord : Fin n ↪ V),
        (∀ e ∈ S, (S.filter (fun f => ends f = ends e)).card = 1 ∧ ∀ v ∈ ends e, (St ends S v).card = 5) →
        Even n → Finset.univ.map ord = AV ends S →
        (∑ F ∈ OneFacts, ∏ M ∈ F, (-1 : ℤ) ^ ((M.powersetCard 2).filter (CrossPair ord)).card) = 0) →
      ¬ (∃ a b c d : V,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        HE ends S a b ∧ HE ends S a c ∧ HE ends S a d ∧
        HE ends S b c ∧ HE ends S b d ∧ HE ends S c d ∧
        (St ends S a).card ≤ 4 ∧ (St ends S b).card ≤ 4 ∧
        (St ends S c).card ≤ 5 ∧ (St ends S d).card ≤ 5) →
      ¬ (∃ a b c d : V,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        HE ends S a b ∧ HE ends S a c ∧ HE ends S a d ∧
        HE ends S b c ∧ HE ends S b d ∧
        (((St ends S a).card ≤ 4 ∧ (St ends S b).card ≤ 5 ∧
          (St ends S c).card ≤ 4 ∧ (St ends S d).card ≤ 4) ∨
         ((St ends S a).card ≤ 4 ∧ (St ends S b).card ≤ 4 ∧
          (St ends S c).card ≤ 4 ∧ (St ends S d).card ≤ 5))) →
      tail V E ends S L
  exact
    CoreBkw 8 (NonPfaffTail (fun V E _ ends S L =>
      ((AV ends S).card = 8 → ∃ A ⊆ AV ends S, A.card = 3 ∧
        ∀ a ∈ A, ∀ b ∈ AV ends S \ A, HE ends S a b) →
      ¬ (∃ f : Fin 5 ↪ V, K4E ends S f
        ((St ends S (f 0)).card ≤ 3 ∧ (St ends S (f 1)).card ≤ 5 ∧
         (St ends S (f 2)).card ≤ 5 ∧ (St ends S (f 3)).card ≤ 5 ∧ (St ends S (f 4)).card ≤ 5)) →
      ¬ (∃ f : Fin 5 ↪ V, K4E ends S f
        ((St ends S (f 0)).card ≤ 4 ∧ (St ends S (f 1)).card ≤ 5 ∧
         (St ends S (f 2)).card ≤ 5 ∧ (St ends S (f 3)).card ≤ 5 ∧ (St ends S (f 4)).card ≤ 3)) →
      ¬ (∃ f : Fin 6 ↪ V,
        HE ends S (f 0) (f 1) ∧ HE ends S (f 0) (f 2) ∧ HE ends S (f 0) (f 3) ∧
        HE ends S (f 1) (f 2) ∧ HE ends S (f 1) (f 3) ∧ HE ends S (f 2) (f 3) ∧
        HE ends S (f 0) (f 4) ∧ HE ends S (f 0) (f 5) ∧ HE ends S (f 1) (f 4) ∧
        HE ends S (f 1) (f 5) ∧ HE ends S (f 4) (f 5) ∧
        (St ends S (f 0)).card ≤ 5 ∧ (St ends S (f 1)).card ≤ 5 ∧
        (St ends S (f 2)).card ≤ 4 ∧ (St ends S (f 3)).card ≤ 5 ∧
        (St ends S (f 4)).card ≤ 4 ∧ (St ends S (f 5)).card ≤ 5) →
      Sol ends S L)) →
    (CoreBkw 7 (NonPfaffTail (fun _ _ _ ends S L => Sol ends S L)) ∧
     (∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
      (∀ e, ¬ (ends e).IsDiag) → ∀ (S : Finset E) (L : E → Finset ℕ),
        (∀ e ∈ S, (S.filter (fun f => ends f = ends e)).card = 1) →
        (∀ v : V, (St ends S v).card ≤ 5) → (∀ e ∈ S, (L e).card = 6) →
        Sol ends S L) ∧
     CoreBkw 6 (fun _ _ _ ends S L => Sol ends S L))) := by
  classical
  have d0 := Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy
  have d1 := Conjectures.ListEdgeColouring.Deg5FiveAndSixVertexAlonTarsiPeels
  have d2 := Conjectures.ListEdgeColouring.Deg5Order6PfaffianAndNonbipartiteReduciblePeel
  have d3 := Conjectures.ListEdgeColouring.DegreeFiveLocalSumAndBipartitePeel
  have d4 := Conjectures.ListEdgeColouring.DegreeFiveMadFourElimination
  intro Sol St AV HE K4E CoreBkw NonPfaffTail core
  have solve : ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
      (∀ e, ¬ (ends e).IsDiag) → ∀ (S : Finset E) (L : E → Finset ℕ),
      (∀ e ∈ S, (S.filter (fun f => ends f = ends e)).card = 1) →
      (∀ v : V, (St ends S v).card ≤ 5) → (∀ e ∈ S, (L e).card = 6) →
      Sol ends S L := by
    intro V E _ ends loop S L
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro simple deg exactL
      by_contra bad
      have small : ∀ T ⊆ S, T.card < S.card → Sol ends T L := by
        intro T sub lt
        apply ih T (Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun eq => lt.ne (congrArg Finset.card eq)⟩)
        · intro e he
          apply le_antisymm
          · exact (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (simple e (sub he)).le
          · exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he,rfl⟩⟩
        · intro v
          exact (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (deg v)
        · exact fun e he => exactL e (sub he)
      obtain ⟨conn,full,_,high,lo,nb⟩ := d3 V E ends loop S L simple deg exactL bad small
      have dense := (d4 V E ends loop).1 S deg full lo nb
      obtain ⟨six,⟨pf,_,_⟩,four⟩ := d2 V E ends loop S L simple deg exactL
      obtain ⟨seven,eight⟩ := (d0 V E ends loop).2 S L simple deg exactL lo
      have peels := d1 V E ends loop S L simple deg exactL small
      have large : 8 ≤ (AV ends S).card := by
        have a : ¬ (AV ends S).card ≤ 6 := fun e => bad (six e)
        have b : (AV ends S).card ≠ 7 := fun e => bad (seven e)
        omega
      apply bad
      apply core V E ends loop S L simple deg exactL conn full large high lo dense nb
      · intro n ord reg even cover
        exact of_not_not (fun nz => bad (pf n ord reg even cover nz))
      · exact fun red => bad (four small (.inl red))
      · exact fun red => bad (four small (.inr red))
      · exact fun h => (eight h).resolve_left bad
      · exact fun red => bad (peels (.inl red))
      · exact fun red => bad (peels (.inr (.inl red)))
      · exact fun red => bad (peels (.inr (.inr red)))
  refine ⟨?_,solve,?_⟩
  · intro V E _ ends Cut Bip loop S L simple deg exactL _ _ _ _ _ _ _ _ _ _
    exact solve V E ends loop S L simple deg exactL
  · intro V E _ ends Cut Bip loop S L simple deg exactL _ _ _ _ _ _ _
    exact solve V E ends loop S L simple deg exactL
