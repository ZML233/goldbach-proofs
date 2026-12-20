import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

private lemma subset_sdiff_iff_disjoint (A L X : Finset ℕ) :
    A ⊆ L \ X ↔ A ⊆ L ∧ Disjoint A X := by
  constructor
  · intro h
    constructor
    · exact h.trans Finset.sdiff_subset
    · rw [Finset.disjoint_left]
      intro x hxA hxX
      exact (Finset.mem_sdiff.mp (h hxA)).2 hxX
  · rintro ⟨hAL, hAX⟩ x hxA
    exact Finset.mem_sdiff.mpr
      ⟨hAL hxA, Finset.disjoint_left.mp hAX hxA⟩

theorem Conjectures.Goldbach.Hpz31aBridge : (by
  classical
  exact
    ∀ (L R X Y : Finset ℕ) (E : Finset (ℕ × ℕ)) (k l : ℕ),
      X ⊆ L → Y ⊆ R →
      let N := fun (L R : Finset ℕ) (E : Finset (ℕ × ℕ)) (i j : ℕ) =>
        (((L.powersetCard i) ×ˢ (R.powersetCard j)).filter
          (fun z => Disjoint E (z.1 ×ˢ z.2))).card
      N L R (E ∪ (X ×ˢ Y)) k l + N (L \ X) (R \ Y) E k l =
        N (L \ X) R E k l + N L (R \ Y) E k l) := by
  classical
  intro L R X Y E k l hXL hYR
  dsimp only
  let P : Finset (Finset ℕ × Finset ℕ) :=
    (L.powersetCard k) ×ˢ (R.powersetCard l)
  let B : Finset (Finset ℕ × Finset ℕ) :=
    P.filter (fun z => Disjoint E (z.1 ×ˢ z.2))
  let Lgood : Finset (Finset ℕ × Finset ℕ) :=
    B.filter (fun z => Disjoint z.1 X)
  let Rgood : Finset (Finset ℕ × Finset ℕ) :=
    B.filter (fun z => Disjoint z.2 Y)
  have hLeft :
      (((L \ X).powersetCard k) ×ˢ (R.powersetCard l)).filter
        (fun z => Disjoint E (z.1 ×ˢ z.2)) = Lgood := by
    ext z
    simp [Lgood, B, P, subset_sdiff_iff_disjoint, and_assoc]
    tauto
  have hRight :
      ((L.powersetCard k) ×ˢ ((R \ Y).powersetCard l)).filter
        (fun z => Disjoint E (z.1 ×ˢ z.2)) = Rgood := by
    ext z
    simp [Rgood, B, P, subset_sdiff_iff_disjoint, and_assoc]
    tauto
  have hBoth :
      (((L \ X).powersetCard k) ×ˢ ((R \ Y).powersetCard l)).filter
        (fun z => Disjoint E (z.1 ×ˢ z.2)) = Lgood ∩ Rgood := by
    ext z
    simp [Lgood, Rgood, B, P, subset_sdiff_iff_disjoint, and_assoc]
    tauto
  have hUnion :
      ((L.powersetCard k) ×ˢ (R.powersetCard l)).filter
        (fun z => Disjoint (E ∪ (X ×ˢ Y)) (z.1 ×ˢ z.2)) =
          Lgood ∪ Rgood := by
    ext z
    simp [Lgood, Rgood, B, P, subset_sdiff_iff_disjoint,
      Finset.disjoint_union_left, Finset.disjoint_product, disjoint_comm, and_assoc]
    tauto
  rw [hUnion, hBoth, hLeft, hRight]
  exact Finset.card_union_add_card_inter Lgood Rgood
