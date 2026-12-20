import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Hpz42mCross : (by
  classical
  exact
    ∀ (F A B : Finset ℕ) (s : ℕ → Finset ℕ) (b : ℕ → ℕ),
      let h := fun U : Finset ℕ =>
        (((F.filter (fun e => s e ⊆ U)).card : ℤ) - ∑ i ∈ U, (b i : ℤ))
      h (A ∪ B) + h (A ∩ B) = h A + h B +
        ((F.filter (fun e => s e ⊆ A ∪ B ∧ ¬ (s e ⊆ A) ∧ ¬ (s e ⊆ B))).card : ℤ)) := by
  classical
  intro F A B s b
  dsimp only
  set SA := F.filter (fun e => s e ⊆ A)
  set SB := F.filter (fun e => s e ⊆ B)
  set SU := F.filter (fun e => s e ⊆ A ∪ B)
  set SI := F.filter (fun e => s e ⊆ A ∩ B)
  set SC := F.filter (fun e => s e ⊆ A ∪ B ∧ ¬ (s e ⊆ A) ∧ ¬ (s e ⊆ B))
  have hSI : SI = SA ∩ SB := by
    ext e
    simp only [SI, SA, SB, Finset.mem_filter, Finset.mem_inter, Finset.subset_inter_iff]
    exact ⟨fun ⟨hF, hA, hB⟩ => ⟨⟨hF, hA⟩, ⟨hF, hB⟩⟩, fun ⟨⟨hF, hA⟩, ⟨_, hB⟩⟩ => ⟨hF, hA, hB⟩⟩
  have hSU : SU = (SA ∪ SB) ∪ SC := by
    ext e
    simp only [SU, SA, SB, SC, Finset.mem_filter, Finset.mem_union]
    constructor
    · intro ⟨heF, heU⟩
      by_cases hA : s e ⊆ A
      · left; left; exact ⟨heF, hA⟩
      · by_cases hB : s e ⊆ B
        · left; right; exact ⟨heF, hB⟩
        · right; exact ⟨heF, heU, hA, hB⟩
    · rintro ((⟨heF, hA⟩ | ⟨heF, hB⟩) | ⟨heF, heU, _, _⟩)
      · exact ⟨heF, Finset.Subset.trans hA Finset.subset_union_left⟩
      · exact ⟨heF, Finset.Subset.trans hB Finset.subset_union_right⟩
      · exact ⟨heF, heU⟩
  have hDisj : Disjoint (SA ∪ SB) SC := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [SA, SB, SC, Finset.mem_union, Finset.mem_filter] at he1 he2
    rcases he1 with ⟨_, hA⟩ | ⟨_, hB⟩
    · exact he2.2.2.1 hA
    · exact he2.2.2.2 hB
  have hcardU : SU.card = (SA ∪ SB).card + SC.card := by
    rw [hSU, Finset.card_union_of_disjoint hDisj]
  have hcardUI : (SA ∪ SB).card + (SA ∩ SB).card = SA.card + SB.card :=
    Finset.card_union_add_card_inter SA SB
  have hcard : (SU.card : ℤ) + (SI.card : ℤ) = (SA.card : ℤ) + (SB.card : ℤ) + (SC.card : ℤ) := by
    rw [hSI]
    omega
  have hsum : (∑ i ∈ A ∪ B, (b i : ℤ)) + (∑ i ∈ A ∩ B, (b i : ℤ)) =
      (∑ i ∈ A, (b i : ℤ)) + (∑ i ∈ B, (b i : ℤ)) :=
    Finset.sum_union_inter
  linarith
