import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz32aShare : (by
  classical
  exact
    ∀ (Q : Finset ℕ) (F : Finset (Finset ℕ)) (d : ℕ), (∀ X ∈ F, X ⊆ Q) →
      (∑ D ∈ Q.powersetCard d, (F.filter (fun X => D ⊆ X)).card ^ 2) =
        ∑ X ∈ F, ∑ Y ∈ F, (X ∩ Y).card.choose d) := by
  classical
  intro Q F d hFQ
  calc
    ∑ D ∈ Q.powersetCard d, (F.filter (fun X => D ⊆ X)).card ^ 2
        = ∑ D ∈ Q.powersetCard d, ∑ X ∈ F, ∑ Y ∈ F,
            (if D ⊆ X then (1 : ℕ) else 0) * (if D ⊆ Y then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro D hD
          rw [pow_two]
          simp_rw [Finset.card_filter]
          rw [Finset.sum_mul_sum]
    _ = ∑ X ∈ F, ∑ Y ∈ F, ∑ D ∈ Q.powersetCard d,
            (if D ⊆ X then (1 : ℕ) else 0) * (if D ⊆ Y then 1 else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro X hX
          rw [Finset.sum_comm]
    _ = ∑ X ∈ F, ∑ Y ∈ F, (X ∩ Y).card.choose d := by
          apply Finset.sum_congr rfl
          intro X hX
          apply Finset.sum_congr rfl
          intro Y hY
          have hXYsubQ : X ∩ Y ⊆ Q := by
            intro z hz
            exact hFQ X hX (Finset.mem_inter.1 hz).1
          have hfilter : (Q.powersetCard d).filter (fun D => D ⊆ X ∧ D ⊆ Y) =
              (X ∩ Y).powersetCard d := by
            ext D
            simp only [Finset.mem_filter, Finset.mem_powersetCard]
            constructor
            · rintro ⟨⟨hDQ, hDcard⟩, hDX, hDY⟩
              exact ⟨fun z hz => Finset.mem_inter.2 ⟨hDX hz, hDY hz⟩, hDcard⟩
            · rintro ⟨hDsub, hDcard⟩
              refine ⟨⟨?_, hDcard⟩, ?_, ?_⟩
              · exact subset_trans hDsub hXYsubQ
              · intro z hz
                exact (Finset.mem_inter.1 (hDsub hz)).1
              · intro z hz
                exact (Finset.mem_inter.1 (hDsub hz)).2
          have hinner : ∑ D ∈ Q.powersetCard d,
                (if D ⊆ X then (1 : ℕ) else 0) * (if D ⊆ Y then 1 else 0)
              = ((Q.powersetCard d).filter (fun D => D ⊆ X ∧ D ⊆ Y)).card := by
            rw [Finset.card_filter]
            apply Finset.sum_congr rfl
            intro D hD
            by_cases h1 : D ⊆ X <;> by_cases h2 : D ⊆ Y <;> simp [h1, h2]
          rw [hinner, hfilter, Finset.card_powersetCard]
