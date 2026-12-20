import Mathlib
import ResearchSupport.Defs

private theorem audit_exposure_complement (S B C : Finset ℤ) (k : ℕ) (hk : k ≤ S.card) :
    ((S.powersetCard k).filter (fun D => Disjoint ((S \ D) ∪ B) C)).card =
      if Disjoint B C then (S \ C).card.choose (S.card-k) else 0 := by
  classical
  by_cases hBC : Disjoint B C
  · rw [if_pos hBC, ← Finset.card_powersetCard]
    apply Finset.card_bij (fun D _ => S \ D)
    · intro D hD
      obtain ⟨hD,hd⟩ := Finset.mem_filter.mp hD
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hD
      apply Finset.mem_powersetCard.mpr
      constructor
      · intro x hx
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, ?_⟩
        intro hxC
        exact Finset.disjoint_left.mp hd (Finset.mem_union_left _ hx) hxC
      · rw [Finset.card_sdiff_of_subset hsub,hcard]
    · intro D hD E hE heq
      have hDsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD).1).1
      have hEsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).1
      ext x
      by_cases hx : x ∈ S
      · have hh := congrArg (fun F : Finset ℤ => x ∈ F) heq
        simp only [Finset.mem_sdiff, hx, true_and] at hh
        tauto
      · exact iff_of_false (fun hd => hx (hDsub hd)) (fun he => hx (hEsub he))
    · intro X hX
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hX
      have hXS : X ⊆ S := fun x hx => (Finset.mem_sdiff.mp (hsub hx)).1
      have hcompl : S \ (S \ X) = X := by
        ext x
        simp only [Finset.mem_sdiff, not_and, not_not]
        constructor
        · rintro ⟨hs, h⟩
          exact h hs
        · intro hx
          exact ⟨hXS hx, fun _ => hx⟩
      refine ⟨S \ X, Finset.mem_filter.mpr ⟨?_, ?_⟩, hcompl⟩
      · apply Finset.mem_powersetCard.mpr
        refine ⟨Finset.sdiff_subset, ?_⟩
        rw [Finset.card_sdiff_of_subset hXS, hcard]
        omega
      · rw [hcompl, Finset.disjoint_union_left]
        refine ⟨?_, hBC⟩
        rw [Finset.disjoint_left]
        intro x hx
        exact (Finset.mem_sdiff.mp (hsub hx)).2
  · rw [if_neg hBC]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro D hD
    exact hBC ((Finset.disjoint_union_left.mp (Finset.mem_filter.mp hD).2).2)



private theorem tupleEntropyExposureDouble {α β : Type*} (U : Finset α) (T : Finset β)
    (R : α → β → Prop) [DecidableRel R] (w : β → ℕ) :
    (∑ D ∈ U, ∑ t ∈ T.filter (fun t => R D t), w t) =
      ∑ t ∈ T, w t * (U.filter (fun D => R D t)).card := by
  calc
    (∑ D ∈ U, ∑ t ∈ T.filter (fun t => R D t), w t) =
        ∑ D ∈ U, ∑ t ∈ T, if R D t then w t else 0 := by
      simp_rw [Finset.sum_filter]
    _ = ∑ t ∈ T, ∑ D ∈ U, if R D t then w t else 0 := Finset.sum_comm
    _ = ∑ t ∈ T, w t * (U.filter (fun D => R D t)).card := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D _
      by_cases h : R D t <;> simp [h]

private theorem tupleEntropyExposureFilter {β : Type*} (T : Finset β)
    (good : β → Prop) [DecidablePred good] (w n : β → ℕ) :
    (∑ t ∈ T, w t * (if good t then n t else 0)) =
      ∑ t ∈ T.filter good, w t * n t := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : good t <;> simp [h]


theorem Conjectures.Goldbach.Hpz40sExposure : by
  classical
  exact
    ∀ (T : Finset ℕ) (S B : Finset ℤ) (A : ℕ → Finset ℤ) (w : ℕ → ℕ) (k : ℕ),
      k ≤ S.card →
      (∑ D ∈ S.powersetCard k, ∑ t ∈ T.filter (fun t => Disjoint ((S \ D) ∪ B) (A t)), w t) =
        ∑ t ∈ T.filter (fun t => Disjoint B (A t)), w t * (S \ A t).card.choose (S.card-k) := by
  classical
  intro T S B A w k hk
  rw [tupleEntropyExposureDouble (S.powersetCard k) T (fun D t => Disjoint ((S \ D) ∪ B) (A t)) w]
  calc
    _ = ∑ t ∈ T, w t * (if Disjoint B (A t) then (S \ A t).card.choose (S.card-k) else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [audit_exposure_complement S B (A t) k hk]
    _ = _ := tupleEntropyExposureFilter T (fun t => Disjoint B (A t)) w (fun t => (S \ A t).card.choose (S.card-k))
