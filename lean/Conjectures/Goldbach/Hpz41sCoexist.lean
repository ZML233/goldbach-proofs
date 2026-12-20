import Mathlib
import ResearchSupport.Defs

private theorem audit_coexist_fiber (H U V : Finset ℕ) (k : ℕ) :
    ((H.powersetCard k).filter (fun S => U ⊆ S ∧ Disjoint V S)).card =
      if U ⊆ H ∧ U.card ≤ k ∧ Disjoint U V then (H \ (U ∪ V)).card.choose (k-U.card) else 0 := by
  classical
  by_cases h : U ⊆ H ∧ U.card ≤ k ∧ Disjoint U V
  · rw [if_pos h, ← Finset.card_powersetCard]
    apply Finset.card_bij (fun S _ => S \ U)
    · intro S hS
      obtain ⟨hS, hUS, hVS⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSH,hSc⟩ := Finset.mem_powersetCard.mp hS
      apply Finset.mem_powersetCard.mpr
      constructor
      · intro x hx
        obtain ⟨hxS,hxU⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨hSH hxS,?_⟩
        intro hh
        rcases Finset.mem_union.mp hh with hx | hx
        · exact hxU hx
        · exact Finset.disjoint_left.mp hVS hx hxS
      · rw [Finset.card_sdiff_of_subset hUS,hSc]
    · intro S hS T hT heq
      have hUS := (Finset.mem_filter.mp hS).2.1
      have hUT := (Finset.mem_filter.mp hT).2.1
      ext x
      by_cases hx : x ∈ U
      · exact iff_of_true (hUS hx) (hUT hx)
      · have hh := congrArg (fun F : Finset ℕ => x ∈ F) heq
        simpa only [Finset.mem_sdiff, hx, not_false_eq_true, and_true] using Iff.of_eq hh
    · intro X hX
      obtain ⟨hX,hXc⟩ := Finset.mem_powersetCard.mp hX
      have hXH : X ⊆ H := fun x hx => (Finset.mem_sdiff.mp (hX hx)).1
      have hUX : Disjoint U X := by
        rw [Finset.disjoint_left]
        intro x hxU hxX
        exact (Finset.mem_sdiff.mp (hX hxX)).2 (Finset.mem_union_left _ hxU)
      have hVX : Disjoint V X := by
        rw [Finset.disjoint_left]
        intro x hxV hxX
        exact (Finset.mem_sdiff.mp (hX hxX)).2 (Finset.mem_union_right _ hxV)
      refine ⟨U ∪ X, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · apply Finset.mem_powersetCard.mpr
        refine ⟨Finset.union_subset h.1 hXH, ?_⟩
        rw [Finset.card_union_of_disjoint hUX,hXc]
        omega
      · exact Finset.subset_union_left
      · rw [Finset.disjoint_union_right]
        exact ⟨h.2.2.symm,hVX⟩
      · ext x
        constructor
        · intro hx
          obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
          rcases Finset.mem_union.mp hm with hxU | hxX
          · exact False.elim (hn hxU)
          · exact hxX
        · intro hxX
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hxX,
            fun hxU => Finset.disjoint_left.mp hUX hxU hxX⟩
  · rw [if_neg h]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨hS,hUS,hVS⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSH,hSc⟩ := Finset.mem_powersetCard.mp hS
    apply h
    refine ⟨hUS.trans hSH,?_,(hVS.mono_right hUS).symm⟩
    rw [← hSc]
    exact Finset.card_le_card hUS

private theorem tupleEntropyLocalDoubleCount {α β : Type*} (T : Finset α) (I : Finset β)
    (R : α → β → Prop) [∀ t i, Decidable (R t i)] :
    (∑ t ∈ T, (I.filter (R t)).card ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, (T.filter (fun t => R t i ∧ R t j)).card := by
  classical
  have hc (t : α) : (I.filter (R t)).card = ∑ i ∈ I, if R t i then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  calc
    (∑ t ∈ T, (I.filter (R t)).card ^ 2) =
        ∑ t ∈ T, ∑ i ∈ I, ∑ j ∈ I,
          (if R t i then 1 else 0) * (if R t j then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hc t, pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = ∑ i ∈ I, ∑ t ∈ T, ∑ j ∈ I,
          (if R t i then 1 else 0) * (if R t j then 1 else 0) := Finset.sum_comm
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ T,
          (if R t i then 1 else 0) * (if R t j then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h1 : R t i <;> by_cases h2 : R t j <;> simp [h1,h2]



theorem Conjectures.Goldbach.Hpz41sCoexist : by
  classical
  exact
    ∀ (H I : Finset ℕ) (R F : ℕ → Finset ℕ) (k : ℕ),
      (∑ S ∈ H.powersetCard k, (I.filter (fun i => R i ⊆ S ∧ Disjoint (F i) S)).card ^ 2) =
        ∑ i ∈ I, ∑ j ∈ I,
          let U := R i ∪ R j
          let V := F i ∪ F j
          if U ⊆ H ∧ U.card ≤ k ∧ Disjoint U V then
            (H \ (U ∪ V)).card.choose (k-U.card)
          else 0 := by
  classical
  intro H I R F k
  rw [tupleEntropyLocalDoubleCount (H.powersetCard k) I (fun S i => R i ⊆ S ∧ Disjoint (F i) S)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hEq : ((H.powersetCard k).filter (fun S => (R i ⊆ S ∧ Disjoint (F i) S) ∧
      (R j ⊆ S ∧ Disjoint (F j) S))) =
      (H.powersetCard k).filter (fun S => R i ∪ R j ⊆ S ∧ Disjoint (F i ∪ F j) S) := by
    ext S
    simp only [Finset.mem_filter, Finset.union_subset_iff, Finset.disjoint_union_left]
    tauto
  rw [hEq]
  exact audit_coexist_fiber H (R i ∪ R j) (F i ∪ F j) k
