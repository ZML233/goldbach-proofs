import Mathlib

theorem Conjectures.Goldbach.Hpz30vCutPack : (by
  classical
  exact
    ∀ (A B P Q M : Finset ℕ),
      let sums := fun U V : Finset ℕ => (U ×ˢ V).image (fun z => z.1 + z.2)
      Disjoint M (sums A B) →
      Disjoint A P → Disjoint B Q →
      let E : ℕ → Finset (ℕ × ℕ) := fun t : ℕ => ((A ∪ P) ×ˢ (B ∪ Q)).filter (fun z => z.1 + z.2 = t)
      let cuts : ℕ → Finset (Finset ℕ × Finset ℕ) := fun t : ℕ => (P.powerset ×ˢ Q.powerset).filter (fun z : Finset ℕ × Finset ℕ =>
        ∀ e : ℕ × ℕ, e ∈ E t → (e.1 ∈ z.1 ∨ e.2 ∈ z.2) ∧ ¬ (e.1 ∈ z.1 ∧ e.2 ∈ z.2))
      ∀ (I : Finset ℕ) (t w : ℕ → ℕ) (C : ℕ → Finset ℕ × Finset ℕ) (D : ℕ),
      (∀ i ∈ I, t i ∈ M ∧ C i ∈ cuts (t i)) →
      (∀ p ∈ P, (∑ i ∈ I, if p ∈ (C i).1 then w i else 0) ≤ D) →
      (∀ q ∈ Q, (∑ i ∈ I, if q ∈ (C i).2 then w i else 0) ≤ D) →
      ∀ X ⊆ P, ∀ Y ⊆ Q, M ⊆ sums (A ∪ X) (B ∪ Y) →
      (∑ i ∈ I, w i) ≤ D * (X.card + Y.card)) := by
  classical
  intro A B P Q M
  dsimp only
  intro hMAB hAP hBQ I t w C D hcut hP hQ X hXP Y hYQ hMsub
  have hrep : ∀ i ∈ I, ∃ z : ℕ × ℕ, z ∈ (A ∪ X) ×ˢ (B ∪ Y) ∧ z.1 + z.2 = t i := by
    intro i hi
    have htiM : t i ∈ M := (hcut i hi).1
    rcases Finset.mem_image.mp (hMsub htiM) with ⟨z, hz, hzt⟩
    exact ⟨z, hz, hzt⟩
  let pick : ℕ → ℕ × ℕ := fun i => if hi : i ∈ I then Classical.choose (hrep i hi) else (0, 0)
  have hpick_mem : ∀ i ∈ I, pick i ∈ (A ∪ X) ×ˢ (B ∪ Y) := by
    intro i hi
    dsimp [pick]
    rw [dif_pos hi]
    exact (Classical.choose_spec (hrep i hi)).1
  have hpick_sum : ∀ i ∈ I, (pick i).1 + (pick i).2 = t i := by
    intro i hi
    dsimp [pick]
    rw [dif_pos hi]
    exact (Classical.choose_spec (hrep i hi)).2
  have hCdata : ∀ i ∈ I,
      (C i).1 ⊆ P ∧ (C i).2 ⊆ Q ∧
      ∀ e ∈ ((A ∪ P) ×ˢ (B ∪ Q)).filter (fun z => z.1 + z.2 = t i),
        (e.1 ∈ (C i).1 ∨ e.2 ∈ (C i).2) ∧ ¬ (e.1 ∈ (C i).1 ∧ e.2 ∈ (C i).2) := by
    intro i hi
    rcases hcut i hi with ⟨htiM, hCi⟩
    rcases Finset.mem_filter.mp hCi with ⟨hCprod, hCprop⟩
    rcases Finset.mem_product.mp hCprod with ⟨hC1, hC2⟩
    exact ⟨Finset.mem_powerset.mp hC1, Finset.mem_powerset.mp hC2, hCprop⟩
  have hpick_E : ∀ i ∈ I,
      pick i ∈ ((A ∪ P) ×ˢ (B ∪ Q)).filter (fun z => z.1 + z.2 = t i) := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hpick_sum i hi⟩
    · rcases Finset.mem_product.mp (hpick_mem i hi) with ⟨h1, h2⟩
      rcases Finset.mem_union.mp h1 with hA | hX
      · exact Finset.mem_union_left _ hA
      · exact Finset.mem_union_right _ (hXP hX)
    · rcases Finset.mem_product.mp (hpick_mem i hi) with ⟨h1, h2⟩
      rcases Finset.mem_union.mp h2 with hB | hY
      · exact Finset.mem_union_left _ hB
      · exact Finset.mem_union_right _ (hYQ hY)
  have hcut_e : ∀ i ∈ I,
      ((pick i).1 ∈ (C i).1 ∨ (pick i).2 ∈ (C i).2) ∧
        ¬ ((pick i).1 ∈ (C i).1 ∧ (pick i).2 ∈ (C i).2) :=
    fun i hi => (hCdata i hi).2.2 (pick i) (hpick_E i hi)
  have htoX : ∀ i ∈ I, (pick i).1 ∈ (C i).1 → (pick i).1 ∈ X := by
    intro i hi hc1
    have h1mem : (pick i).1 ∈ A ∪ X := (Finset.mem_product.mp (hpick_mem i hi)).1
    rcases Finset.mem_union.mp h1mem with hA | hX
    · have h1P : (pick i).1 ∈ P := (hCdata i hi).1 hc1
      exact False.elim (Finset.disjoint_left.mp hAP hA h1P)
    · exact hX
  have htoY : ∀ i ∈ I, (pick i).2 ∈ (C i).2 → (pick i).2 ∈ Y := by
    intro i hi hc2
    have h2mem : (pick i).2 ∈ B ∪ Y := (Finset.mem_product.mp (hpick_mem i hi)).2
    rcases Finset.mem_union.mp h2mem with hB | hY
    · have h2Q : (pick i).2 ∈ Q := (hCdata i hi).2.1 hc2
      exact False.elim (Finset.disjoint_left.mp hBQ hB h2Q)
    · exact hY
  have hw_split : ∀ i ∈ I,
      w i = (if (pick i).1 ∈ (C i).1 then w i else 0) +
        (if (pick i).2 ∈ (C i).2 then w i else 0) := by
    intro i hi
    rcases (hcut_e i hi).1 with hc1 | hc2
    · have hnc2 : (pick i).2 ∉ (C i).2 := fun h => (hcut_e i hi).2 ⟨hc1, h⟩
      simp [hc1, hnc2]
    · have hnc1 : (pick i).1 ∉ (C i).1 := fun h => (hcut_e i hi).2 ⟨h, hc2⟩
      simp [hnc1, hc2]
  have hu_le : (∑ i ∈ I, if (pick i).1 ∈ (C i).1 then w i else 0)
      ≤ D * X.card := by
    calc
      (∑ i ∈ I, if (pick i).1 ∈ (C i).1 then w i else 0)
          = ∑ i ∈ I, ∑ p ∈ X, (if p = (pick i).1 then
              (if p ∈ (C i).1 then w i else 0) else 0) := by
              apply Finset.sum_congr rfl
              intro i hi
              by_cases hc : (pick i).1 ∈ (C i).1
              · rw [if_pos hc]
                have hx : (pick i).1 ∈ X := htoX i hi hc
                rw [Finset.sum_eq_single (pick i).1]
                · simp [hc]
                · intro p hp hne
                  simp [hne]
                · intro hnot
                  exact False.elim (hnot hx)
              · simp [hc]
      _ = ∑ p ∈ X, ∑ i ∈ I, (if p = (pick i).1 then
              (if p ∈ (C i).1 then w i else 0) else 0) := by
              rw [Finset.sum_comm]
      _ ≤ ∑ p ∈ X, ∑ i ∈ I, (if p ∈ (C i).1 then w i else 0) := by
              apply Finset.sum_le_sum
              intro p hp
              apply Finset.sum_le_sum
              intro i hi
              by_cases hpe : p = (pick i).1
              · subst p
                simp
              · simp [hpe]
      _ ≤ ∑ p ∈ X, D := by
              apply Finset.sum_le_sum
              intro p hp
              exact hP p (hXP hp)
      _ = D * X.card := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hv_le : (∑ i ∈ I, if (pick i).2 ∈ (C i).2 then w i else 0)
      ≤ D * Y.card := by
    calc
      (∑ i ∈ I, if (pick i).2 ∈ (C i).2 then w i else 0)
          = ∑ i ∈ I, ∑ q ∈ Y, (if q = (pick i).2 then
              (if q ∈ (C i).2 then w i else 0) else 0) := by
              apply Finset.sum_congr rfl
              intro i hi
              by_cases hc : (pick i).2 ∈ (C i).2
              · rw [if_pos hc]
                have hy : (pick i).2 ∈ Y := htoY i hi hc
                rw [Finset.sum_eq_single (pick i).2]
                · simp [hc]
                · intro q hq hne
                  simp [hne]
                · intro hnot
                  exact False.elim (hnot hy)
              · simp [hc]
      _ = ∑ q ∈ Y, ∑ i ∈ I, (if q = (pick i).2 then
              (if q ∈ (C i).2 then w i else 0) else 0) := by
              rw [Finset.sum_comm]
      _ ≤ ∑ q ∈ Y, ∑ i ∈ I, (if q ∈ (C i).2 then w i else 0) := by
              apply Finset.sum_le_sum
              intro q hq
              apply Finset.sum_le_sum
              intro i hi
              by_cases hqe : q = (pick i).2
              · subst q
                simp
              · simp [hqe]
      _ ≤ ∑ q ∈ Y, D := by
              apply Finset.sum_le_sum
              intro q hq
              exact hQ q (hYQ hq)
      _ = D * Y.card := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    (∑ i ∈ I, w i)
        = ∑ i ∈ I, ((if (pick i).1 ∈ (C i).1 then w i else 0) +
            (if (pick i).2 ∈ (C i).2 then w i else 0)) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hw_split i hi
    _ = (∑ i ∈ I, if (pick i).1 ∈ (C i).1 then w i else 0) +
        ∑ i ∈ I, if (pick i).2 ∈ (C i).2 then w i else 0 := by
            rw [Finset.sum_add_distrib]
    _ ≤ D * X.card + D * Y.card := add_le_add hu_le hv_le
    _ = D * (X.card + Y.card) := by ring
