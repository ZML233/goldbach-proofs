import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz49aThreshold : (by
  classical
  exact
    ∀ (S F D : Finset ℕ) (w : ℕ → ℤ) (k : ℕ),
      F ⊆ S \ D → F.card ≤ k → k ≤ (S \ D).card →
      let ok := fun A : Finset ℕ => F ⊆ A ∧ A ⊆ S \ D ∧ A.card = k
      ∃ A : Finset ℕ, ∃ t : ℤ, ok A ∧
        (∑ x ∈ A, w x) = (∑ x ∈ F, w x) + t * ((k - F.card : ℕ) : ℤ) -
          (∑ x ∈ (S \ D) \ F, max (t - w x) 0) ∧
        ∀ B : Finset ℕ, ok B → (∑ x ∈ A, w x) ≤ ∑ x ∈ B, w x) := by
  classical
  intro S F D w k hFS hFk hkS ok
  obtain ⟨A0, hA0F, hA0S, hA0c⟩ := Finset.exists_subsuperset_card_eq hFS hFk hkS
  let P := (S \ D).powerset.filter (fun A => F ⊆ A ∧ A.card = k)
  have hmemP : ∀ A : Finset ℕ, A ∈ P ↔ (F ⊆ A ∧ A ⊆ S \ D ∧ A.card = k) := by
    intro A
    simp only [P, mem_filter, mem_powerset]
    tauto
  obtain ⟨A, hAP, hAmin⟩ :=
    exists_min_image P (fun A => ∑ x ∈ A, w x) ⟨A0, (hmemP A0).mpr ⟨hA0F, hA0S, hA0c⟩⟩
  obtain ⟨hFA, hAS, hAc⟩ := (hmemP A).mp hAP
  have hsubG : A \ F ⊆ (S \ D) \ F := by
    intro x hx
    rw [mem_sdiff] at hx ⊢
    exact ⟨hAS hx.1, hx.2⟩
  obtain ⟨t, h1, h2⟩ : ∃ t : ℤ, (∀ x ∈ A \ F, w x ≤ t) ∧
      (∀ x ∈ (S \ D) \ F, x ∉ A → t ≤ w x) := by
    by_cases hne : (A \ F).Nonempty
    · obtain ⟨m, hm, hmax⟩ := exists_max_image (A \ F) w hne
      rw [mem_sdiff] at hm
      refine ⟨w m, hmax, ?_⟩
      intro x hxG hxA
      rw [mem_sdiff] at hxG
      have hxe : x ∉ A.erase m := fun h => hxA (mem_of_mem_erase h)
      have hcard : (insert x (A.erase m)).card = k := by
        rw [card_insert_of_notMem hxe, card_erase_of_mem hm.1, hAc]
        have : 0 < k := by
          rw [← hAc]
          exact card_pos.mpr ⟨m, hm.1⟩
        omega
      have hBP : insert x (A.erase m) ∈ P := by
        refine (hmemP _).mpr ⟨?_, ?_, hcard⟩
        · intro y hy
          refine mem_insert_of_mem (mem_erase.mpr ⟨?_, hFA hy⟩)
          rintro rfl
          exact hm.2 hy
        · intro y hy
          rcases mem_insert.mp hy with rfl | hy
          · exact hxG.1
          · exact hAS (mem_of_mem_erase hy)
      have hsum : ∑ y ∈ insert x (A.erase m), w y = w x + ((∑ y ∈ A, w y) - w m) := by
        rw [sum_insert hxe, sum_erase_eq_sub hm.1]
      have := hAmin _ hBP
      rw [hsum] at this
      linarith
    · by_cases hGne : ((S \ D) \ F).Nonempty
      · obtain ⟨m, hm, hmin⟩ := exists_min_image ((S \ D) \ F) w hGne
        exact ⟨w m, fun x hx => absurd ⟨x, hx⟩ hne, fun x hx _ => hmin x hx⟩
      · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hne, fun x hx _ => absurd ⟨x, hx⟩ hGne⟩
  have hsplit : ∑ x ∈ (S \ D) \ F, max (t - w x) 0 = ∑ x ∈ A \ F, (t - w x) := by
    rw [← Finset.sum_subset hsubG]
    · exact sum_congr rfl fun x hx => max_eq_left (by linarith [h1 x hx])
    · intro x hxG hxn
      have hxA : x ∉ A := by
        intro hA
        exact hxn (mem_sdiff.mpr ⟨hA, (mem_sdiff.mp hxG).2⟩)
      exact max_eq_right (by linarith [h2 x hxG hxA])
  have hcardAF : (A \ F).card = k - F.card := by rw [card_sdiff_of_subset hFA, hAc]
  have hsumAF : ∑ x ∈ A \ F, w x = (∑ x ∈ A, w x) - ∑ x ∈ F, w x :=
    Finset.sum_sdiff_eq_sub hFA
  have hval : ∑ x ∈ A \ F, (t - w x) =
      ((k - F.card : ℕ) : ℤ) * t - ((∑ x ∈ A, w x) - ∑ x ∈ F, w x) := by
    rw [sum_sub_distrib, sum_const, hcardAF, hsumAF, nsmul_eq_mul]
  refine ⟨A, t, ⟨hFA, hAS, hAc⟩, ?_, ?_⟩
  · rw [hsplit, hval]
    ring
  · intro B hB
    exact hAmin B ((hmemP B).mpr hB)
