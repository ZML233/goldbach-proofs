import Mathlib

theorem Conjectures.Goldbach.Hpx24vSplitColor : (by
  classical
  exact
    ∀ (X : Finset ℕ) (F : Finset (Finset ℕ)), (∀ e ∈ F, e ⊆ X) →
      ∀ k : ℕ, 0 < k →
      let cover := fun W : Fin (k+1) → Finset ℕ =>
        (∀ i, W i ⊆ X ∧ ∀ e ∈ F, ¬ e ⊆ W i) ∧
        ∀ S ⊆ X, S.card ≤ k → ∃ i, S ⊆ W i
      ((∃ W, cover W) ↔
        (∃ c : ℕ → Fin (k+1), ∀ e ∈ F, ∀ i, ∃ x ∈ e, c x = i))) := by
  classical
  intro X F hFX k hk cover
  constructor
  · rintro ⟨W, hW, hcov⟩
    let c : ℕ → Fin (k + 1) := fun x =>
      if h : ∃ i : Fin (k + 1), x ∉ W i then Classical.choose h else ⟨0, Nat.succ_pos k⟩
    refine ⟨c, ?_⟩
    intro e he i
    have hex : ∃ x ∈ e, x ∉ W i := by
      by_contra hall
      apply (hW i).2 e he
      intro x hxe
      by_contra hxW
      exact hall ⟨x, hxe, hxW⟩
    obtain ⟨x, hxe, hxi⟩ := hex
    refine ⟨x, hxe, ?_⟩
    have hx_ex : ∃ j : Fin (k + 1), x ∉ W j := ⟨i, hxi⟩
    have hcx : x ∉ W (c x) := by
      simp only [c, dif_pos hx_ex]
      exact Classical.choose_spec hx_ex
    by_contra hne
    have hy_ex : ∀ j : Fin (k + 1), ∃ y ∈ e, y ∉ W j := by
      intro j
      by_contra hall
      apply (hW j).2 e he
      intro y hye
      by_contra hyW
      exact hall ⟨y, hye, hyW⟩
    let y : Fin (k + 1) → ℕ := fun j => Classical.choose (hy_ex j)
    have hy_mem : ∀ j, y j ∈ e := fun j => (Classical.choose_spec (hy_ex j)).1
    have hy_notW : ∀ j, y j ∉ W j := fun j => (Classical.choose_spec (hy_ex j)).2
    let I : Finset (Fin (k + 1)) := (Finset.univ.erase (c x)).erase i
    let S : Finset ℕ := insert x (I.image y)
    have hSX : S ⊆ X := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | haI
      · exact hFX e he hxe
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp haI
        exact hFX e he (hy_mem j)
    have hIcard : I.card = k - 1 := by
      have h1 : (Finset.univ.erase (c x)).card = k := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have hi_mem : i ∈ Finset.univ.erase (c x) :=
        Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i⟩
      rw [Finset.card_erase_of_mem hi_mem, h1]
    have hScard : S.card ≤ k := by
      have h1 : S.card ≤ (I.image y).card + 1 := Finset.card_insert_le _ _
      have h2 : (I.image y).card ≤ I.card := Finset.card_image_le
      omega
    obtain ⟨j, hj⟩ := hcov S hSX hScard
    by_cases hj1 : j = c x
    · rw [hj1] at hj
      exact hcx (hj (Finset.mem_insert_self x _))
    · by_cases hj2 : j = i
      · rw [hj2] at hj
        exact hxi (hj (Finset.mem_insert_self x _))
      · have hjI : j ∈ I := Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j⟩⟩
        have hyS : y j ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem y hjI)
        exact hy_notW j (hj hyS)
  · rintro ⟨c, hc⟩
    let W : Fin (k + 1) → Finset ℕ := fun i => X.filter (fun x => c x ≠ i)
    refine ⟨W, ?_, ?_⟩
    · intro i
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro e he heW
      obtain ⟨x, hxe, hcx⟩ := hc e he i
      exact (Finset.mem_filter.mp (heW hxe)).2 hcx
    · intro S hSX hScard
      have hex_i : ∃ i : Fin (k + 1), i ∉ S.image c := by
        by_contra hall
        have hsub : (Finset.univ : Finset (Fin (k + 1))) ⊆ S.image c := by
          intro i _
          by_contra hi
          exact hall ⟨i, hi⟩
        have h1 : (Finset.univ : Finset (Fin (k + 1))).card ≤ (S.image c).card :=
          Finset.card_le_card hsub
        have h2 : (S.image c).card ≤ S.card := Finset.card_image_le
        rw [Finset.card_univ, Fintype.card_fin] at h1
        omega
      obtain ⟨i, hi⟩ := hex_i
      refine ⟨i, ?_⟩
      intro x hxS
      refine Finset.mem_filter.mpr ⟨hSX hxS, ?_⟩
      intro hcx
      apply hi
      rw [← hcx]
      exact Finset.mem_image_of_mem c hxS
