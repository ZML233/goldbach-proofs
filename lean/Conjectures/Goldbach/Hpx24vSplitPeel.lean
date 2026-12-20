import Mathlib

theorem Conjectures.Goldbach.Hpx24vSplitPeel : (by
  classical
  exact
    ∀ (X : Finset ℕ) (F : Finset (Finset ℕ)), (∀ e ∈ F, e ⊆ X) →
      ∀ k : ℕ, 0 < k →
      (∀ e ∈ F, k+1 ≤ e.card) →
      (∀ G ⊆ F, G.Nonempty → ∃ e ∈ G,
        k ≤ (e.filter (fun x => ∀ f ∈ G, f ≠ e → x ∉ f)).card) →
      (∃ c : ℕ → Fin (k+1), ∀ e ∈ F, ∀ i, ∃ x ∈ e, c x = i)) := by
  classical
  intro X F hsub k hk hcard hpeel
  induction hn : F.card generalizing F with
  | zero =>
    have hF0 : F = ∅ := Finset.card_eq_zero.mp hn
    refine ⟨fun _ => ⟨0, Nat.succ_pos k⟩, ?_⟩
    intro e he
    rw [hF0] at he
    exact absurd he (Finset.notMem_empty e)
  | succ n ih =>
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    rcases hpeel F (Finset.Subset.refl F) hFne with ⟨e, heF, hPcard⟩
    rcases Finset.exists_subset_card_eq hPcard with ⟨S, hSP, hScard⟩
    have hSe : S ⊆ e := fun x hx => (Finset.mem_filter.mp (hSP hx)).1
    have hF'sub : F.erase e ⊆ F := Finset.erase_subset e F
    have hF'card : (F.erase e).card = n := by
      rw [Finset.card_erase_of_mem heF, hn]
      omega
    rcases ih (F.erase e)
      (fun f hf => hsub f (hF'sub hf))
      (fun f hf => hcard f (hF'sub hf))
      (fun G hG hGne => hpeel G (Finset.Subset.trans hG hF'sub) hGne)
      hF'card with ⟨c', hc'⟩
    have hanchor : ∃ a ∈ e, a ∉ S := by
      by_contra h
      have heS : e ⊆ S := by
        intro a ha
        by_contra haS
        exact h ⟨a, ha, haS⟩
      have hle : e.card ≤ S.card := Finset.card_le_card heS
      have hecard : k + 1 ≤ e.card := hcard e heF
      omega
    rcases hanchor with ⟨a, hae, haS⟩
    let i₀ : Fin (k + 1) := c' a
    let R : Finset (Fin (k + 1)) := Finset.univ.erase i₀
    have hRcard : R.card = k := by
      dsimp only [R]
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      omega
    let eSR : {x // x ∈ S} ≃ {i // i ∈ R} := Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe, hScard, hRcard])
    let c : ℕ → Fin (k + 1) := fun x =>
      if hx : x ∈ S then (eSR ⟨x, hx⟩).1 else c' x
    refine ⟨c, ?_⟩
    intro f hf i
    by_cases hfe : f = e
    · subst hfe
      by_cases hi : i = i₀
      · refine ⟨a, hae, ?_⟩
        dsimp only [c]
        rw [dif_neg haS, hi]
      · have hiR : i ∈ R := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        let y : {x // x ∈ S} := eSR.symm ⟨i, hiR⟩
        refine ⟨y.1, hSe y.2, ?_⟩
        dsimp only [c]
        rw [dif_pos y.2]
        have heq : eSR y = ⟨i, hiR⟩ := eSR.apply_symm_apply ⟨i, hiR⟩
        exact congrArg Subtype.val heq
    · have hf' : f ∈ F.erase e := Finset.mem_erase.mpr ⟨hfe, hf⟩
      rcases hc' f hf' i with ⟨x, hxf, hcx⟩
      have hxS : x ∉ S := by
        intro hx
        exact (Finset.mem_filter.mp (hSP hx)).2 f hf hfe hxf
      refine ⟨x, hxf, ?_⟩
      dsimp only [c]
      rw [dif_neg hxS]
      exact hcx
