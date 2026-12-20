import Mathlib

theorem Conjectures.Goldbach.Hpx24vSplitHub : (by
  classical
  exact
    ∀ (X : Finset ℕ) (F : Finset (Finset ℕ)), (∀ e ∈ F, e ⊆ X) →
      ∀ k : ℕ, 0 < k →
      let cover := fun W : Fin (k+1) → Finset ℕ =>
        (∀ i, W i ⊆ X ∧ ∀ e ∈ F, ¬ e ⊆ W i) ∧
        ∀ S ⊆ X, S.card ≤ k → ∃ i, S ⊆ W i
      ∀ h ∈ X, (∀ e ∈ F, e.card = k+1 ∧ h ∈ e) →
      (∀ x ∈ X, ∃ e ∈ F, x ∈ e) →
      ∀ W, cover W → ∃ i, W i = X.erase h) := by
  classical
  intro X F hX k _ cover h hh hSize hUnion W hW
  have single (e : Finset ℕ) (he : e ∈ F) (i : Fin (k+1)) :
      ∃ y ∈ e, e.erase y ⊆ W i ∧ y ∉ W i := by
    have picks (y : {a // a ∈ e}) : ∃ j, e.erase y.1 ⊆ W j := by
      have hcard := Finset.card_erase_add_one y.2
      have heCard := (hSize e he).1
      exact hW.2 (e.erase y.1) ((Finset.erase_subset _ _).trans (hX e he)) (by omega)
    choose p hp using picks
    have hMiss (y : {a // a ∈ e}) : y.1 ∉ W (p y) := by
      intro hy
      apply hW.1 (p y) |>.2 e he
      intro x hx
      by_cases hxy : x=y.1
      · exact hxy.symm ▸ hy
      · exact hp y (Finset.mem_erase.mpr ⟨hxy,hx⟩)
    have hinj : Function.Injective p := by
      intro y y' hpEq
      by_contra hne
      have hval : y.1 ≠ y'.1 := fun hh => hne (Subtype.ext hh)
      have hyW := hp y' (Finset.mem_erase.mpr ⟨hval,y.2⟩)
      exact hMiss y (hpEq.symm ▸ hyW)
    have hAll : e.attach.image p = (Finset.univ : Finset (Fin (k+1))) := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injective _ hinj,Finset.card_attach,
        (hSize e he).1,Finset.card_univ,Fintype.card_fin]
    have hi : i ∈ e.attach.image p := by rw [hAll]; exact Finset.mem_univ _
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨y.1,y.2,hp y,hMiss y⟩
  obtain ⟨e,he,heh⟩ := hUnion h hh
  have hCard := Finset.card_erase_add_one heh
  have heCard := (hSize e he).1
  obtain ⟨i,hi⟩ := hW.2 (e.erase h) ((Finset.erase_subset _ _).trans (hX e he)) (by omega)
  have hMiss : h ∉ W i := by
    intro hmem
    apply (hW.1 i).2 e he
    intro x hx
    by_cases hxh : x=h
    · exact hxh.symm ▸ hmem
    · exact hi (Finset.mem_erase.mpr ⟨hxh,hx⟩)
  refine ⟨i, Finset.Subset.antisymm ?_ ?_⟩
  · intro x hx
    exact Finset.mem_erase.mpr ⟨(fun heq => hMiss (heq ▸ hx)),(hW.1 i).1 hx⟩
  · intro x hx
    obtain ⟨hxh,hxX⟩ := Finset.mem_erase.mp hx
    obtain ⟨d,hd,hxd⟩ := hUnion x hxX
    obtain ⟨y,_,hdY,_⟩ := single d hd i
    have hy : h=y := by
      by_contra hne
      exact hMiss (hdY (Finset.mem_erase.mpr ⟨hne,(hSize d hd).2⟩))
    exact hdY (Finset.mem_erase.mpr ⟨(fun hxy => hxh (hxy.trans hy.symm)),hxd⟩)
