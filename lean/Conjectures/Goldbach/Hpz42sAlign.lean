import Mathlib
import ResearchSupport.Defs

theorem Conjectures.Goldbach.Hpz42sAlign : by
  classical
  exact
    ∀ (I : Finset ℕ) (p : ℕ → ℤ) (k : ℕ),
      let h := fun i (a : Fin (k+1)) => p (i+a.val) - p i
      let D := (I ×ˢ I).image (fun z => p z.2 - p z.1)
      (∑ u ∈ I.image h, (I.filter (fun i => h i = u)).card^2) =
        ∑ d ∈ D, ((I ×ˢ I).filter (fun z =>
          ∀ a : Fin (k+1), p (z.2+a.val) - p (z.1+a.val) = d)).card := by
  classical
  intro I p k
  let h := fun i (a : Fin (k+1)) => p (i+a.val) - p i
  let D := (I ×ˢ I).image (fun z => p z.2 - p z.1)
  change (∑ u ∈ I.image h, (I.filter (fun i => h i = u)).card^2) =
      ∑ d ∈ D, ((I ×ˢ I).filter (fun z =>
        ∀ a : Fin (k+1), p (z.2+a.val) - p (z.1+a.val) = d)).card
  let A := (I ×ˢ I).filter (fun z => h z.1 = h z.2)
  have hL : A.card = ∑ u ∈ I.image h, (I.filter (fun i => h i = u)).card^2 := by
    calc
      A.card = ∑ u ∈ I.image h, (A.filter (fun z => h z.1 = u)).card := by
        apply Finset.card_eq_sum_card_fiberwise
        intro z hz
        exact Finset.mem_image_of_mem h (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u hu
        have hf : A.filter (fun z => h z.1 = u) =
            (I.filter (fun i => h i = u)) ×ˢ (I.filter (fun i => h i = u)) := by
          ext z
          simp only [A, Finset.mem_filter,Finset.mem_product]
          constructor
          · rintro ⟨⟨⟨h1,h2⟩,heq⟩,hu⟩
            exact ⟨⟨h1,hu⟩,⟨h2,heq.symm.trans hu⟩⟩
          · rintro ⟨⟨h1,hu1⟩,⟨h2,hu2⟩⟩
            exact ⟨⟨⟨h1,h2⟩,hu1.trans hu2.symm⟩,hu1⟩
        rw [hf, Finset.card_product, pow_two]
  have hR : A.card = ∑ d ∈ D, ((I ×ˢ I).filter (fun z =>
        ∀ a : Fin (k+1), p (z.2+a.val) - p (z.1+a.val) = d)).card := by
    calc
      A.card = ∑ d ∈ D, (A.filter (fun z => p z.2 - p z.1 = d)).card := by
        apply Finset.card_eq_sum_card_fiberwise
        intro z hz
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hz).1
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d hd
        congr 1
        ext z
        simp only [A, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hz,heq⟩,hval⟩
          refine ⟨hz,?_⟩
          intro a
          have ha := congrFun heq a
          dsimp [h] at ha
          omega
        · rintro ⟨hz,hall⟩
          have hval := hall 0
          simp at hval
          refine ⟨⟨hz,?_⟩,hval⟩
          funext a
          have ha := hall a
          dsimp [h]
          omega
  exact hL.symm.trans hR
