import Mathlib

theorem Conjectures.Goldbach.Hpz37sLag : (by
  classical
  exact
    ∀ (P Q : Finset ℤ),
      let R := P ×ˢ Q
      let d := fun z : ℤ × ℤ => z.2 - z.1
      (∑ h ∈ R.image d, ((R.filter fun z => d z = h).card)^2) =
        ∑ x ∈ P, ∑ y ∈ P, (Q.filter fun q => q + (y-x) ∈ Q).card) := by
  classical
  intro P Q R d
  have hlhs : ∑ h ∈ R.image d, ((R.filter (fun z => d z = h)).card)^2 =
      ((R ×ˢ R).filter (fun p => d p.1 = d p.2)).card := by
    have h1 : ∀ h ∈ R.image d, ((R.filter (fun z => d z = h)).card)^2 =
        ((R.filter (fun z => d z = h)) ×ˢ (R.filter (fun z => d z = h))).card := by
      intro h _
      rw [Finset.card_product, sq]
    rw [Finset.sum_congr rfl h1]
    have hfib : ((R ×ˢ R).filter (fun p => d p.1 = d p.2)).card =
        ∑ h ∈ R.image d, (((R ×ˢ R).filter (fun p => d p.1 = d p.2)).filter (fun p => d p.1 = h)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro p hp
      exact Finset.mem_image_of_mem d (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    rw [hfib]
    apply Finset.sum_congr rfl
    intro h _
    congr 1
    ext ⟨z₁, z₂⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩,
      fun ⟨⟨⟨h1, h3⟩, h2⟩, h4⟩ => ⟨⟨h1, h4⟩, ⟨h3, h2.symm.trans h4⟩⟩⟩
  have hrhs : ∑ x ∈ P, ∑ y ∈ P, (Q.filter (fun q => q + (y - x) ∈ Q)).card =
      (P.sigma (fun x => P.sigma (fun y => Q.filter (fun q => q + (y - x) ∈ Q)))).card := by
    simp only [Finset.card_sigma]
  rw [hlhs, hrhs]
  refine Finset.card_bij
    (fun p _ => ⟨p.1.1, ⟨p.2.1, p.1.2⟩⟩) ?_ ?_ ?_
  · intro ⟨⟨x, q⟩, ⟨y, q'⟩⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpR, hdeq⟩
    rcases Finset.mem_product.mp hpR with ⟨hxq, hyq'⟩
    rcases Finset.mem_product.mp hxq with ⟨hxP, hqQ⟩
    rcases Finset.mem_product.mp hyq' with ⟨hyP, hq'Q⟩
    have hqeq : q + (y - x) = q' := by
      dsimp only [d] at hdeq
      linarith
    refine Finset.mem_sigma.mpr ⟨hxP, Finset.mem_sigma.mpr ⟨hyP,
      Finset.mem_filter.mpr ⟨hqQ, hqeq ▸ hq'Q⟩⟩⟩
  · intro ⟨⟨x₁, q₁⟩, ⟨y₁, q₁'⟩⟩ hp₁ ⟨⟨x₂, q₂⟩, ⟨y₂, q₂'⟩⟩ hp₂ heq
    have h1 : x₁ = x₂ ∧ y₁ = y₂ ∧ q₁ = q₂ := by
      simpa only [Sigma.mk.inj_iff, heq_iff_eq] using heq
    rcases h1 with ⟨rfl, rfl, rfl⟩
    have hd₁ := (Finset.mem_filter.mp hp₁).2
    have hd₂ := (Finset.mem_filter.mp hp₂).2
    dsimp only [d] at hd₁ hd₂
    have hq' : q₁' = q₂' := by linarith
    rw [hq']
  · intro ⟨x, ⟨y, q⟩⟩ hmem
    rcases Finset.mem_sigma.mp hmem with ⟨hxP, hyq⟩
    rcases Finset.mem_sigma.mp hyq with ⟨hyP, hq⟩
    rcases Finset.mem_filter.mp hq with ⟨hqQ, hq'Q⟩
    refine ⟨((x, q), (y, q + (y - x))), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hxP, hqQ⟩, Finset.mem_product.mpr ⟨hyP, hq'Q⟩⟩, ?_⟩, rfl⟩
    dsimp only [d]
    ring
