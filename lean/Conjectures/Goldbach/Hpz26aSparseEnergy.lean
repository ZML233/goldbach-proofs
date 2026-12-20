import Mathlib

theorem Conjectures.Goldbach.Hpz26aSparseEnergy : (by
  classical
  exact
    ∀ (A B E : Finset ℕ) (c : ℕ → ℤ),
      (∀ a ∈ A, ∀ b ∈ B, a+b ∈ E) →
      let R := fun i => (((A ×ˢ B).filter (fun p => p.1+p.2 = i)).card : ℤ)
      let D := fun (S : Finset ℕ) (h : ℤ) => (((S ×ˢ S).filter (fun p => (p.1 : ℤ)-p.2 = h)).card : ℤ)
      let J := (A ×ˢ A).image (fun p => (p.1 : ℤ)-p.2)
      (∑ i ∈ E, (c i - R i)^2) =
        (∑ i ∈ E, (c i)^2) + (∑ h ∈ J, D A h * D B h) -
          2 * ∑ a ∈ A, ∑ b ∈ B, c (a+b)) := by
  intro A B E c hE
  dsimp only
  set R : ℕ → ℤ := fun i => (((A ×ˢ B).filter (fun p => p.1 + p.2 = i)).card : ℤ)
  set D : Finset ℕ → ℤ → ℤ := fun S h => (((S ×ˢ S).filter (fun p => (p.1 : ℤ) - p.2 = h)).card : ℤ)
  set J : Finset ℤ := (A ×ˢ A).image (fun p => (p.1 : ℤ) - p.2)
  have h_expand : ∑ i ∈ E, (c i - R i) ^ 2 =
      (∑ i ∈ E, (c i) ^ 2) + (∑ i ∈ E, (R i) ^ 2) - 2 * ∑ i ∈ E, c i * R i := by
    have h1 : ∀ i ∈ E, (c i - R i) ^ 2 = (c i) ^ 2 + (R i) ^ 2 - 2 * (c i * R i) := by
      intro i _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h_cross : ∑ i ∈ E, c i * R i = ∑ a ∈ A, ∑ b ∈ B, c (a + b) := by
    have h1 : ∑ i ∈ E, c i * R i =
        ∑ i ∈ E, ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 + p.2 = i), c (p.1 + p.2) := by
      apply Finset.sum_congr rfl
      intro i _
      have hconst : ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 + p.2 = i), c (p.1 + p.2) =
          ∑ _p ∈ (A ×ˢ B).filter (fun p => p.1 + p.2 = i), c i := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := A ×ˢ B) (t := E) (g := fun p => p.1 + p.2) (f := fun p => c (p.1 + p.2))
      (fun p hp => hE p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2)
    rw [hfib, Finset.sum_product]
  have h_sq_nat : ∑ i ∈ E, ((A ×ˢ B).filter (fun p => p.1 + p.2 = i)).card ^ 2 =
      ∑ h ∈ J, ((A ×ˢ A).filter (fun p => (p.1 : ℤ) - p.2 = h)).card *
        ((B ×ˢ B).filter (fun p => (p.1 : ℤ) - p.2 = h)).card := by
    set Q := ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
    set P := ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter (fun q => (q.1.1 : ℤ) - q.1.2 = (q.2.1 : ℤ) - q.2.2)
    have hQ : ∑ i ∈ E, ((A ×ˢ B).filter (fun p => p.1 + p.2 = i)).card ^ 2 = Q.card := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Q) (t := E) (g := fun q => q.1.1 + q.1.2) (f := fun _ => (1 : ℕ))
        (fun q hq => by
          have hmem := (Finset.mem_filter.mp hq).1
          have h1 := (Finset.mem_product.mp hmem).1
          exact hE q.1.1 (Finset.mem_product.mp h1).1 q.1.2 (Finset.mem_product.mp h1).2)
      rw [Finset.sum_const, smul_eq_mul, mul_one] at hfib
      rw [← hfib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_const, smul_eq_mul, mul_one, sq, ← Finset.card_product]
      congr 1
      ext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
      simp only [Q, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨ha₁, hb₁⟩, h1⟩, ⟨⟨ha₂, hb₂⟩, h2⟩⟩
        exact ⟨⟨⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩, h1.trans h2.symm⟩, h1⟩
      · rintro ⟨⟨⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩, heq⟩, h1⟩
        exact ⟨⟨⟨ha₁, hb₁⟩, h1⟩, ⟨⟨ha₂, hb₂⟩, heq.symm.trans h1⟩⟩
    have hP : ∑ h ∈ J, ((A ×ˢ A).filter (fun p => (p.1 : ℤ) - p.2 = h)).card *
        ((B ×ˢ B).filter (fun p => (p.1 : ℤ) - p.2 = h)).card = P.card := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := P) (t := J) (g := fun q => (q.1.1 : ℤ) - q.1.2) (f := fun _ => (1 : ℕ))
        (fun q hq => by
          have hmem := (Finset.mem_filter.mp hq).1
          have h1 := (Finset.mem_product.mp hmem).1
          exact Finset.mem_image.mpr ⟨q.1, h1, rfl⟩)
      rw [Finset.sum_const, smul_eq_mul, mul_one] at hfib
      rw [← hfib]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_product]
      congr 1
      ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
      simp only [P, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨ha₁, ha₂⟩, h1⟩, ⟨⟨hb₁, hb₂⟩, h2⟩⟩
        exact ⟨⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, h1.trans h2.symm⟩, h1⟩
      · rintro ⟨⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, heq⟩, h1⟩
        exact ⟨⟨⟨ha₁, ha₂⟩, h1⟩, ⟨⟨hb₁, hb₂⟩, heq.symm.trans h1⟩⟩
    rw [hQ, hP]
    apply Finset.card_bij (fun q _ => ((q.1.1, q.2.1), (q.2.2, q.1.2)))
    · intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hq
      simp only [Q, P, Finset.mem_filter, Finset.mem_product] at hq ⊢
      refine ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.2.2, hq.1.1.2⟩⟩, ?_⟩
      omega
    · intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ _ ⟨⟨a₁', b₁'⟩, ⟨a₂', b₂'⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl
    · intro ⟨⟨a₁, a₂⟩, ⟨b₂, b₁⟩⟩ hp
      refine ⟨((a₁, b₁), (a₂, b₂)), ?_, rfl⟩
      simp only [Q, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨⟨hp.1.1.1, hp.1.2.2⟩, ⟨hp.1.1.2, hp.1.2.1⟩⟩, ?_⟩
      omega
  have h_sq : ∑ i ∈ E, (R i) ^ 2 = ∑ h ∈ J, D A h * D B h := by
    have := congrArg (fun k : ℕ => (k : ℤ)) h_sq_nat
    simpa [R, D] using this
  rw [h_expand, h_cross, h_sq]
