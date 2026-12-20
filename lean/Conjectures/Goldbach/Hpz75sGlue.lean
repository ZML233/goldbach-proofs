import Mathlib

theorem Conjectures.Goldbach.Hpz75sGlue : (by
  classical
  exact
    ∀ (G U : Type) [AddCommGroup G] [Fintype G] [AddCommGroup U]
        (c : G → G → U) (t s : G → U),
      (∀ x y z, c x y + c (x+y) z = c y z + c x (y+z)) →
      let N := Fintype.card G
      let h := (Finset.univ.filter fun x => t x ≠ s x).card
      let E := (Finset.univ.filter fun p : G × G => t p.1 + t p.2 - t (p.1+p.2) ≠ c p.1 p.2).card
      (∀ x, 2*N < 3*(Finset.univ.filter fun y => c x y + t (x+y) - t y = s x).card) →
      (∀ x y, s x + s y - s (x+y) = c x y) ∧ 2*N*h ≤ 3*E ∧ 3*N*h ≤ E+6*h^2) := by
  intro G U _ _ _ c t s hc
  classical
  dsimp only
  intro hM
  set N := Fintype.card G with hN
  set H := Finset.univ.filter fun x => t x ≠ s x with hH
  set Bad := Finset.univ.filter fun p : G × G => t p.1 + t p.2 - t (p.1 + p.2) ≠ c p.1 p.2 with hBad
  set M := fun x => Finset.univ.filter fun y => c x y + t (x + y) - t y = s x with hMdef
  -- complement count lemma
  have hcompl : ∀ (A : Finset G), (Finset.univ.filter fun y => y ∉ A).card + A.card = N := by
    intro A
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A), Finset.card_univ]
  -- avoid lemma
  have havoid : ∀ (A : Finset G) (φ : G ≃ G),
      N ≤ (Finset.univ.filter fun y => y ∉ A ∧ φ y ∉ A).card + 2 * A.card := by
    intro A φ
    have hsub : (Finset.univ.filter fun y => ¬(y ∉ A ∧ φ y ∉ A)) ⊆ A ∪ A.map φ.symm.toEmbedding := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hy
      rw [Finset.mem_union, Finset.mem_map]
      by_cases hyA : y ∈ A
      · exact Or.inl hyA
      · exact Or.inr ⟨φ y, hy hyA, by simp⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le A (A.map φ.symm.toEmbedding)
    rw [Finset.card_map] at h2
    have h3 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset G)) (fun y => y ∉ A ∧ φ y ∉ A)
    rw [Finset.card_univ] at h3
    omega
  -- part 1
  have hpart1 : ∀ x y, s x + s y - s (x + y) = c x y := by
    intro x y
    set S1 := Finset.univ.filter fun w => c x (y + w) + t (x + (y + w)) - t (y + w) = s x
    have hS1 : S1.card = (M x).card := by
      refine Finset.card_nbij' (fun w => y + w) (fun w => -y + w) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [S1, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw
        simp only [hMdef, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        exact hw
      · intro w hw
        simp only [hMdef, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw
        simp only [S1, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        rw [add_neg_cancel_left]
        exact hw
      · intro w _; simp
      · intro w _; simp
    have h1 : 2 * N < 3 * (M x).card := hM x
    have h2 : 2 * N < 3 * (M y).card := hM y
    have h3 : 2 * N < 3 * (M (x + y)).card := hM (x + y)
    obtain ⟨w, hw⟩ : (S1 ∩ M y ∩ M (x + y)).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hsub : (Finset.univ : Finset G) ⊆
          (Finset.univ.filter fun w => w ∉ S1) ∪ (Finset.univ.filter fun w => w ∉ M y) ∪
            (Finset.univ.filter fun w => w ∉ M (x + y)) := by
        intro w _
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hc'
        push Not at hc'
        have : w ∈ S1 ∩ M y ∩ M (x + y) := by
          simp only [Finset.mem_inter]; exact ⟨⟨hc'.1.1, hc'.1.2⟩, hc'.2⟩
        rw [hne] at this
        exact Finset.notMem_empty _ this
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.card_union_le ((Finset.univ.filter fun w => w ∉ S1) ∪
        (Finset.univ.filter fun w => w ∉ M y)) (Finset.univ.filter fun w => w ∉ M (x + y))
      have hc3 := Finset.card_union_le (Finset.univ.filter fun w => w ∉ S1)
        (Finset.univ.filter fun w => w ∉ M y)
      have e1 := hcompl S1
      have e2 := hcompl (M y)
      have e3 := hcompl (M (x + y))
      rw [Finset.card_univ] at hc1
      rw [← hN] at hc1
      omega
    simp only [Finset.mem_inter, S1, hMdef, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hw
    rw [← hw1, ← hw2, ← hw3]
    have hcc := hc x y w
    have e : c x (y + w) = c x y + c (x + y) w - c y w := by
      rw [← sub_eq_iff_eq_add'] at hcc
      rw [eq_sub_iff_add_eq]
      rw [add_comm (c x y), ← hcc]
      abel
    rw [e, ← add_assoc x y w]
    abel
  refine ⟨hpart1, ?_, ?_⟩
  · -- part 2
    have hsig : (H.sigma M).card ≤ Bad.card := by
      apply Finset.card_le_card_of_injOn (fun z : (Σ _ : G, G) => (z.1, z.2))
      · intro z hz
        rw [Finset.mem_coe, Finset.mem_sigma] at hz
        obtain ⟨hx, hy⟩ := hz
        simp only [hH, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [hMdef, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [Finset.mem_coe, hBad, Finset.mem_filter, Finset.mem_univ, true_and]
        intro heq
        apply hx
        calc t z.1 = (t z.1 + t z.2 - t (z.1 + z.2)) + t (z.1 + z.2) - t z.2 := by abel
          _ = c z.1 z.2 + t (z.1 + z.2) - t z.2 := by rw [heq]
          _ = s z.1 := hy
      · intro a _ b _ hab
        simp only [Prod.mk.injEq] at hab
        exact Sigma.ext hab.1 (heq_of_eq hab.2)
    rw [Finset.card_sigma] at hsig
    have hsum : ∑ x ∈ H, 2 * N ≤ ∑ x ∈ H, 3 * (M x).card :=
      Finset.sum_le_sum fun x _ => (hM x).le
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum
    nlinarith
  · -- part 3
    have hgood : ∀ x y, (t x + t y - t (x + y) = c x y) ↔
        (t x - s x) + (t y - s y) - (t (x + y) - s (x + y)) = 0 := by
      intro x y
      rw [← hpart1 x y]
      constructor
      · intro h; rw [← sub_eq_zero] at h; rw [← h]; abel
      · intro h; rw [← sub_eq_zero]; rw [← h]; abel
    have hts : ∀ x, x ∉ H ↔ t x - s x = 0 := by
      intro x
      simp only [hH, Finset.mem_filter, Finset.mem_univ, true_and, not_not, sub_eq_zero]
    -- three families
    let A1 := H.sigma fun x => Finset.univ.filter fun y => y ∉ H ∧ x + y ∉ H
    let A2 := H.sigma fun y => Finset.univ.filter fun x => x ∉ H ∧ x + y ∉ H
    let A3 := H.sigma fun z => Finset.univ.filter fun x => x ∉ H ∧ z - x ∉ H
    have hA1 : A1.card + A2.card + A3.card ≤ Bad.card := by
      let f1 : (Σ _ : G, G) → G × G := fun z => (z.1, z.2)
      let f2 : (Σ _ : G, G) → G × G := fun z => (z.2, z.1)
      let f3 : (Σ _ : G, G) → G × G := fun z => (z.2, z.1 - z.2)
      have hi1 : Set.InjOn f1 A1 := fun a _ b _ h => by
        simp only [f1, Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)
      have hi2 : Set.InjOn f2 A2 := fun a _ b _ h => by
        simp only [f2, Prod.mk.injEq] at h; exact Sigma.ext h.2 (heq_of_eq h.1)
      have hi3 : Set.InjOn f3 A3 := fun a _ b _ h => by
        simp only [f3, Prod.mk.injEq] at h
        have : a.1 = b.1 := by
          have := congrArg (· + a.2) h.2
          simp only [sub_add_cancel] at this
          rw [this, h.1, sub_add_cancel]
        exact Sigma.ext this (heq_of_eq h.1)
      have hm1 : ∀ z ∈ A1, f1 z ∈ Bad ∧ z.1 ∈ H ∧ z.2 ∉ H ∧ z.1 + z.2 ∉ H := by
        intro z hz
        simp only [A1, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨?_, hz.1, hz.2.1, hz.2.2⟩
        simp only [f1, hBad, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Ne, hgood, (hts _).mp hz.2.1, (hts _).mp hz.2.2]
        have := hz.1
        simp only [hH, Finset.mem_filter, Finset.mem_univ, true_and] at this
        rw [add_zero, sub_zero, sub_eq_zero]
        exact this
      have hm2 : ∀ z ∈ A2, f2 z ∈ Bad ∧ z.1 ∈ H ∧ z.2 ∉ H ∧ z.2 + z.1 ∉ H := by
        intro z hz
        simp only [A2, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨?_, hz.1, hz.2.1, hz.2.2⟩
        simp only [f2, hBad, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Ne, hgood, (hts _).mp hz.2.1, (hts _).mp hz.2.2]
        have := hz.1
        simp only [hH, Finset.mem_filter, Finset.mem_univ, true_and] at this
        rw [zero_add, sub_zero, sub_eq_zero]
        exact this
      have hm3 : ∀ z ∈ A3, f3 z ∈ Bad ∧ z.1 ∈ H ∧ z.2 ∉ H ∧ z.1 - z.2 ∉ H := by
        intro z hz
        simp only [A3, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨?_, hz.1, hz.2.1, hz.2.2⟩
        simp only [f3, hBad, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Ne, hgood, (hts _).mp hz.2.1, (hts _).mp hz.2.2, add_sub_cancel]
        have := hz.1
        simp only [hH, Finset.mem_filter, Finset.mem_univ, true_and] at this
        rw [zero_add, zero_sub, neg_eq_zero, sub_eq_zero]
        exact this
      have hd12 : Disjoint (A1.image f1) (A2.image f2) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨z2, hz2, he⟩ := Finset.mem_image.mp hp2
        have a := hm1 z1 hz1
        have b := hm2 z2 hz2
        simp only [f1, f2, Prod.mk.injEq] at he
        exact a.2.2.1 (he.2 ▸ b.2.1)
      have hd3 : Disjoint (A1.image f1 ∪ A2.image f2) (A3.image f3) := by
        rw [Finset.disjoint_left]
        intro p hp hp3
        obtain ⟨z3, hz3, rfl⟩ := Finset.mem_image.mp hp3
        have c3 := hm3 z3 hz3
        rcases Finset.mem_union.mp hp with hp | hp
        · obtain ⟨z1, hz1, he⟩ := Finset.mem_image.mp hp
          have a := hm1 z1 hz1
          simp only [f1, f3, Prod.mk.injEq] at he
          exact c3.2.2.1 (he.1 ▸ a.2.1)
        · obtain ⟨z2, hz2, he⟩ := Finset.mem_image.mp hp
          have b := hm2 z2 hz2
          simp only [f2, f3, Prod.mk.injEq] at he
          apply b.2.2.2
          rw [he.1, he.2]
          simpa using c3.2.1
      have hsub : (A1.image f1 ∪ A2.image f2) ∪ A3.image f3 ⊆ Bad := by
        intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_union.mp hp with hp | hp
          · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp; exact (hm1 z hz).1
          · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp; exact (hm2 z hz).1
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp; exact (hm3 z hz).1
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd12,
        Finset.card_image_of_injOn hi1, Finset.card_image_of_injOn hi2,
        Finset.card_image_of_injOn hi3] at this
      exact this
    have hlow : ∀ (A : Finset (Σ _ : G, G)) (F : G → Finset G), A = H.sigma F →
        (∀ x ∈ H, N ≤ (F x).card + 2 * H.card) → N * H.card ≤ A.card + 2 * H.card * H.card := by
      intro A F hA hF
      rw [hA, Finset.card_sigma]
      have : ∑ x ∈ H, N ≤ ∑ x ∈ H, ((F x).card + 2 * H.card) := Finset.sum_le_sum hF
      rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at this
      nlinarith
    have l1 := hlow A1 _ rfl (fun x _ => havoid H (Equiv.addLeft x))
    have l2 := hlow A2 _ rfl (fun y _ => by
      have := havoid H (Equiv.addRight y)
      convert this using 3
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      first
        | exact Iff.rfl
        | exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, fun h => (Finset.mem_filter.mp h).2⟩
        | simp)
    have l3 := hlow A3 _ rfl (fun z _ => by
      have := havoid H (Equiv.subLeft z)
      convert this using 3
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      first
        | exact Iff.rfl
        | exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, fun h => (Finset.mem_filter.mp h).2⟩
        | simp)
    nlinarith
