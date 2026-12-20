import Mathlib

private lemma triangle_cross_even (t A : Finset ℕ) (ht : t.card = 3) :
    Even ((t.powersetCard 2).filter (fun e => (e ∩ A).card = 1)).card := by
  classical
  have hpart : t.card = (t ∩ A).card + (t \ A).card := (Finset.card_inter_add_card_sdiff t A).symm
  have hbij : ((t.powersetCard 2).filter (fun e => (e ∩ A).card = 1)).card =
      (t ∩ A).card * (t \ A).card := by
    rw [← Finset.card_product]
    apply Finset.card_bij (fun e _ =>
      ((e ∩ A).min' (by
        have h := (Finset.mem_filter.mp ‹_›).2
        exact Finset.card_pos.mp (by omega)),
       (e \ A).min' (by
        have hmem := Finset.mem_filter.mp ‹_›
        have he2 : e.card = 2 := (Finset.mem_powersetCard.mp hmem.1).2
        have hsplit := Finset.card_inter_add_card_sdiff e A
        exact Finset.card_pos.mp (by omega))))
    · intro e he
      have hmem := Finset.mem_filter.mp he
      have ht_sub : e ⊆ t := (Finset.mem_powersetCard.mp hmem.1).1
      have he2 : e.card = 2 := (Finset.mem_powersetCard.mp hmem.1).2
      have hsplit := Finset.card_inter_add_card_sdiff e A
      have hne1 : (e ∩ A).Nonempty := Finset.card_pos.mp (by omega)
      have hne2 : (e \ A).Nonempty := Finset.card_pos.mp (by omega)
      have hm1 := Finset.min'_mem (e ∩ A) hne1
      have hm2 := Finset.min'_mem (e \ A) hne2
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_inter.mpr ⟨ht_sub (Finset.mem_inter.mp hm1).1, (Finset.mem_inter.mp hm1).2⟩
      · exact Finset.mem_sdiff.mpr ⟨ht_sub (Finset.mem_sdiff.mp hm2).1, (Finset.mem_sdiff.mp hm2).2⟩
    · intro e₁ he₁ e₂ he₂ heq
      have hm₁ := Finset.mem_filter.mp he₁
      have hm₂ := Finset.mem_filter.mp he₂
      have he1_2 : e₁.card = 2 := (Finset.mem_powersetCard.mp hm₁.1).2
      have he2_2 : e₂.card = 2 := (Finset.mem_powersetCard.mp hm₂.1).2
      have hs1 := Finset.card_inter_add_card_sdiff e₁ A
      have hs2 := Finset.card_inter_add_card_sdiff e₂ A
      have hpair : ∀ (e : Finset ℕ) (he : e.card = 2) (h1 : (e ∩ A).card = 1),
          e = {(e ∩ A).min' (Finset.card_pos.mp (by omega)),
               (e \ A).min' (Finset.card_pos.mp (by have := Finset.card_inter_add_card_sdiff e A; omega))} := by
        intro e he h1
        have hsd : (e \ A).card = 1 := by have := Finset.card_inter_add_card_sdiff e A; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hsd
        have hmin_sing : ∀ (s : Finset ℕ) (hs : s.Nonempty) (a : ℕ), s = {a} → s.min' hs = a := by
          intro s hs a h; subst h; simp
        have hmin1 : (e ∩ A).min' (Finset.card_pos.mp (by omega)) = x := hmin_sing _ _ x hx
        have hmin2 : (e \ A).min' (Finset.card_pos.mp (by omega)) = y := hmin_sing _ _ y hy
        rw [hmin1, hmin2]
        have hu : (e ∩ A) ∪ (e \ A) = e := by
          ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        rw [← hu, hx, hy]
        ext z; simp
      rw [hpair e₁ he1_2 hm₁.2, hpair e₂ he2_2 hm₂.2]
      simp only [Prod.mk.injEq] at heq
      rw [heq.1, heq.2]
    · intro ⟨x, y⟩ hxy
      have ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      have ⟨hxt, hxA⟩ := Finset.mem_inter.mp hx
      have ⟨hyt, hyA⟩ := Finset.mem_sdiff.mp hy
      have hne : x ≠ y := fun h => hyA (h ▸ hxA)
      have hpair_inter : ({x, y} : Finset ℕ) ∩ A = {x} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hzA⟩
          · rfl
          · exact absurd hzA hyA
        · rintro rfl; exact ⟨Or.inl rfl, hxA⟩
      have hpair_sdiff : ({x, y} : Finset ℕ) \ A = {y} := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hzA⟩
          · exact absurd hxA hzA
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hyA⟩
      refine ⟨{x, y}, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hxt
          · rw [Finset.mem_singleton.mp hz']; exact hyt
        · rw [hpair_inter]; simp
      · have hmin_sing : ∀ (s : Finset ℕ) (hs : s.Nonempty) (a : ℕ), s = {a} → s.min' hs = a := by
          intro s hs a h; subst h; simp
        simp only [Prod.mk.injEq]
        exact ⟨hmin_sing _ _ x hpair_inter, hmin_sing _ _ y hpair_sdiff⟩
  rw [hbij]
  have hcases : (t ∩ A).card = 0 ∨ (t ∩ A).card = 1 ∨ (t ∩ A).card = 2 ∨ (t ∩ A).card = 3 := by omega
  rcases hcases with h | h | h | h
  · rw [h, zero_mul]; exact ⟨0, rfl⟩
  · have h2 : (t \ A).card = 2 := by omega
    rw [h, h2]; decide
  · have h2 : (t \ A).card = 1 := by omega
    rw [h, h2]; decide
  · have h2 : (t \ A).card = 0 := by omega
    rw [h, h2, mul_zero]; exact ⟨0, rfl⟩

theorem Conjectures.Goldbach.Hpz26vOddCuts : (by
  classical
  exact
    ∀ (E T : Finset (Finset ℕ)),
      (∀ e ∈ E, e.card = 2) →
      (∀ t ∈ T, t.card = 3 ∧ t.powersetCard 2 ⊆ E) →
      let edges := fun U : Finset (Finset ℕ) => U.biUnion (fun t => t.powersetCard 2)
      ∀ (C : Finset (Finset ℕ)) (d : ℕ),
      let cross := fun A : Finset ℕ => E.filter (fun e => (e ∩ A).card = 1)
      (∀ A ∈ C, Odd (cross A).card ∧
        ∀ e ∈ cross A, (T.filter (fun t => e ⊆ t)).card ≤ 1) →
      (∀ e ∈ E, (C.filter (fun A => e ∈ cross A)).card ≤ d) →
      ∀ U ⊆ T, C.card ≤ d * (E \ edges U).card) := by
  classical
  intro E T hE hT edges C d cross hC hdeg U hUT
  have hhit : ∀ A ∈ C, 1 ≤ ((E \ edges U).filter (fun e => e ∈ cross A)).card := by
    intro A hA
    have ⟨hodd, huniq⟩ := hC A hA
    have hcov_eq : (cross A ∩ edges U) =
        U.biUnion (fun t => (t.powersetCard 2).filter (fun e => (e ∩ A).card = 1)) := by
      ext e
      simp only [Finset.mem_inter, edges, Finset.mem_biUnion, Finset.mem_filter, cross]
      constructor
      · rintro ⟨⟨heE, he1⟩, ⟨t, htU, het⟩⟩
        exact ⟨t, htU, het, he1⟩
      · rintro ⟨t, htU, het, he1⟩
        exact ⟨⟨(hT t (hUT htU)).2 het, he1⟩, ⟨t, htU, het⟩⟩
    have hdisj : Set.PairwiseDisjoint (U : Set (Finset ℕ))
        (fun t => (t.powersetCard 2).filter (fun e => (e ∩ A).card = 1)) := by
      intro t₁ ht₁ t₂ ht₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have hm₁ := Finset.mem_filter.mp he₁
      have hm₂ := Finset.mem_filter.mp he₂
      have heE : e ∈ E := (hT t₁ (hUT ht₁)).2 hm₁.1
      have heCross : e ∈ cross A := Finset.mem_filter.mpr ⟨heE, hm₁.2⟩
      have hle1 := huniq e heCross
      have ht1_mem : t₁ ∈ T.filter (fun t => e ⊆ t) :=
        Finset.mem_filter.mpr ⟨hUT ht₁, (Finset.mem_powersetCard.mp hm₁.1).1⟩
      have ht2_mem : t₂ ∈ T.filter (fun t => e ⊆ t) :=
        Finset.mem_filter.mpr ⟨hUT ht₂, (Finset.mem_powersetCard.mp hm₂.1).1⟩
      exact hne (Finset.card_le_one.mp hle1 t₁ ht1_mem t₂ ht2_mem)
    have heven : Even (cross A ∩ edges U).card := by
      rw [hcov_eq, Finset.card_biUnion hdisj, Nat.even_iff]
      rw [Finset.sum_nat_mod]
      have h0 : ∀ t ∈ U, ((t.powersetCard 2).filter (fun e => (e ∩ A).card = 1)).card % 2 = 0 := by
        intro t htU
        exact Nat.even_iff.mp (triangle_cross_even t A (hT t (hUT htU)).1)
      rw [Finset.sum_eq_zero h0]; simp
    have hsplit : (cross A ∩ edges U).card + (cross A \ edges U).card = (cross A).card :=
      Finset.card_inter_add_card_sdiff (cross A) (edges U)
    have hpos : 0 < (cross A \ edges U).card := by
      rcases hodd with ⟨m, hm⟩
      rcases heven with ⟨k, hk⟩
      omega
    have heq_filt : (E \ edges U).filter (fun e => e ∈ cross A) = cross A \ edges U := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff, cross]
      tauto
    rw [heq_filt]
    omega
  have hdouble : ∑ A ∈ C, ((E \ edges U).filter (fun e => e ∈ cross A)).card =
      ∑ e ∈ E \ edges U, (C.filter (fun A => e ∈ cross A)).card := by
    calc ∑ A ∈ C, ((E \ edges U).filter (fun e => e ∈ cross A)).card
        = ∑ A ∈ C, ∑ e ∈ E \ edges U, if e ∈ cross A then 1 else 0 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ e ∈ E \ edges U, ∑ A ∈ C, if e ∈ cross A then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ E \ edges U, (C.filter (fun A => e ∈ cross A)).card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  calc C.card
      = ∑ _A ∈ C, 1 := by simp
    _ ≤ ∑ A ∈ C, ((E \ edges U).filter (fun e => e ∈ cross A)).card := Finset.sum_le_sum hhit
    _ = ∑ e ∈ E \ edges U, (C.filter (fun A => e ∈ cross A)).card := hdouble
    _ ≤ ∑ _e ∈ E \ edges U, d := Finset.sum_le_sum fun e he => hdeg e (Finset.mem_sdiff.mp he).1
    _ = d * (E \ edges U).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
