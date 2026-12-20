import Mathlib

theorem Conjectures.Goldbach.Hpg18aAnchorPattern : (by
  classical
  exact
    ∀ (A B T : Finset ℤ), (∀ a ∈ A, ∀ b ∈ B, a+b ∈ T) →
    ∀ k : ℕ,
    let r := fun x : ℤ => ((A ×ˢ B).filter (fun p => p.1 + p.2 = x)).card
    let D : Finset ℤ := ((A ×ˢ A).image (fun p => p.1 - p.2)).erase 0
    let W : Finset (Fin k ↪ ↥D) := Finset.univ
    (∑ x ∈ T, (r x).descFactorial (k+1)) =
      ∑ d ∈ W, (A.filter (fun a => ∀ i : Fin k, a + (d i).val ∈ A)).card *
        (B.filter (fun b => ∀ i : Fin k, b - (d i).val ∈ B)).card) := by
  classical
  intro A B T hT k
  dsimp only
  set D : Finset ℤ := ((A ×ˢ A).image (fun p => p.1 - p.2)).erase 0 with hD
  have hDne : ∀ t : ℤ, t ∈ D → t ≠ 0 := by
    intro t ht
    rw [hD] at ht
    exact (Finset.mem_erase.mp ht).1
  have hL : (∑ x ∈ T, ((A ×ˢ B).filter (fun p => p.1 + p.2 = x)).card.descFactorial (k+1))
      = Fintype.card (Σ x : ↥T, Fin (k+1) ↪ ↥((A ×ˢ B).filter (fun p => p.1 + p.2 = x.val))) := by
    rw [← Finset.sum_coe_sort (f := fun x : ℤ => ((A ×ˢ B).filter (fun p => p.1 + p.2 = x)).card.descFactorial (k+1))]
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro x _
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
  have hR : (∑ d : Fin k ↪ ↥D, (A.filter (fun a => ∀ i : Fin k, a + (d i).val ∈ A)).card *
        (B.filter (fun b => ∀ i : Fin k, b - (d i).val ∈ B)).card)
      = Fintype.card (Σ d : Fin k ↪ ↥D, ↥(A.filter (fun a => ∀ i : Fin k, a + (d i).val ∈ A)) ×
          ↥(B.filter (fun b => ∀ i : Fin k, b - (d i).val ∈ B))) := by
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro d _
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
  let L' := {f : Fin (k+1) ↪ ↥(A ×ˢ B) // ∀ j : Fin (k+1), (f j).val.1 + (f j).val.2 = (f 0).val.1 + (f 0).val.2}
  let R' := {q : (Fin k ↪ ↥D) × ↥A × ↥B // (∀ i : Fin k, q.2.1.val + (q.1 i).val ∈ A) ∧ (∀ i : Fin k, q.2.2.val - (q.1 i).val ∈ B)}
  have h1 : Fintype.card (Σ x : ↥T, Fin (k+1) ↪ ↥((A ×ˢ B).filter (fun p => p.1 + p.2 = x.val)))
      = Fintype.card L' := by
    let F : (Σ x : ↥T, Fin (k+1) ↪ ↥((A ×ˢ B).filter (fun p => p.1 + p.2 = x.val))) → L' := by
      rintro ⟨x, f⟩
      refine ⟨⟨fun j => ⟨(f j).val, ?_⟩, ?_⟩, ?_⟩
      · exact (Finset.mem_filter.mp (f j).property).1
      · intro i j hij
        exact f.injective (Subtype.ext (congrArg (fun t : ↥(A ×ˢ B) => t.val) hij))
      · intro j
        have hj := (Finset.mem_filter.mp (f j).property).2
        have h0 := (Finset.mem_filter.mp (f 0).property).2
        change (f j).val.1 + (f j).val.2 = (f 0).val.1 + (f 0).val.2
        omega
    have Finj : Function.Injective F := by
      rintro ⟨x1, f1⟩ ⟨x2, f2⟩ h
      have h0 : (f1 0).val = (f2 0).val := congrArg (fun q : L' => (q.1 0).val) h
      have hx1 : x1.val = (f1 0).val.1 + (f1 0).val.2 := ((Finset.mem_filter.mp (f1 0).property).2).symm
      have hx2 : x2.val = (f2 0).val.1 + (f2 0).val.2 := ((Finset.mem_filter.mp (f2 0).property).2).symm
      have hx : x1 = x2 := Subtype.ext (by rw [hx1, hx2, h0])
      cases hx
      have hfe : f1 = f2 := by
        apply Function.Embedding.ext
        intro j
        apply Subtype.ext
        have hFval : ((F ⟨x1, f1⟩).1 j).val = ((F ⟨x1, f2⟩).1 j).val :=
          congrArg (fun q : L' => (q.1 j).val) h
        have h1' : ((F ⟨x1, f1⟩).1 j).val = (f1 j).val := rfl
        have h2' : ((F ⟨x1, f2⟩).1 j).val = (f2 j).val := rfl
        exact h1'.symm.trans (hFval.trans h2')
      rw [hfe]
    have Fsurj : Function.Surjective F := by
      rintro ⟨g, hg⟩
      let x : ↥T := ⟨(g 0).val.1 + (g 0).val.2,
        hT (g 0).val.1 (Finset.mem_product.mp (g 0).property).1 (g 0).val.2
           (Finset.mem_product.mp (g 0).property).2⟩
      let f : Fin (k+1) ↪ ↥((A ×ˢ B).filter (fun p => p.1 + p.2 = x.val)) :=
        ⟨fun j => ⟨(g j).val, by
            rw [Finset.mem_filter]
            exact ⟨(g j).property, hg j⟩⟩,
         fun i j hij => g.injective (Subtype.ext (congrArg (fun t : ↥((A ×ˢ B).filter (fun p => p.1 + p.2 = x.val)) => t.val) hij))⟩
      refine ⟨⟨x, f⟩, ?_⟩
      apply Subtype.ext
      apply Function.Embedding.ext
      intro j
      apply Subtype.ext
      rfl
    exact Fintype.card_congr (Equiv.ofBijective F ⟨Finj, Fsurj⟩)
  have h2 : Fintype.card L' = Fintype.card R' := by
    let toFun : L' → R' := by
      rintro ⟨f, hf⟩
      have hmem : ∀ j : Fin (k+1), (f j).val.1 ∈ A ∧ (f j).val.2 ∈ B ∧
          (f j).val.1 + (f j).val.2 = (f 0).val.1 + (f 0).val.2 := by
        intro j
        have h := (f j).property
        rw [Finset.mem_product] at h
        exact ⟨h.1, h.2, hf j⟩
      have hDmem : ∀ i : Fin k, (f i.succ).val.1 - (f 0).val.1 ∈ D := by
        intro i
        rw [hD]
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro hz
          have hai : (f i.succ).val.1 = (f 0).val.1 := by omega
          have hbi : (f i.succ).val.2 = (f 0).val.2 := by
            have h1 := hf i.succ
            have h0 := hf 0
            omega
          have hfe : f i.succ = f 0 := Subtype.ext (Prod.ext hai hbi)
          exact (Fin.succ_ne_zero i) (f.injective hfe)
        · refine Finset.mem_image.mpr ⟨((f i.succ).val.1, (f 0).val.1), ?_, ?_⟩
          · rw [Finset.mem_product]
            exact ⟨(hmem i.succ).1, (hmem 0).1⟩
          · rfl
      let d : Fin k ↪ ↥D :=
        ⟨fun i => ⟨(f i.succ).val.1 - (f 0).val.1, hDmem i⟩,
         fun i j hij => by
           have hij' : (f i.succ).val.1 - (f 0).val.1 = (f j.succ).val.1 - (f 0).val.1 := by
             simpa using congrArg (fun t : ↥D => t.val) hij
           have hae : (f i.succ).val.1 = (f j.succ).val.1 := by omega
           have hbe : (f i.succ).val.2 = (f j.succ).val.2 := by
             have h1 := hf i.succ
             have h2 := hf j.succ
             omega
           exact Fin.succ_injective k (f.injective (Subtype.ext (Prod.ext hae hbe)))⟩
      refine ⟨(d, ⟨(f 0).val.1, (hmem 0).1⟩, ⟨(f 0).val.2, (hmem 0).2.1⟩), ?_, ?_⟩
      · intro i
        have hval : (d i).val = (f i.succ).val.1 - (f 0).val.1 := rfl
        have heq : (f 0).val.1 + (d i).val = (f i.succ).val.1 := by rw [hval]; ring
        rw [heq]
        exact (hmem i.succ).1
      · intro i
        have hval : (d i).val = (f i.succ).val.1 - (f 0).val.1 := rfl
        have heq : (f 0).val.2 - (d i).val = (f i.succ).val.2 := by
          rw [hval]
          have h1 := hf i.succ
          omega
        rw [heq]
        exact (hmem i.succ).2.1
    let invFun : R' → L' := by
      rintro ⟨⟨d, a, b⟩, hA, hB⟩
      let g : Fin (k+1) → ↥(A ×ˢ B) := fun j =>
        Fin.cases ⟨(a.val, b.val), Finset.mem_product.mpr ⟨a.property, b.property⟩⟩
          (fun i => ⟨(a.val + (d i).val, b.val - (d i).val), Finset.mem_product.mpr ⟨hA i, hB i⟩⟩) j
      have ginj : Function.Injective g := by
        intro j1 j2 h
        rcases Fin.eq_zero_or_eq_succ j1 with rfl | ⟨i, rfl⟩
        · rcases Fin.eq_zero_or_eq_succ j2 with rfl | ⟨i', rfl⟩
          · rfl
          · have h1 : a.val = a.val + (d i').val := by
              have := congrArg (fun t : ↥(A ×ˢ B) => t.val.1) h
              simpa [g, Fin.cases_zero, Fin.cases_succ] using this
            have hz : (d i').val = 0 := by omega
            exact absurd hz (hDne _ (d i').property)
        · rcases Fin.eq_zero_or_eq_succ j2 with rfl | ⟨i', rfl⟩
          · have h1 : a.val + (d i).val = a.val := by
              have := congrArg (fun t : ↥(A ×ˢ B) => t.val.1) h
              simpa [g, Fin.cases_zero, Fin.cases_succ] using this
            have hz : (d i).val = 0 := by omega
            exact absurd hz (hDne _ (d i).property)
          · have h1 : a.val + (d i).val = a.val + (d i').val := by
              have := congrArg (fun t : ↥(A ×ˢ B) => t.val.1) h
              simpa [g, Fin.cases_zero, Fin.cases_succ] using this
            have hde : (d i).val = (d i').val := by omega
            exact congrArg Fin.succ (d.injective (Subtype.ext hde))
      have hprop : ∀ j : Fin (k+1), (g j).val.1 + (g j).val.2 = (g 0).val.1 + (g 0).val.2 := by
        intro j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
        · rfl
        · simp only [g, Fin.cases_zero, Fin.cases_succ]
          ring
      exact ⟨⟨g, ginj⟩, hprop⟩
    have hleft : ∀ q : L', invFun (toFun q) = q := by
      rintro ⟨f, hf⟩
      apply Subtype.ext
      apply Function.Embedding.ext
      intro j
      apply Subtype.ext
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · change ((f 0).val.1, (f 0).val.2) = (f 0).val
        apply Prod.ext <;> rfl
      · change ((f 0).val.1 + ((f i.succ).val.1 - (f 0).val.1), (f 0).val.2 - ((f i.succ).val.1 - (f 0).val.1)) = (f i.succ).val
        apply Prod.ext
        · ring
        · have h1 := hf i.succ
          have h0 := hf 0
          omega
    have hright : ∀ r : R', toFun (invFun r) = r := by
      rintro ⟨⟨d, a, b⟩, hA, hB⟩
      apply Subtype.ext
      apply Prod.ext
      · apply Function.Embedding.ext
        intro i
        apply Subtype.ext
        change ((a.val + (d i).val) - a.val) = (d i).val
        ring
      · apply Prod.ext
        · apply Subtype.ext
          rfl
        · apply Subtype.ext
          rfl
    exact Fintype.card_congr ⟨toFun, invFun, hleft, hright⟩
  have h3 : Fintype.card R' = Fintype.card (Σ d : Fin k ↪ ↥D, ↥(A.filter (fun a => ∀ i : Fin k, a + (d i).val ∈ A)) ×
      ↥(B.filter (fun b => ∀ i : Fin k, b - (d i).val ∈ B))) := by
    let F : R' → (Σ d : Fin k ↪ ↥D, ↥(A.filter (fun a => ∀ i : Fin k, a + (d i).val ∈ A)) ×
        ↥(B.filter (fun b => ∀ i : Fin k, b - (d i).val ∈ B))) := by
      rintro ⟨⟨d, a, b⟩, hA, hB⟩
      exact ⟨d, (⟨a.val, Finset.mem_filter.mpr ⟨a.property, hA⟩⟩, ⟨b.val, Finset.mem_filter.mpr ⟨b.property, hB⟩⟩)⟩
    let G : (Σ d : Fin k ↪ ↥D, ↥(A.filter (fun a => ∀ i : Fin k, a + (d i).val ∈ A)) ×
        ↥(B.filter (fun b => ∀ i : Fin k, b - (d i).val ∈ B))) → R' := by
      rintro ⟨d, ⟨a, b⟩⟩
      exact ⟨(d, ⟨a.val, (Finset.mem_filter.mp a.property).1⟩, ⟨b.val, (Finset.mem_filter.mp b.property).1⟩),
        (Finset.mem_filter.mp a.property).2, (Finset.mem_filter.mp b.property).2⟩
    have hGF : ∀ r : (Σ d : Fin k ↪ ↥D, ↥(A.filter (fun a => ∀ i : Fin k, a + (d i).val ∈ A)) ×
        ↥(B.filter (fun b => ∀ i : Fin k, b - (d i).val ∈ B))), F (G r) = r := by
      rintro ⟨d, ⟨a, b⟩⟩
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)))
    have hFG : ∀ r : R', G (F r) = r := by
      rintro ⟨⟨d, a, b⟩, hA, hB⟩
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Prod.ext <;> (apply Subtype.ext; rfl)
    exact Fintype.card_congr ⟨F, G, hFG, hGF⟩
  rw [hL, hR, h1, h2, h3]
