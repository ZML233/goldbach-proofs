import Mathlib


set_option maxHeartbeats 600000 in
theorem Conjectures.Goldbach.Hpz30vCutProfile : (by
  classical
  exact
    ∀ (A B P Q M : Finset ℕ),
      let sums := fun U V : Finset ℕ => (U ×ˢ V).image (fun z => z.1 + z.2)
      Disjoint M (sums A B) →
      Disjoint A P → Disjoint B Q →
      let E : ℕ → Finset (ℕ × ℕ) := fun t : ℕ => ((A ∪ P) ×ˢ (B ∪ Q)).filter (fun z => z.1 + z.2 = t)
      let cuts : ℕ → Finset (Finset ℕ × Finset ℕ) := fun t : ℕ => (P.powerset ×ˢ Q.powerset).filter (fun z : Finset ℕ × Finset ℕ =>
        ∀ e : ℕ × ℕ, e ∈ E t → (e.1 ∈ z.1 ∨ e.2 ∈ z.2) ∧ ¬ (e.1 ∈ z.1 ∧ e.2 ∈ z.2))
      ∀ t ∈ M, ∀ x y : ℕ,
      let D := (E t).filter (fun e => e.1 ∈ P ∧ e.2 ∈ Q)
      let K := (cuts t).filter (fun z : Finset ℕ × Finset ℕ =>
        z.1 ⊆ (E t).image Prod.fst ∧ z.2 ⊆ (E t).image Prod.snd)
      (∑ z ∈ K, x^z.1.card * y^z.2.card) =
        x^((E t).filter (fun e => e.2 ∈ B)).card *
        y^((E t).filter (fun e => e.1 ∈ A)).card * (x+y)^D.card) := by
  classical
  intro A B P Q M sums hM hAP hBQ E cuts t ht x y D K
  let F := E t
  let FL := F.filter (fun e => e.2 ∈ B)
  let FR := F.filter (fun e => e.1 ∈ A)
  have hfst : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
    intro a ha b hb h
    have h₁ := (Finset.mem_filter.mp ha).2
    have h₂ := (Finset.mem_filter.mp hb).2
    exact Prod.ext h (by omega)
  have hsnd : Set.InjOn Prod.snd (F : Set (ℕ × ℕ)) := by
    intro a ha b hb h
    have h₁ := (Finset.mem_filter.mp ha).2
    have h₂ := (Finset.mem_filter.mp hb).2
    exact Prod.ext (by omega) h
  have hFl : FL ⊆ F := Finset.filter_subset _ _
  have hFr : FR ⊆ F := Finset.filter_subset _ _
  have hD : D ⊆ F := Finset.filter_subset _ _
  have hparts (e : ℕ × ℕ) (he : e ∈ F) :
      e ∈ FL ∨ e ∈ FR ∨ e ∈ D := by
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    rcases Finset.mem_union.mp hq with hB | hQ
    · exact Or.inl (Finset.mem_filter.mpr ⟨he, hB⟩)
    · rcases Finset.mem_union.mp hp with hA | hP
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨he, hA⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨he, hP, hQ⟩))
  have hLR : Disjoint FL FR := by
    apply Finset.disjoint_left.mpr
    intro e hl hr
    have hB := (Finset.mem_filter.mp hl).2
    have hA := (Finset.mem_filter.mp hr).2
    exact (Finset.disjoint_left.mp hM) ht
      (Finset.mem_image.mpr
        ⟨e, Finset.mem_product.mpr ⟨hA,hB⟩, (Finset.mem_filter.mp (hFl hl)).2⟩)
  have hLD : Disjoint FL D := Finset.disjoint_left.mpr fun _ hl hd =>
    (Finset.disjoint_left.mp hBQ) (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hd).2.2
  have hRD : Disjoint FR D := Finset.disjoint_left.mpr fun _ hr hd =>
    (Finset.disjoint_left.mp hAP) (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hd).2.1
  have hPL (e : ℕ × ℕ) (he : e ∈ FL) : e.1 ∈ P := by
    have hf := (Finset.mem_product.mp (Finset.mem_filter.mp (hFl he)).1).1
    exact (Finset.mem_union.mp hf).resolve_left
      (fun h => (Finset.disjoint_left.mp hLR) he (Finset.mem_filter.mpr ⟨hFl he,h⟩))
  have hQR (e : ℕ × ℕ) (he : e ∈ FR) : e.2 ∈ Q := by
    have hf := (Finset.mem_product.mp (Finset.mem_filter.mp (hFr he)).1).2
    exact (Finset.mem_union.mp hf).resolve_left
      (fun h => (Finset.disjoint_left.mp hLR) (Finset.mem_filter.mpr ⟨hFr he,h⟩) he)
  have hmem₁ {W : Finset (ℕ × ℕ)} (hW : W ⊆ F) (e : ℕ × ℕ) (he : e ∈ F) :
      e.1 ∈ W.image Prod.fst ↔ e ∈ W := by
    constructor
    · intro h
      obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h
      exact hfst (hW ha) he heq ▸ ha
    · exact Finset.mem_image_of_mem _
  have hmem₂ {W : Finset (ℕ × ℕ)} (hW : W ⊆ F) (e : ℕ × ℕ) (he : e ∈ F) :
      e.2 ∈ W.image Prod.snd ↔ e ∈ W := by
    constructor
    · intro h
      obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h
      exact hsnd (hW ha) he heq ▸ ha
    · exact Finset.mem_image_of_mem _
  let L (J : Finset (ℕ × ℕ)) := FL ∪ J
  let R (J : Finset (ℕ × ℕ)) := FR ∪ (D \ J)
  let f (J : Finset (ℕ × ℕ)) := ((L J).image Prod.fst, (R J).image Prod.snd)
  have hLf (J : Finset (ℕ × ℕ)) (hJ : J ⊆ D) : L J ⊆ F :=
    Finset.union_subset hFl (hJ.trans hD)
  have hRf (J : Finset (ℕ × ℕ)) : R J ⊆ F :=
    Finset.union_subset hFr (Finset.sdiff_subset.trans hD)
  have hgood (J : Finset (ℕ × ℕ)) (hJ : J ⊆ D) : f J ∈ K := by
    have hl : (f J).1 ⊆ P := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      rcases Finset.mem_union.mp he with h | h
      · exact hPL e h
      · exact (Finset.mem_filter.mp (hJ h)).2.1
    have hr : (f J).2 ⊆ Q := by
      intro q hq
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
      rcases Finset.mem_union.mp he with h | h
      · exact hQR e h
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hl, Finset.mem_powerset.mpr hr⟩, ?_⟩, ?_⟩
    · intro e he
      change (e.1 ∈ (L J).image Prod.fst ∨ e.2 ∈ (R J).image Prod.snd) ∧
        ¬ (e.1 ∈ (L J).image Prod.fst ∧ e.2 ∈ (R J).image Prod.snd)
      rw [hmem₁ (hLf J hJ) e he, hmem₂ (hRf J) e he]
      simp only [L, R, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rcases hparts e he with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · by_cases heJ : e ∈ J
          · exact Or.inl (Or.inr heJ)
          · exact Or.inr (Or.inr ⟨h, heJ⟩)
      · rintro ⟨hL | hL, hR | ⟨hD', hn⟩⟩
        · exact (Finset.disjoint_left.mp hLR) hL hR
        · exact (Finset.disjoint_left.mp hLD) hL hD'
        · exact (Finset.disjoint_left.mp hRD) hR (hJ hL)
        · exact hn hL
    · exact ⟨Finset.image_subset_image (hLf J hJ), Finset.image_subset_image (hRf J)⟩
  have hrec (J : Finset (ℕ × ℕ)) (hJ : J ⊆ D) :
      J = D.filter (fun e => e.1 ∈ (f J).1) := by
    ext e
    constructor
    · intro he
      refine Finset.mem_filter.mpr ⟨hJ he, ?_⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ he)
    · intro he
      obtain ⟨heD, hl⟩ := Finset.mem_filter.mp he
      have hem := (hmem₁ (hLf J hJ) e (hD heD)).mp hl
      exact (Finset.mem_union.mp hem).resolve_left
        (fun h => (Finset.disjoint_left.mp hLD) h heD)
  have hI : Set.InjOn f (D.powerset : Set (Finset (ℕ × ℕ))) := by
    intro J hJ J' hJ' he
    calc
      J = D.filter (fun e => e.1 ∈ (f J).1) := hrec J (Finset.mem_powerset.mp hJ)
      _ = D.filter (fun e => e.1 ∈ (f J').1) := by rw [he]
      _ = J' := (hrec J' (Finset.mem_powerset.mp hJ')).symm
  have hImage : D.powerset.image f = K := by
    ext z
    constructor
    · intro hz
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hz
      exact hgood J (Finset.mem_powerset.mp hJ)
    · intro hz
      obtain ⟨hzC, hloc⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzPQ, hcut⟩ := Finset.mem_filter.mp hzC
      obtain ⟨hP, hQ⟩ := Finset.mem_product.mp hzPQ
      have hP' := Finset.mem_powerset.mp hP
      have hQ' := Finset.mem_powerset.mp hQ
      let J := D.filter (fun e => e.1 ∈ z.1)
      have hchoose (e : ℕ × ℕ) (he : e ∈ F) :
          (e.1 ∈ z.1 ↔ e ∈ L J) ∧ (e.2 ∈ z.2 ↔ e ∈ R J) := by
        have h₀ := hcut e he
        have h₁ := hparts e he
        have h₂ : e ∈ FL → e.2 ∉ z.2 := fun h hz =>
          (Finset.disjoint_left.mp hBQ) (Finset.mem_filter.mp h).2 (hQ' hz)
        have h₃ : e ∈ FR → e.1 ∉ z.1 := fun h hz =>
          (Finset.disjoint_left.mp hAP) (Finset.mem_filter.mp h).2 (hP' hz)
        have hJ' : e ∈ J ↔ e ∈ D ∧ e.1 ∈ z.1 := Finset.mem_filter
        simp only [L, R, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · constructor
          · intro hl
            rcases h₁ with hl' | hr' | hd
            · exact Or.inl hl'
            · exact (h₃ hr' hl).elim
            · exact Or.inr (hJ'.mpr ⟨hd, hl⟩)
          · rintro (hl | hj)
            · exact h₀.1.resolve_right (h₂ hl)
            · exact (hJ'.mp hj).2
        · constructor
          · intro hr
            rcases h₁ with hl' | hr' | hd
            · exact (h₂ hl' hr).elim
            · exact Or.inl hr'
            · exact Or.inr ⟨hd, fun hj => h₀.2 ⟨(hJ'.mp hj).2, hr⟩⟩
          · rintro (hr | ⟨hd, hnj⟩)
            · exact h₀.1.resolve_left (h₃ hr)
            · exact h₀.1.resolve_left (fun hl => hnj (hJ'.mpr ⟨hd, hl⟩))
      refine Finset.mem_image.mpr ⟨J, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
      have hJ : J ⊆ D := Finset.filter_subset _ _
      apply Prod.ext
      · ext a
        constructor
        · intro ha
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
          exact ((hchoose e (hLf J hJ he)).1).mpr he
        · intro ha
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (hloc.1 ha)
          exact Finset.mem_image_of_mem _ ((hchoose e he).1.mp ha)
      · ext a
        constructor
        · intro ha
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
          exact ((hchoose e (hRf J he)).2).mpr he
        · intro ha
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (hloc.2 ha)
          exact Finset.mem_image_of_mem _ ((hchoose e he).2.mp ha)
  have hCard₁ (J : Finset (ℕ × ℕ)) (hJ : J ⊆ D) : (f J).1.card = FL.card + J.card := by
    change ((L J).image Prod.fst).card = _
    rw [Finset.card_image_of_injOn (hfst.mono (hLf J hJ)), Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_right hJ hLD)]
  have hCard₂ (J : Finset (ℕ × ℕ)) : (f J).2.card = FR.card + (D \ J).card := by
    change ((R J).image Prod.snd).card = _
    rw [Finset.card_image_of_injOn (hsnd.mono (hRf J)), Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_right Finset.sdiff_subset hRD)]
  have hPow : (∑ J ∈ D.powerset, x ^ J.card * y ^ (D \ J).card) = (x+y)^D.card := by
    simpa only [Finset.prod_const] using (Finset.prod_add (fun _ => x) (fun _ => y) D).symm
  change (∑ z ∈ K, x ^ z.1.card * y ^ z.2.card) = x ^ FL.card * y ^ FR.card * (x+y)^D.card
  rw [← hImage, Finset.sum_image hI]
  calc
    _ = ∑ J ∈ D.powerset, (x ^ FL.card * y ^ FR.card) * (x ^ J.card * y ^ (D \ J).card) := by
      apply Finset.sum_congr rfl
      intro J hJ
      rw [hCard₁ J (Finset.mem_powerset.mp hJ), hCard₂ J, pow_add, pow_add]
      ac_rfl
    _ = _ := by rw [← Finset.mul_sum, hPow]

