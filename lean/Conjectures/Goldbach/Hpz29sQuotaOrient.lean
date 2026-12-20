import Mathlib

open scoped BigOperators

private abbrev OS := Finset ℕ

private theorem oswap (A B : OS) (a b : ℕ)
    (haA : a ∈ A) (haB : a ∉ B) (hbB : b ∈ B) (hbA : b ∉ A) :
    let A' := insert b (A.erase a)
    let B' := insert a (B.erase b)
    A'.card = A.card ∧ B'.card = B.card ∧
    A' ∪ B' = A ∪ B ∧ A' ∩ B' = A ∩ B ∧
    a ∈ B' \ A' ∧ b ∈ A' \ B' ∧
    insert a (A'.erase b) = A ∧ insert b (B'.erase a) = B := by
  have hab : a ≠ b := fun h => haB (h ▸ hbB)
  have hba : b ≠ a := Ne.symm hab
  have hbA' : b ∉ A.erase a := fun h => hbA (Finset.erase_subset _ _ h)
  have haB' : a ∉ B.erase b := fun h => haB (Finset.erase_subset _ _ h)
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Finset.card_insert_of_notMem hbA', Finset.card_erase_add_one haA]
  · rw [Finset.card_insert_of_notMem haB', Finset.card_erase_add_one hbB]
  · ext x
    by_cases hxa : x = a
    · subst x; simp [haA,haB,hab]
    · by_cases hxb : x = b
      · subst x; simp [hbB,hbA,hba]
      · simp [hxa,hxb,Finset.mem_erase]
  · ext x
    by_cases hxa : x = a
    · subst x; simp [haA,haB,hab,Finset.mem_erase]
    · by_cases hxb : x = b
      · subst x; simp [hbB,hbA,hba,Finset.mem_erase]
      · simp [hxa,hxb,Finset.mem_erase]
  · simp [hab,Finset.mem_erase]
  · simp [hba,Finset.mem_erase]
  · rw [Finset.erase_insert hbA',Finset.insert_erase haA]
  · rw [Finset.erase_insert haB',Finset.insert_erase hbB]

private theorem orient_calc (E M U H : OS) (k l : ℕ)
    (hM : M ⊆ E) (hH : Disjoint H M) :
    let D := ((E.powersetCard k) ×ˢ (E.powersetCard l)).filter
      (fun z => z.1 ∪ z.2 = U ∧ z.1 ∩ z.2 = H)
    (∑ z ∈ D, (z.1 ∩ M).card) * (l-H.card) =
      (∑ z ∈ D, (z.2 ∩ M).card) * (k-H.card) := by
  classical
  intro D
  let L := D.sigma (fun z => (z.1 ∩ M) ×ˢ (z.2 \ z.1))
  let R := D.sigma (fun z => (z.2 ∩ M) ×ˢ (z.1 \ z.2))
  let f : ((_ : OS × OS) × (ℕ × ℕ)) → ((_ : OS × OS) × (ℕ × ℕ)) :=
    fun ⟨(A,B), (a,b)⟩ => ⟨(insert b (A.erase a), insert a (B.erase b)), (a,b)⟩
  let g : ((_ : OS × OS) × (ℕ × ℕ)) → ((_ : OS × OS) × (ℕ × ℕ)) :=
    fun ⟨(A,B), (a,b)⟩ => ⟨(insert a (A.erase b), insert b (B.erase a)), (a,b)⟩
  have memD (A B : OS) : (A,B) ∈ D ↔
      (A ⊆ E ∧ A.card = k) ∧ (B ⊆ E ∧ B.card = l) ∧ A ∪ B = U ∧ A ∩ B = H := by
    change (A,B) ∈ ((E.powersetCard k) ×ˢ (E.powersetCard l)).filter _ ↔ _
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard, and_assoc]
  have ins {A : OS} {x y : ℕ} (hA : A ⊆ E) (hy : y ∈ E) :
      insert y (A.erase x) ⊆ E := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hy
    · exact hA (Finset.erase_subset _ _ ht)
  have left_data (A B : OS) (a b : ℕ) (h : ⟨(A,B),(a,b)⟩ ∈ L) :
      a ∈ A ∧ a ∈ M ∧ a ∉ B ∧ b ∈ B ∧ b ∉ A := by
    obtain ⟨hD,hab⟩ := Finset.mem_sigma.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨haA,haM⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbB,hbA⟩ := Finset.mem_sdiff.mp hb
    refine ⟨haA,haM,?_,hbB,hbA⟩
    intro haB
    apply Finset.disjoint_left.mp hH _ haM
    rw [← (memD A B |>.mp hD).2.2.2]
    exact Finset.mem_inter.mpr ⟨haA,haB⟩
  have right_data (A B : OS) (a b : ℕ) (h : ⟨(A,B),(a,b)⟩ ∈ R) :
      a ∈ B ∧ a ∈ M ∧ a ∉ A ∧ b ∈ A ∧ b ∉ B := by
    obtain ⟨hD,hab⟩ := Finset.mem_sigma.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨haB,haM⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbA,hbB⟩ := Finset.mem_sdiff.mp hb
    refine ⟨haB,haM,?_,hbA,hbB⟩
    intro haA
    apply Finset.disjoint_left.mp hH _ haM
    rw [← (memD A B |>.mp hD).2.2.2]
    exact Finset.mem_inter.mpr ⟨haA,haB⟩
  have card : L.card = R.card := by
    apply Finset.card_bij' (fun t _ => f t) (fun t _ => g t)
    · rintro ⟨⟨A,B⟩,a,b⟩ h
      obtain ⟨haA,haM,haB,hbB,hbA⟩ := left_data A B a b h
      obtain ⟨⟨hAE,hAk⟩,⟨hBE,hBl⟩,hu,hh⟩ := (memD A B).mp (Finset.mem_sigma.mp h).1
      obtain ⟨hka,hkb,hU,hI,ham,hbm,_,_⟩ := oswap A B a b haA haB hbB hbA
      apply Finset.mem_sigma.mpr
      refine ⟨(memD _ _).mpr ⟨⟨ins hAE (hBE hbB),hka.trans hAk⟩,
        ⟨ins hBE (hM haM),hkb.trans hBl⟩,hU.trans hu,hI.trans hh⟩,
        Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ham).1,haM⟩,hbm⟩⟩
    · rintro ⟨⟨A,B⟩,a,b⟩ h
      obtain ⟨haB,haM,haA,hbA,hbB⟩ := right_data A B a b h
      obtain ⟨⟨hAE,hAk⟩,⟨hBE,hBl⟩,hu,hh⟩ := (memD A B).mp (Finset.mem_sigma.mp h).1
      obtain ⟨hkb,hka,hU,hI,ham,hbm,_,_⟩ := oswap B A a b haB haA hbA hbB
      apply Finset.mem_sigma.mpr
      refine ⟨(memD _ _).mpr ⟨⟨ins hAE (hM haM),hka.trans hAk⟩,
        ⟨ins hBE (hAE hbA),hkb.trans hBl⟩,?_,?_⟩,
        Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ham).1,haM⟩,hbm⟩⟩
      · simpa only [Finset.union_comm] using hU.trans (by simpa [Finset.union_comm] using hu)
      · simpa only [Finset.inter_comm] using hI.trans (by simpa [Finset.inter_comm] using hh)
    · rintro ⟨⟨A,B⟩,a,b⟩ h
      obtain ⟨haA,_,haB,hbB,hbA⟩ := left_data A B a b h
      obtain ⟨_,_,_,_,_,_,heA,heB⟩ := oswap A B a b haA haB hbB hbA
      dsimp [f,g]
      rw [heA,heB]
    · rintro ⟨⟨A,B⟩,a,b⟩ h
      obtain ⟨haB,_,haA,hbA,hbB⟩ := right_data A B a b h
      obtain ⟨_,_,_,_,_,_,heB,heA⟩ := oswap B A a b haB haA hbA hbB
      dsimp [f,g]
      rw [heA,heB]
  have left_card : L.card = (∑ z ∈ D, (z.1 ∩ M).card) * (l-H.card) := by
    rw [Finset.card_sigma, Finset.sum_mul]
    apply Finset.sum_congr rfl
    rintro ⟨A,B⟩ hz
    obtain ⟨_,⟨_,hB⟩,_,hh⟩ := (memD A B).mp hz
    rw [Finset.card_product, Finset.card_sdiff, hh,hB]
  have right_card : R.card = (∑ z ∈ D, (z.2 ∩ M).card) * (k-H.card) := by
    rw [Finset.card_sigma, Finset.sum_mul]
    apply Finset.sum_congr rfl
    rintro ⟨A,B⟩ hz
    obtain ⟨⟨_,hA⟩,_,_,hh⟩ := (memD A B).mp hz
    rw [Finset.card_product, Finset.card_sdiff, Finset.inter_comm B A, hh,hA]
  exact left_card.symm.trans (card.trans right_card)

theorem Conjectures.Goldbach.Hpz29sQuotaOrient : (by
  classical
  exact
    ∀ (E M U H : Finset ℕ) (k l : ℕ), M ⊆ E → Disjoint H M →
      let D := ((E.powersetCard k) ×ˢ (E.powersetCard l)).filter
        (fun z => z.1 ∪ z.2 = U ∧ z.1 ∩ z.2 = H)
      (∑ z ∈ D, (z.1 ∩ M).card) * (l-H.card) =
        (∑ z ∈ D, (z.2 ∩ M).card) * (k-H.card)) := orient_calc
