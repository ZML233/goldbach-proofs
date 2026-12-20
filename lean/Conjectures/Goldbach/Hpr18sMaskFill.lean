import Mathlib

private def mfDegL (A : Finset (ℕ × ℕ)) (i : ℕ) : ℕ :=
  (A.filter (fun p => p.1 = i)).card

private def mfDegR (A : Finset (ℕ × ℕ)) (x : ℕ) : ℕ :=
  (A.filter (fun p => p.2 = x)).card

private def mfValid (T X : Finset ℕ) (d c : ℕ → ℕ) (E A : Finset (ℕ × ℕ)) : Prop :=
  A ⊆ E ∧ (∀ i ∈ T, mfDegL A i ≤ d i) ∧ (∀ x ∈ X, mfDegR A x ≤ c x)

private def mfReachL (T X : Finset ℕ) (d : ℕ → ℕ) (E A : Finset (ℕ × ℕ)) :
    ℕ → ℕ → Prop
  | 0, i => i ∈ T ∧ mfDegL A i < d i
  | k + 1, i =>
      i ∈ T ∧ ∃ x ∈ X,
        (∃ i0 ∈ T, mfReachL T X d E A k i0 ∧ (i0, x) ∈ E \ A) ∧
        (i, x) ∈ A

private def mfReachR (T X : Finset ℕ) (d : ℕ → ℕ) (E A : Finset (ℕ × ℕ))
    (k x : ℕ) : Prop :=
  x ∈ X ∧ ∃ i ∈ T, mfReachL T X d E A k i ∧ (i, x) ∈ E \ A

private lemma mfDegL_insert {A : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {i : ℕ} (hp : p ∉ A) :
    mfDegL (insert p A) i = mfDegL A i + if p.1 = i then 1 else 0 := by
  classical
  simp only [mfDegL, Finset.filter_insert]
  by_cases h : p.1 = i
  · simp only [h, ↓reduceIte]
    have hnot : p ∉ A.filter (fun q => q.1 = i) := fun hm => hp (Finset.mem_filter.mp hm).1
    rw [Finset.card_insert_of_notMem hnot]
  · simp only [h, ↓reduceIte, Nat.add_zero]

private lemma mfDegR_insert {A : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {x : ℕ} (hp : p ∉ A) :
    mfDegR (insert p A) x = mfDegR A x + if p.2 = x then 1 else 0 := by
  classical
  simp only [mfDegR, Finset.filter_insert]
  by_cases h : p.2 = x
  · simp only [h, ↓reduceIte]
    have hnot : p ∉ A.filter (fun q => q.2 = x) := fun hm => hp (Finset.mem_filter.mp hm).1
    rw [Finset.card_insert_of_notMem hnot]
  · simp only [h, ↓reduceIte, Nat.add_zero]

private lemma mfDegL_erase {A : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {i : ℕ} (hp : p ∈ A) :
    mfDegL (A.erase p) i + (if p.1 = i then 1 else 0) = mfDegL A i := by
  classical
  have h1 := mfDegL_insert (A := A.erase p) (p := p) (i := i) (Finset.notMem_erase p A)
  rw [Finset.insert_erase hp] at h1
  exact h1.symm

private lemma mfDegR_erase {A : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {x : ℕ} (hp : p ∈ A) :
    mfDegR (A.erase p) x + (if p.2 = x then 1 else 0) = mfDegR A x := by
  classical
  have h1 := mfDegR_insert (A := A.erase p) (p := p) (x := x) (Finset.notMem_erase p A)
  rw [Finset.insert_erase hp] at h1
  exact h1.symm

private lemma mf_augment {T X : Finset ℕ} {d c : ℕ → ℕ} {E : Finset (ℕ × ℕ)} :
    ∀ k : ℕ, ∀ A : Finset (ℕ × ℕ), mfValid T X d c E A →
      ∀ x : ℕ, mfReachR T X d E A k x → mfDegR A x < c x →
      ∃ A' : Finset (ℕ × ℕ), mfValid T X d c E A' ∧ A'.card = A.card + 1 := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro A hval x hRx hdx
      cases k with
      | zero =>
          obtain ⟨hx, i, hi, hL0, hp⟩ := hRx
          have hpE : (i, x) ∈ E := (Finset.mem_sdiff.mp hp).1
          have hpA : (i, x) ∉ A := (Finset.mem_sdiff.mp hp).2
          refine ⟨insert (i, x) A, ?_, Finset.card_insert_of_notMem hpA⟩
          refine ⟨Finset.insert_subset_iff.mpr ⟨hpE, hval.1⟩, ?_, ?_⟩
          · intro u hu
            rw [mfDegL_insert hpA]
            by_cases h : i = u
            · subst h
              have := hL0.2
              simp only [↓reduceIte]
              omega
            · simp only [h, ↓reduceIte, Nat.add_zero]
              exact hval.2.1 u hu
          · intro v hv
            rw [mfDegR_insert hpA]
            by_cases h : x = v
            · subst h
              simp only [↓reduceIte]
              omega
            · simp only [h, ↓reduceIte, Nat.add_zero]
              exact hval.2.2 v hv
      | succ k =>
          by_cases h_early : ∃ j < k + 1, mfReachR T X d E A j x
          · obtain ⟨j, hjlt, hRj⟩ := h_early
            exact ih j hjlt A hval x hRj hdx
          · obtain ⟨hx, i, hi, hLsucc, hp1⟩ := hRx
            obtain ⟨_, x', hx', ⟨i0, hi0, hLk, hp0⟩, hp2⟩ := hLsucc
            have hRx'k : mfReachR T X d E A k x' := ⟨hx', i0, hi0, hLk, hp0⟩
            by_cases hxx' : x' = x
            · rw [hxx'] at hRx'k
              exact ih k (Nat.lt_succ_self k) A hval x hRx'k hdx
            · have hp1E : (i, x) ∈ E := (Finset.mem_sdiff.mp hp1).1
              have hp1A : (i, x) ∉ A := (Finset.mem_sdiff.mp hp1).2
              have hp1_not_erase : (i, x) ∉ A.erase (i, x') :=
                fun h => hp1A (Finset.mem_of_mem_erase h)
              set A1 : Finset (ℕ × ℕ) := insert (i, x) (A.erase (i, x'))
              have hA1_card : A1.card = A.card := by
                rw [Finset.card_insert_of_notMem hp1_not_erase, Finset.card_erase_of_mem hp2]
                have hpos : 0 < A.card := Finset.card_pos.mpr ⟨(i, x'), hp2⟩
                omega
              have hdegL1 : ∀ u, mfDegL A1 u = mfDegL A u := by
                intro u
                have he := mfDegL_erase (i := u) hp2
                have hi' := mfDegL_insert (i := u) hp1_not_erase
                change mfDegL (insert (i, x) (A.erase (i, x'))) u = _
                dsimp only at he hi'
                omega
              have hdegR1 : ∀ v,
                  mfDegR A1 v + (if x' = v then 1 else 0) =
                    mfDegR A v + (if x = v then 1 else 0) := by
                intro v
                have he := mfDegR_erase (x := v) hp2
                have hi' := mfDegR_insert (x := v) hp1_not_erase
                change mfDegR (insert (i, x) (A.erase (i, x'))) v + _ = _
                dsimp only at he hi'
                omega
              have hval1 : mfValid T X d c E A1 := by
                refine ⟨Finset.insert_subset_iff.mpr
                  ⟨hp1E, (Finset.erase_subset (i, x') A).trans hval.1⟩, ?_, ?_⟩
                · intro u hu
                  rw [hdegL1 u]
                  exact hval.2.1 u hu
                · intro v hv
                  have h1 := hdegR1 v
                  have h2 := hval.2.2 v hv
                  by_cases hvx : x = v
                  · rw [← hvx] at h1 ⊢
                    simp only [hxx', ↓reduceIte] at h1
                    omega
                  · simp only [hvx, ↓reduceIte] at h1
                    split_ifs at h1 <;> omega
              have hdx1 : mfDegR A1 x' < c x' := by
                have h1 := hdegR1 x'
                have h2 := hval.2.2 x' hx'
                have hne_sym : x ≠ x' := fun h => hxx' h.symm
                simp only [hne_sym, ↓reduceIte] at h1
                omega
              have hex_x' : ∃ j, mfReachR T X d E A j x' := ⟨k, hRx'k⟩
              set j0 : ℕ := Nat.find hex_x'
              have hj0_le : j0 ≤ k := Nat.find_min' hex_x' hRx'k
              have hj0_reach : mfReachR T X d E A j0 x' := Nat.find_spec hex_x'
              have hno_x' : ∀ j < j0, ¬ mfReachR T X d E A j x' :=
                fun j hj => Nat.find_min hex_x' hj
              have hno_x : ∀ j ≤ j0, ¬ mfReachR T X d E A j x :=
                fun j hj hR => h_early ⟨j, by omega, hR⟩
              have htransfer : ∀ j ≤ j0,
                  (∀ u, mfReachL T X d E A j u → mfReachL T X d E A1 j u) ∧
                  (∀ v, mfReachR T X d E A j v → mfReachR T X d E A1 j v) := by
                intro j
                induction j with
                | zero =>
                    intro hj0
                    have hL : ∀ u, mfReachL T X d E A 0 u → mfReachL T X d E A1 0 u := by
                      intro u hu
                      exact ⟨hu.1, by rw [hdegL1 u]; exact hu.2⟩
                    refine ⟨hL, ?_⟩
                    intro v hv
                    obtain ⟨hvX, u, huT, hLu, hq⟩ := hv
                    have hqne1 : (u, v) ≠ (i, x) := by
                      intro heq
                      have hvx : v = x := congrArg Prod.snd heq
                      exact hno_x 0 hj0 (hvx ▸ ⟨hvX, u, huT, hLu, hq⟩)
                    have hqA1 : (u, v) ∈ E \ A1 := by
                      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1, ?_⟩
                      intro hmem
                      rcases Finset.mem_insert.mp hmem with h1 | h2
                      · exact hqne1 h1
                      · exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_of_mem_erase h2)
                    exact ⟨hvX, u, huT, hL u hLu, hqA1⟩
                | succ j ihj =>
                    intro hj_le
                    have ⟨ihL, ihR⟩ := ihj (by omega)
                    have hL : ∀ u, mfReachL T X d E A (j + 1) u →
                        mfReachL T X d E A1 (j + 1) u := by
                      intro u hu
                      obtain ⟨huT, v, hvX, ⟨r1, hr1, hLj, hq⟩, hz⟩ := hu
                      have hRvA : mfReachR T X d E A j v := ⟨hvX, r1, hr1, hLj, hq⟩
                      have hRv1 : mfReachR T X d E A1 j v := ihR v hRvA
                      have hzne2 : (u, v) ≠ (i, x') := by
                        intro heq
                        have hvx' : v = x' := congrArg Prod.snd heq
                        exact hno_x' j (by omega) (hvx' ▸ hRvA)
                      have hzA1 : (u, v) ∈ A1 :=
                        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzne2, hz⟩)
                      exact ⟨huT, v, hvX, hRv1.2, hzA1⟩
                    refine ⟨hL, ?_⟩
                    intro v hv
                    obtain ⟨hvX, u, huT, hLu, hq⟩ := hv
                    have hqne1 : (u, v) ≠ (i, x) := by
                      intro heq
                      have hvx : v = x := congrArg Prod.snd heq
                      exact hno_x (j + 1) hj_le (hvx ▸ ⟨hvX, u, huT, hLu, hq⟩)
                    have hqA1 : (u, v) ∈ E \ A1 := by
                      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1, ?_⟩
                      intro hmem
                      rcases Finset.mem_insert.mp hmem with h1 | h2
                      · exact hqne1 h1
                      · exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_of_mem_erase h2)
                    exact ⟨hvX, u, huT, hL u hLu, hqA1⟩
              have hRx'1 : mfReachR T X d E A1 j0 x' := (htransfer j0 le_rfl).2 x' hj0_reach
              obtain ⟨A', hval', hcard'⟩ := ih j0 (by omega) A1 hval1 x' hRx'1 hdx1
              exact ⟨A', hval', by omega⟩

private lemma mf_sum_degL (B : Finset (ℕ × ℕ)) (S : Finset ℕ) :
    (∑ i ∈ S, mfDegL B i) = (B.filter (fun p => p.1 ∈ S)).card := by
  classical
  rw [Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
      (s := B.filter (fun p => p.1 ∈ S)) (t := S)
      (fun p hp => (Finset.mem_filter.mp hp).2)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.card_eq_sum_ones]
  unfold mfDegL
  congr 1
  ext p
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hp, h1⟩ => ⟨⟨hp, h1 ▸ hi⟩, h1⟩, fun ⟨⟨hp, _⟩, h1⟩ => ⟨hp, h1⟩⟩

private lemma mf_sum_degR (B : Finset (ℕ × ℕ)) (S : Finset ℕ) :
    (∑ x ∈ S, mfDegR B x) = (B.filter (fun p => p.2 ∈ S)).card := by
  classical
  rw [Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd)
      (s := B.filter (fun p => p.2 ∈ S)) (t := S)
      (fun p hp => (Finset.mem_filter.mp hp).2)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.card_eq_sum_ones]
  unfold mfDegR
  congr 1
  ext p
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hp, h2⟩ => ⟨⟨hp, h2 ▸ hx⟩, h2⟩, fun ⟨⟨hp, _⟩, h2⟩ => ⟨hp, h2⟩⟩

private lemma mf_weak_duality_and_cs {T X : Finset ℕ} {d c : ℕ → ℕ} {E : Finset (ℕ × ℕ)}
    (hE : E ⊆ T ×ˢ X) {I J : Finset ℕ} (hI : I ⊆ T) (hJ : J ⊆ X)
    {B : Finset (ℕ × ℕ)} (hBE : B ⊆ E) (hBok : mfValid T X d c E B) :
    B.card ≤ (∑ i ∈ T \ I, d i) + (∑ x ∈ J, c x) + (E ∩ (I ×ˢ (X \ J))).card ∧
    (B.card = (∑ i ∈ T \ I, d i) + (∑ x ∈ J, c x) + (E ∩ (I ×ˢ (X \ J))).card ↔
      (∀ i ∈ T \ I, mfDegL B i = d i) ∧
      (∀ x ∈ J, mfDegR B x = c x) ∧
      E ∩ (I ×ˢ (X \ J)) ⊆ B ∧ Disjoint B ((T \ I) ×ˢ J)) := by
  classical
  have hB_TX : B ⊆ T ×ˢ X := hBE.trans hE
  let B00 := B ∩ ((T \ I) ×ˢ (X \ J))
  let B01 := B ∩ ((T \ I) ×ˢ J)
  let B10 := B ∩ (I ×ˢ (X \ J))
  let B11 := B ∩ (I ×ˢ J)
  have hd00_01 : Disjoint B00 B01 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have h1' := (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_inter.mp h1).2).2).2
    have h2' := (Finset.mem_product.mp (Finset.mem_inter.mp h2).2).2
    exact h1' h2'
  have hd01_11 : Disjoint B01 B11 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have h1' := (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_inter.mp h1).2).1).2
    have h2' := (Finset.mem_product.mp (Finset.mem_inter.mp h2).2).1
    exact h1' h2'
  have hd10_11 : Disjoint B10 B11 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have h1' := (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_inter.mp h1).2).2).2
    have h2' := (Finset.mem_product.mp (Finset.mem_inter.mp h2).2).2
    exact h1' h2'
  have hd0_1 : Disjoint (B00 ∪ B01) (B10 ∪ B11) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hp1 : p.1 ∉ I := by
      rcases Finset.mem_union.mp h1 with h | h <;>
        exact (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_inter.mp h).2).1).2
    have hp2 : p.1 ∈ I := by
      rcases Finset.mem_union.mp h2 with h | h <;>
        exact (Finset.mem_product.mp (Finset.mem_inter.mp h).2).1
    exact hp1 hp2
  have hunionB : (B00 ∪ B01) ∪ (B10 ∪ B11) = B := by
    ext p
    simp only [B00, B01, B10, B11, Finset.mem_union, Finset.mem_inter, Finset.mem_product,
      Finset.mem_sdiff]
    constructor
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | (⟨hp, _⟩ | ⟨hp, _⟩)) <;> exact hp
    · intro hp
      have hpTX := Finset.mem_product.mp (hB_TX hp)
      by_cases h1 : p.1 ∈ I <;> by_cases h2 : p.2 ∈ J <;> tauto
  have hB_card : B.card = B00.card + B01.card + B10.card + B11.card := by
    rw [← hunionB, Finset.card_union_of_disjoint hd0_1,
      Finset.card_union_of_disjoint hd00_01, Finset.card_union_of_disjoint hd10_11]
    omega
  have hL_eq : ∑ i ∈ T \ I, mfDegL B i = B00.card + B01.card := by
    rw [mf_sum_degL, ← Finset.card_union_of_disjoint hd00_01]
    congr 1
    ext p
    simp only [B00, B01, Finset.mem_filter, Finset.mem_union, Finset.mem_inter,
      Finset.mem_product, Finset.mem_sdiff]
    constructor
    · rintro ⟨hp, hpT, hpI⟩
      have hpX := (Finset.mem_product.mp (hB_TX hp)).2
      by_cases h2 : p.2 ∈ J <;> tauto
    · rintro (⟨hp, ⟨hpT, hpI⟩, _⟩ | ⟨hp, ⟨hpT, hpI⟩, _⟩) <;> exact ⟨hp, hpT, hpI⟩
  have hR_eq : ∑ x ∈ J, mfDegR B x = B01.card + B11.card := by
    rw [mf_sum_degR, ← Finset.card_union_of_disjoint hd01_11]
    congr 1
    ext p
    simp only [B01, B11, Finset.mem_filter, Finset.mem_union, Finset.mem_inter,
      Finset.mem_product, Finset.mem_sdiff]
    constructor
    · rintro ⟨hp, hpJ⟩
      have hpT := (Finset.mem_product.mp (hB_TX hp)).1
      by_cases h1 : p.1 ∈ I <;> tauto
    · rintro (⟨hp, _, hpJ⟩ | ⟨hp, _, hpJ⟩) <;> exact ⟨hp, hpJ⟩
  have hbalance : B.card + B01.card =
      (∑ i ∈ T \ I, mfDegL B i) + (∑ x ∈ J, mfDegR B x) + B10.card := by
    omega
  have hL_le : ∑ i ∈ T \ I, mfDegL B i ≤ ∑ i ∈ T \ I, d i :=
    Finset.sum_le_sum (fun i hi => hBok.2.1 i (Finset.mem_sdiff.mp hi).1)
  have hR_le : ∑ x ∈ J, mfDegR B x ≤ ∑ x ∈ J, c x :=
    Finset.sum_le_sum (fun x hx => hBok.2.2 x (hJ hx))
  have hB10_sub : B10 ⊆ E ∩ (I ×ˢ (X \ J)) :=
    Finset.inter_subset_inter_right hBE
  have hB10_le : B10.card ≤ (E ∩ (I ×ˢ (X \ J))).card := Finset.card_le_card hB10_sub
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq
    have hL_eq' : ∑ i ∈ T \ I, mfDegL B i = ∑ i ∈ T \ I, d i := by omega
    have hR_eq' : ∑ x ∈ J, mfDegR B x = ∑ x ∈ J, c x := by omega
    have hB10_eq : B10.card = (E ∩ (I ×ˢ (X \ J))).card := by omega
    have hB01_zero : B01.card = 0 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      have hle := hBok.2.1 i (Finset.mem_sdiff.mp hi).1
      by_contra hne
      have hlt : ∑ k ∈ T \ I, mfDegL B k < ∑ k ∈ T \ I, d k :=
        Finset.sum_lt_sum (fun k hk => hBok.2.1 k (Finset.mem_sdiff.mp hk).1) ⟨i, hi, by omega⟩
      omega
    · intro x hx
      have hle := hBok.2.2 x (hJ hx)
      by_contra hne
      have hlt : ∑ y ∈ J, mfDegR B y < ∑ y ∈ J, c y :=
        Finset.sum_lt_sum (fun y hy => hBok.2.2 y (hJ hy)) ⟨x, hx, by omega⟩
      omega
    · have hEq : B10 = E ∩ (I ×ˢ (X \ J)) :=
        Finset.eq_of_subset_of_card_le hB10_sub (by omega)
      rw [← hEq]
      exact Finset.inter_subset_left
    · exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hB01_zero)
  · rintro ⟨hL_all, hR_all, hsub_E, hdisj⟩
    have hL_eq' : ∑ i ∈ T \ I, mfDegL B i = ∑ i ∈ T \ I, d i :=
      Finset.sum_congr rfl (fun i hi => hL_all i hi)
    have hR_eq' : ∑ x ∈ J, mfDegR B x = ∑ x ∈ J, c x :=
      Finset.sum_congr rfl (fun x hx => hR_all x hx)
    have hB10_eq : B10 = E ∩ (I ×ˢ (X \ J)) := by
      refine Finset.Subset.antisymm hB10_sub ?_
      intro p hp
      exact Finset.mem_inter.mpr ⟨hsub_E hp, (Finset.mem_inter.mp hp).2⟩
    have hB01_empty : B01 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
    rw [hB01_empty, Finset.card_empty, hL_eq', hR_eq', hB10_eq] at hbalance
    omega

theorem Conjectures.Goldbach.Hpr18sMaskFill : (by
  classical
  exact
    ∀ (T X : Finset ℕ) (d c : ℕ → ℕ) (E : Finset (ℕ × ℕ)), E ⊆ T ×ˢ X →
      let ok := fun A : Finset (ℕ × ℕ) =>
        (∀ i ∈ T, (A.filter (fun p => p.1 = i)).card ≤ d i) ∧
        (∀ x ∈ X, (A.filter (fun p => p.2 = x)).card ≤ c x)
      let rect := fun (I J : Finset ℕ) => I ×ˢ (X \ J)
      let cost := fun (I J : Finset ℕ) => (∑ i ∈ T \ I, d i) + (∑ x ∈ J, c x) + (E ∩ rect I J).card

      ∃ A ⊆ E, ok A ∧ ∃ I ⊆ T, ∃ J ⊆ X, A.card = cost I J ∧
        ∀ B ⊆ E, ok B →
          ((∀ C ⊆ E, ok C → C.card ≤ B.card) ↔
           ((∀ i ∈ T \ I, (B.filter (fun p => p.1 = i)).card = d i) ∧
            (∀ x ∈ J, (B.filter (fun p => p.2 = x)).card = c x) ∧
            E ∩ rect I J ⊆ B ∧ Disjoint B ((T \ I) ×ˢ J)))) := by
  classical
  intro T X d c E hE ok rect cost
  let validSet : Finset (Finset (ℕ × ℕ)) :=
    E.powerset.filter (fun A => mfValid T X d c E A)
  have hempty_valid : mfValid T X d c E ∅ := by
    refine ⟨Finset.empty_subset E, ?_, ?_⟩
    · intro i _; simp [mfDegL]
    · intro x _; simp [mfDegR]
  have hvalid_ne : validSet.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset E), hempty_valid⟩⟩
  obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_max_image validSet Finset.card hvalid_ne
  have hAval : mfValid T X d c E A := (Finset.mem_filter.mp hAmem).2
  let I : Finset ℕ := T.filter (fun i => ∃ k, mfReachL T X d E A k i)
  let J : Finset ℕ := X.filter (fun x => ∃ k, mfReachR T X d E A k x)
  have hIT : I ⊆ T := Finset.filter_subset _ T
  have hJX : J ⊆ X := Finset.filter_subset _ X
  have hA_cs_L : ∀ i ∈ T \ I, mfDegL A i = d i := by
    intro i hi
    have hiT : i ∈ T := (Finset.mem_sdiff.mp hi).1
    have hiNotI : i ∉ I := (Finset.mem_sdiff.mp hi).2
    have hle : mfDegL A i ≤ d i := hAval.2.1 i hiT
    by_contra hne
    have hlt : mfDegL A i < d i := by omega
    exact hiNotI (Finset.mem_filter.mpr ⟨hiT, 0, hiT, hlt⟩)
  have hA_cs_R : ∀ x ∈ J, mfDegR A x = c x := by
    intro x hxJ
    have hxX : x ∈ X := (Finset.mem_filter.mp hxJ).1
    obtain ⟨k, hRk⟩ := (Finset.mem_filter.mp hxJ).2
    have hle : mfDegR A x ≤ c x := hAval.2.2 x hxX
    by_contra hne
    have hlt : mfDegR A x < c x := by omega
    obtain ⟨A', hA'val, hA'card⟩ := mf_augment k A hAval x hRk hlt
    have hA'mem : A' ∈ validSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA'val.1, hA'val⟩
    have hle_max := hAmax A' hA'mem
    omega
  have hA_cs_fwd : E ∩ (I ×ˢ (X \ J)) ⊆ A := by
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hpE, hpRect⟩
    rcases Finset.mem_product.mp hpRect with ⟨hpI, hpXJ⟩
    have hpX : p.2 ∈ X := (Finset.mem_sdiff.mp hpXJ).1
    have hpNotJ : p.2 ∉ J := (Finset.mem_sdiff.mp hpXJ).2
    by_contra hpNotA
    have hpT : p.1 ∈ T := (Finset.mem_filter.mp hpI).1
    obtain ⟨k, hLk⟩ := (Finset.mem_filter.mp hpI).2
    have hRk : mfReachR T X d E A k p.2 :=
      ⟨hpX, p.1, hpT, hLk, Finset.mem_sdiff.mpr ⟨hpE, hpNotA⟩⟩
    exact hpNotJ (Finset.mem_filter.mpr ⟨hpX, k, hRk⟩)
  have hA_cs_back : Disjoint A ((T \ I) ×ˢ J) := by
    rw [Finset.disjoint_left]
    intro p hpA hpBack
    rcases Finset.mem_product.mp hpBack with ⟨hpTI, hpJ⟩
    have hpT : p.1 ∈ T := (Finset.mem_sdiff.mp hpTI).1
    have hpNotI : p.1 ∉ I := (Finset.mem_sdiff.mp hpTI).2
    have hpX : p.2 ∈ X := (Finset.mem_filter.mp hpJ).1
    obtain ⟨k, hRk⟩ := (Finset.mem_filter.mp hpJ).2
    have hLsucc : mfReachL T X d E A (k + 1) p.1 :=
      ⟨hpT, p.2, hpX, hRk.2, hpA⟩
    exact hpNotI (Finset.mem_filter.mpr ⟨hpT, k + 1, hLsucc⟩)
  have hA_card : A.card = cost I J :=
    (mf_weak_duality_and_cs hE hIT hJX hAval.1 hAval).2.mpr
      ⟨hA_cs_L, hA_cs_R, hA_cs_fwd, hA_cs_back⟩
  refine ⟨A, hAval.1, hAval.2, I, hIT, J, hJX, hA_card, ?_⟩
  intro B hBE hBok
  have hBval : mfValid T X d c E B := ⟨hBE, hBok⟩
  have ⟨hBle, hBiff⟩ := mf_weak_duality_and_cs hE hIT hJX hBE hBval
  constructor
  · intro hBmax
    have hAle : A.card ≤ B.card := hBmax A hAval.1 hAval.2
    have hBeq : B.card = (∑ i ∈ T \ I, d i) + (∑ x ∈ J, c x) + (E ∩ (I ×ˢ (X \ J))).card := by
      dsimp only [cost, rect] at hA_card
      omega
    exact hBiff.mp hBeq
  · intro hcs C hCE hCok
    have hBeq : B.card = (∑ i ∈ T \ I, d i) + (∑ x ∈ J, c x) + (E ∩ (I ×ˢ (X \ J))).card :=
      hBiff.mpr hcs
    have hCle := (mf_weak_duality_and_cs hE hIT hJX hCE ⟨hCE, hCok⟩).1
    omega
