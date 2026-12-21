import Mathlib

def Hpz83sDepth_T {n : ℕ} (E : Fin n → Finset ℕ) (R : Finset (Fin n)) (f : Fin n → ℕ) :
    ℕ → Finset (Fin n)
  | 0 => R
  | k+1 => Hpz83sDepth_T E R f k ∪
      Finset.univ.filter (fun i => i ∉ R ∧ f i ∈ (Hpz83sDepth_T E R f k).biUnion E)

theorem Hpz83sDepth_T_succ {n : ℕ} (E : Fin n → Finset ℕ) (R : Finset (Fin n)) (f : Fin n → ℕ)
    (k : ℕ) : Hpz83sDepth_T E R f (k+1) = Hpz83sDepth_T E R f k ∪
      Finset.univ.filter (fun i => i ∉ R ∧ f i ∈ (Hpz83sDepth_T E R f k).biUnion E) := rfl

theorem Hpz83sDepth_T_update {n : ℕ} (E : Fin n → Finset ℕ) (R : Finset (Fin n)) (f : Fin n → ℕ)
    (i : Fin n) (y : ℕ) :
    ∀ j, i ∉ Hpz83sDepth_T E R f j →
      Hpz83sDepth_T E R f j ⊆ Hpz83sDepth_T E R (Function.update f i y) j := by
  intro j
  induction j with
  | zero => intro _ x hx; exact hx
  | succ j ih =>
    intro hi x hx
    rw [Hpz83sDepth_T_succ] at hi hx ⊢
    have hi' : i ∉ Hpz83sDepth_T E R f j := fun h => hi (Finset.mem_union_left _ h)
    have hsub := ih hi'
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ (hsub h)
    · apply Finset.mem_union_right
      have hxi : x ≠ i := by
        intro hxi
        rw [hxi] at h
        exact hi (Finset.mem_union_right _ h)
      rw [Finset.mem_filter] at h ⊢
      refine ⟨h.1, h.2.1, ?_⟩
      rw [Function.update_of_ne hxi]
      exact Finset.biUnion_subset_biUnion_of_subset_left _ hsub h.2.2

theorem Hpz83sDepth_path {n : ℕ} (E : Fin n → Finset ℕ) (R : Finset (Fin n)) (hR : R.card = 1) :
    ∀ (k : ℕ) (f : Fin n → ℕ),
      (∀ a b, a ∉ R → b ∉ R → f a = f b → a = b) →
      (∀ i, i ∉ R → f i ∈ E i) →
      ∀ i ∈ Hpz83sDepth_T E R f k, ∀ y ∈ E i, (∀ l, l ∉ R → f l ≠ y) →
      ∃ g : Fin n → ℕ, Function.Injective g ∧ (∀ i, g i ∈ E i) ∧
        ∃ D : Finset (Fin n), D.card ≤ k+1 ∧ ∀ j, (j ∈ R ∨ g j ≠ f j) → j ∈ D := by
  intro k
  induction k with
  | zero =>
    intro f hinj hmem i hi y hy hfree
    have hiR : i ∈ R := hi
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hR
    have hir : i = r := by rw [hr] at hiR; exact Finset.mem_singleton.mp hiR
    have hne : ∀ a, a ≠ i → a ∉ R := by
      intro a ha haR; rw [hr] at haR; exact ha (by rw [hir]; exact Finset.mem_singleton.mp haR)
    have hup : ∀ a, a ≠ i → Function.update f i y a = f a :=
      fun a ha => Function.update_of_ne ha _ _
    refine ⟨Function.update f i y, ?_, ?_, R, by omega, ?_⟩
    · intro a b hab
      by_cases ha : a = i
      · by_cases hb : b = i
        · rw [ha, hb]
        · rw [ha, Function.update_self, hup b hb] at hab
          exact absurd hab.symm (hfree b (hne b hb))
      · by_cases hb : b = i
        · rw [hb, Function.update_self, hup a ha] at hab
          exact absurd hab (hfree a (hne a ha))
        · rw [hup a ha, hup b hb] at hab
          exact hinj a b (hne a ha) (hne b hb) hab
    · intro j
      by_cases hj : j = i
      · rw [hj, Function.update_self]; exact hy
      · rw [hup j hj]; exact hmem j (hne j hj)
    · intro j hj
      rcases hj with hj | hj
      · exact hj
      · by_contra hjR
        have hji : j ≠ i := fun h => hjR (h ▸ hiR)
        exact hj (hup j hji)
  | succ k ih =>
    intro f hinj hmem i hi y hy hfree
    by_cases hik : i ∈ Hpz83sDepth_T E R f k
    · obtain ⟨g, hg1, hg2, D, hD, hDm⟩ := ih f hinj hmem i hik y hy hfree
      exact ⟨g, hg1, hg2, D, by omega, hDm⟩
    · rw [Hpz83sDepth_T_succ] at hi
      rcases Finset.mem_union.mp hi with h | h
      · exact absurd h hik
      · obtain ⟨-, hiR, hfi⟩ := Finset.mem_filter.mp h
        obtain ⟨i', hi', hfi'⟩ := Finset.mem_biUnion.mp hfi
        have hne : ∀ a, a ≠ i → Function.update f i y a = f a :=
          fun a ha => Function.update_of_ne ha _ _
        have hinj' : ∀ a b, a ∉ R → b ∉ R →
            Function.update f i y a = Function.update f i y b → a = b := by
          intro a b haR hbR hab
          by_cases ha : a = i
          · by_cases hb : b = i
            · rw [ha, hb]
            · rw [ha, Function.update_self, hne b hb] at hab
              exact absurd hab.symm (hfree b hbR)
          · by_cases hb : b = i
            · rw [hb, Function.update_self, hne a ha] at hab
              exact absurd hab (hfree a haR)
            · rw [hne a ha, hne b hb] at hab
              exact hinj a b haR hbR hab
        have hmem' : ∀ j, j ∉ R → Function.update f i y j ∈ E j := by
          intro j hjR
          by_cases hj : j = i
          · rw [hj, Function.update_self]; exact hy
          · rw [hne j hj]; exact hmem j hjR
        have hfree' : ∀ l, l ∉ R → Function.update f i y l ≠ f i := by
          intro l hlR
          by_cases hl : l = i
          · rw [hl, Function.update_self]; exact fun h => hfree i hiR h.symm
          · rw [hne l hl]; exact fun h => hl (hinj l i hlR hiR h)
        obtain ⟨g, hg1, hg2, D, hD, hDm⟩ := ih (Function.update f i y) hinj' hmem' i'
          (Hpz83sDepth_T_update E R f i y k hik hi') (f i) hfi' hfree'
        refine ⟨g, hg1, hg2, insert i D, ?_, ?_⟩
        · have hins := Finset.card_insert_le i D
          omega
        · intro j hj
          by_cases hji : j = i
          · rw [hji]; exact Finset.mem_insert_self i D
          · apply Finset.mem_insert_of_mem
            apply hDm
            rw [hne j hji]; exact hj

theorem Hpz83sDepth_R_sub {n : ℕ} (E : Fin n → Finset ℕ) (R : Finset (Fin n)) (f : Fin n → ℕ) :
    ∀ k, R ⊆ Hpz83sDepth_T E R f k := by
  intro k
  induction k with
  | zero => exact Finset.Subset.refl R
  | succ k ih => rw [Hpz83sDepth_T_succ]; exact ih.trans Finset.subset_union_left

theorem Hpz83sDepth_count {n : ℕ} (E : Fin n → Finset ℕ) (R : Finset (Fin n)) (f : Fin n → ℕ)
    (hR : R.card = 1)
    (hE : ∀ S : Finset (Fin n), 2*S.card ≤ (S.biUnion E).card) :
    ∀ k, (∀ j, j < k → ∀ y ∈ (Hpz83sDepth_T E R f j).biUnion E, ∃ l, l ∉ R ∧ f l = y) →
      2^(k+1) ≤ (Hpz83sDepth_T E R f k).card + 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : (Hpz83sDepth_T E R f 0).card = 1 := hR
    simp [h0]
  | succ k ih =>
    intro h
    have ih' := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hk := h k (Nat.lt_succ_self k)
    have hA : ((Hpz83sDepth_T E R f k).biUnion E).card ≤ (Finset.univ.filter
        (fun i => i ∉ R ∧ f i ∈ (Hpz83sDepth_T E R f k).biUnion E)).card := by
      refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := f))
      intro y hy
      obtain ⟨l, hl, hfl⟩ := hk y hy
      exact Finset.mem_image.mpr
        ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl, by rw [hfl]; exact hy⟩, hfl⟩
    have hdisj : Disjoint R (Finset.univ.filter
        (fun i => i ∉ R ∧ f i ∈ (Hpz83sDepth_T E R f k).biUnion E)) := by
      rw [Finset.disjoint_left]
      intro a ha ha'
      exact (Finset.mem_filter.mp ha').2.1 ha
    have hsub : R ∪ Finset.univ.filter
        (fun i => i ∉ R ∧ f i ∈ (Hpz83sDepth_T E R f k).biUnion E) ⊆
        Hpz83sDepth_T E R f (k+1) := by
      rw [Hpz83sDepth_T_succ]
      exact Finset.union_subset_union_left (Hpz83sDepth_R_sub E R f k)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hR] at h1
    have h2 := hE (Hpz83sDepth_T E R f k)
    have h3 : 2^(k+1+1) = 2 * 2^(k+1) := by ring
    omega

theorem Conjectures.Goldbach.Hpz83sDepth : (by
  classical
  exact
    ∀ (n : ℕ) (E : Fin n → Finset ℕ) (R : Finset (Fin n)) (f : Fin n → ℕ),
      (∀ S : Finset (Fin n), 2*S.card ≤ (S.biUnion E).card) →
      Set.InjOn f (↑(Finset.univ \ R) : Set (Fin n)) →
      (∀ i, i ∉ R → f i ∈ E i) →
      R.card = 1 →
      ∃ g : Fin n → ℕ, Function.Injective g ∧ (∀ i, g i ∈ E i) ∧
        2 ^ (Finset.univ.filter fun i => i ∈ R ∨ g i ≠ f i).card ≤ n+1) := by
  classical
  intro n E R f hE hinjOn hmem hR
  have hinj : ∀ a b, a ∉ R → b ∉ R → f a = f b → a = b :=
    fun a b ha hb hab => hinjOn (by simp [ha]) (by simp [hb]) hab
  have hTn : ∀ k, (Hpz83sDepth_T E R f k).card ≤ n := by
    intro k
    simpa using Finset.card_le_univ (Hpz83sDepth_T E R f k)
  have hex : ∃ k, ∃ y ∈ (Hpz83sDepth_T E R f k).biUnion E, ∀ l, l ∉ R → f l ≠ y := by
    by_contra hcon
    have h1 := Hpz83sDepth_count E R f hR hE n (by
      intro j _ y hy
      by_contra hno
      exact hcon ⟨j, y, hy, fun l hl hfl => hno ⟨l, hl, hfl⟩⟩)
    have h2 := hTn n
    have h3 : n + 1 < 2^(n+1) := Nat.lt_two_pow_self
    omega
  obtain ⟨k, hk, hmin⟩ : ∃ k, (∃ y ∈ (Hpz83sDepth_T E R f k).biUnion E, ∀ l, l ∉ R → f l ≠ y) ∧
      ∀ j, j < k → ¬ (∃ y ∈ (Hpz83sDepth_T E R f j).biUnion E, ∀ l, l ∉ R → f l ≠ y) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  obtain ⟨y, hy, hfree⟩ := hk
  have hc := Hpz83sDepth_count E R f hR hE k (by
    intro j hj y hy
    by_contra hno
    exact hmin j hj ⟨y, hy, fun l hl hfl => hno ⟨l, hl, hfl⟩⟩)
  obtain ⟨i, hi, hyi⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨g, hg1, hg2, D, hD, hDm⟩ :=
    Hpz83sDepth_path E R hR k f hinj (fun i hi => hmem i hi) i hi y hyi hfree
  have h2 := hTn k
  refine ⟨g, hg1, hg2, le_trans (Nat.pow_le_pow_right (by norm_num)
    (le_trans (Finset.card_le_card (fun j hj => hDm j (Finset.mem_filter.mp hj).2)) hD)) ?_⟩
  omega
