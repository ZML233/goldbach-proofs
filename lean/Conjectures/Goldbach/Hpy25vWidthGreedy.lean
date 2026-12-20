import Mathlib

theorem Conjectures.Goldbach.Hpy25vWidthGreedy : (by
  classical
  exact
    ∀ (E T : Finset (Finset ℕ)),
      (∀ e ∈ E, e.card = 2) →
      (∀ t ∈ T, t.card = 3 ∧ t.powersetCard 2 ⊆ E) →
      let edges := fun U : Finset (Finset ℕ) => U.biUnion (fun t => t.powersetCard 2)
      ∀ d : ℕ, 0 < d →
      (∀ e ∈ E, (T.filter (fun t => e ⊆ t)).card ≤ d) →
      ∃ U ⊆ T, (∀ t ∈ U, ∀ s ∈ U, t ≠ s → Disjoint (t.powersetCard 2) (s.powersetCard 2)) ∧
        T.card ≤ U.card * (3*d - 2) ∧
        U.card + (E \ edges U).card + 2*U.card = E.card) := by
  classical
  intro E T hE hT edges d hd hm
  let pack (U : Finset (Finset ℕ)) :=
    ∀ t ∈ U, ∀ s ∈ U, t ≠ s → Disjoint (t.powersetCard 2) (s.powersetCard 2)
  let A := T.powerset.filter pack
  have hA : A.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [pack]⟩⟩
  obtain ⟨U, hU, hmax⟩ := A.exists_max_image Finset.card hA
  have hUT : U ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  have hp : pack U := (Finset.mem_filter.mp hU).2
  let group (u e : Finset ℕ) := (T.filter (fun t => e ⊆ t)).erase u
  let N (u : Finset ℕ) := insert u ((u.powersetCard 2).biUnion (group u))
  have hcover : T ⊆ U.biUnion N := by
    intro t ht
    apply Finset.mem_biUnion.mpr
    by_cases h : t ∈ U
    · exact ⟨t, h, Finset.mem_insert_self _ _⟩
    by_contra! hno
    have hn (u : Finset ℕ) (hu : u ∈ U) : Disjoint (t.powersetCard 2) (u.powersetCard 2) := by
      apply Finset.disjoint_left.mpr
      intro e het heu
      have hne : t ≠ u := fun e => h (e ▸ hu)
      have hg : t ∈ group u e :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨ht, (Finset.mem_powersetCard.mp het).1⟩⟩
      exact hno u hu (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, heu, hg⟩))
    have hnew : pack (insert t U) := by
      intro x hx y hy hxy
      by_cases hxt : x = t
      · subst x
        exact hn y ((Finset.mem_insert.mp hy).resolve_left (fun e => hxy e.symm))
      · have hxU : x ∈ U := (Finset.mem_insert.mp hx).resolve_left hxt
        by_cases hyt : y = t
        · subst y
          exact (hn x hxU).symm
        · exact hp x hxU y ((Finset.mem_insert.mp hy).resolve_left hyt) hxy
    have hmem : insert t U ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset ht hUT), hnew⟩
    have hc := hmax _ hmem
    rw [Finset.card_insert_of_notMem h] at hc
    omega
  have hthree (u : Finset ℕ) (hu : u ∈ U) : (u.powersetCard 2).card = 3 := by
    rw [Finset.card_powersetCard, (hT u (hUT hu)).1]
    decide
  have hgroup (u : Finset ℕ) (hu : u ∈ U) (e : Finset ℕ) (he : e ∈ u.powersetCard 2) :
      (group u e).card ≤ d - 1 := by
    have hmu : u ∈ T.filter (fun t => e ⊆ t) :=
      Finset.mem_filter.mpr ⟨hUT hu, (Finset.mem_powersetCard.mp he).1⟩
    change ((T.filter (fun t => e ⊆ t)).erase u).card ≤ d - 1
    rw [Finset.card_erase_of_mem hmu]
    exact Nat.sub_le_sub_right (hm e ((hT u (hUT hu)).2 he)) 1
  have hN (u : Finset ℕ) (hu : u ∈ U) : (N u).card ≤ 3*d - 2 := by
    calc
      (N u).card ≤ ((u.powersetCard 2).biUnion (group u)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (∑ e ∈ u.powersetCard 2, (group u e).card) + 1 :=
        Nat.add_le_add_right Finset.card_biUnion_le _
      _ ≤ (∑ _e ∈ u.powersetCard 2, (d - 1)) + 1 :=
        Nat.add_le_add_right (Finset.sum_le_sum (hgroup u hu)) _
      _ = 3*d - 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul, hthree u hu]
        omega
  refine ⟨U, hUT, hp, ?_, ?_⟩
  · calc
      T.card ≤ (U.biUnion N).card := Finset.card_le_card hcover
      _ ≤ ∑ u ∈ U, (N u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ U, (3*d - 2) := Finset.sum_le_sum hN
      _ = _ := by simp [nsmul_eq_mul]
  · change U.card + (E \ edges U).card + 2*U.card = E.card
    have hsub : edges U ⊆ E := by
      intro e he
      obtain ⟨u, hu, hue⟩ := Finset.mem_biUnion.mp he
      exact (hT u (hUT hu)).2 hue
    have hpair : (U : Set (Finset ℕ)).PairwiseDisjoint (fun u => u.powersetCard 2) := by
      intro x hx y hy hxy
      exact hp x hx y hy hxy
    have hcards : (edges U).card = 3 * U.card := by
      calc
        (edges U).card = ∑ u ∈ U, (u.powersetCard 2).card := Finset.card_biUnion hpair
        _ = ∑ _u ∈ U, 3 := Finset.sum_congr rfl hthree
        _ = _ := by simp [nsmul_eq_mul, Nat.mul_comm]
    have he := Finset.card_sdiff_add_card_eq_card hsub
    omega

