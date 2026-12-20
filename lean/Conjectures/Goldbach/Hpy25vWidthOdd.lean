import Mathlib

private lemma card_powersetCard_two_mem {t : Finset ℕ} {i : ℕ}
    (ht : t.card = 3) (hi : i ∈ t) :
    ((t.powersetCard 2).filter (fun e => i ∈ e)).card = 2 := by
  have herase : (t.erase i).card = 2 := by
    rw [Finset.card_erase_of_mem hi, ht]
  suffices hbij : (t.erase i).card = ((t.powersetCard 2).filter (fun e => i ∈ e)).card by
    omega
  refine Finset.card_bij (fun y _ => insert i ({y} : Finset ℕ)) ?_ ?_ ?_
  · intro y hy
    have hy_ne : y ≠ i := (Finset.mem_erase.mp hy).1
    have hy_mem : y ∈ t := (Finset.mem_erase.mp hy).2
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self i {y}⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hi
      · rw [Finset.mem_singleton.mp hz']
        exact hy_mem
    · rw [Finset.card_insert_of_notMem (by simp [hy_ne.symm]), Finset.card_singleton]
  · intro y₁ hy₁ y₂ hy₂ heq
    have h₁ : y₁ ≠ i := (Finset.mem_erase.mp hy₁).1
    have hmem : y₁ ∈ insert i ({y₂} : Finset ℕ) := by
      rw [← heq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
    rcases Finset.mem_insert.mp hmem with rfl | hsing
    · exact False.elim (h₁ rfl)
    · exact Finset.mem_singleton.mp hsing
  · intro e he
    rw [Finset.mem_filter, Finset.mem_powersetCard] at he
    rcases he with ⟨⟨het, hecard⟩, hie⟩
    have h1 : (e.erase i).card = 1 := by
      rw [Finset.card_erase_of_mem hie, hecard]
    rcases Finset.card_eq_one.mp h1 with ⟨y, hy_eq⟩
    have hy_mem_erase : y ∈ e.erase i := by
      rw [hy_eq]
      exact Finset.mem_singleton_self y
    have hy_ne : y ≠ i := (Finset.mem_erase.mp hy_mem_erase).1
    have hy_in_e : y ∈ e := (Finset.mem_erase.mp hy_mem_erase).2
    refine ⟨y, Finset.mem_erase.mpr ⟨hy_ne, het hy_in_e⟩, ?_⟩
    rw [← hy_eq, Finset.insert_erase hie]

private lemma sum_incidences_eq {X : Finset ℕ} {S : Finset (Finset ℕ)} {k : ℕ}
    (hsub : ∀ s ∈ S, s ⊆ X) (hcard : ∀ s ∈ S, s.card = k) :
    (∑ i ∈ X, (S.filter (fun s => i ∈ s)).card) = k * S.card := by
  have h1 : (∑ i ∈ X, (S.filter (fun s => i ∈ s)).card) =
      ∑ i ∈ X, ∑ s ∈ S, if i ∈ s then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
  rw [h1, Finset.sum_comm]
  have h2 : (∑ s ∈ S, ∑ i ∈ X, if i ∈ s then (1 : ℕ) else 0) =
      ∑ s ∈ S, k := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← Finset.card_filter]
    have hfilt : X.filter (fun i => i ∈ s) = s := by
      ext i
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hi => hsub s hs hi
    rw [hfilt, hcard s hs]
  rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma pointwise_odd_le {d u r : ℕ} (h : d ≤ 2 * u + r) :
    d + (if Odd d then 1 else 0) ≤ 2 * u + 2 * r := by
  split_ifs with ho
  · rcases ho with ⟨m, rfl⟩
    omega
  · omega

theorem Conjectures.Goldbach.Hpy25vWidthOdd : (by
  classical
  exact
    ∀ (E T : Finset (Finset ℕ)),
      (∀ e ∈ E, e.card = 2) →
      (∀ t ∈ T, t.card = 3 ∧ t.powersetCard 2 ⊆ E) →
      let edges := fun U : Finset (Finset ℕ) => U.biUnion (fun t => t.powersetCard 2)
      ∀ X : Finset ℕ, (∀ e ∈ E, e ⊆ X) → (∀ t ∈ T, t ⊆ X) →
      ∀ U ⊆ T, 2*E.card + (X.filter (fun i => Odd (E.filter (fun e => i ∈ e)).card)).card ≤
        6*(U.card + (E \ edges U).card)) := by
  classical
  intro E T hE hT edges X hEX hTX U hUT
  let R : Finset (Finset ℕ) := E \ edges U
  have hdeg : ∀ i ∈ X,
      (E.filter (fun e => i ∈ e)).card ≤
        2 * (U.filter (fun t => i ∈ t)).card + (R.filter (fun e => i ∈ e)).card := by
    intro i _
    have hcov : E.filter (fun e => i ∈ e) ⊆
        ((edges U).filter (fun e => i ∈ e)) ∪ (R.filter (fun e => i ∈ e)) := by
      intro e he
      rw [Finset.mem_filter] at he
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases heU : e ∈ edges U
      · exact Or.inl ⟨heU, he.2⟩
      · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨he.1, heU⟩, he.2⟩
    have hbi : (edges U).filter (fun e => i ∈ e) ⊆
        (U.filter (fun t => i ∈ t)).biUnion (fun t => (t.powersetCard 2).filter (fun e => i ∈ e)) := by
      intro e he
      rw [Finset.mem_filter] at he
      rcases he with ⟨heU, hie⟩
      rcases Finset.mem_biUnion.mp heU with ⟨t, htU, het⟩
      have hit : i ∈ t := (Finset.mem_powersetCard.mp het).1 hie
      exact Finset.mem_biUnion.mpr
        ⟨t, Finset.mem_filter.mpr ⟨htU, hit⟩, Finset.mem_filter.mpr ⟨het, hie⟩⟩
    have hc1 : ((edges U).filter (fun e => i ∈ e)).card ≤
        2 * (U.filter (fun t => i ∈ t)).card := by
      calc ((edges U).filter (fun e => i ∈ e)).card
          ≤ ((U.filter (fun t => i ∈ t)).biUnion
              (fun t => (t.powersetCard 2).filter (fun e => i ∈ e))).card :=
            Finset.card_le_card hbi
        _ ≤ ∑ t ∈ U.filter (fun t => i ∈ t),
              ((t.powersetCard 2).filter (fun e => i ∈ e)).card :=
            Finset.card_biUnion_le
        _ = ∑ t ∈ U.filter (fun t => i ∈ t), 2 := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have ht_mem := Finset.mem_filter.mp ht
            exact card_powersetCard_two_mem (hT t (hUT ht_mem.1)).1 ht_mem.2
        _ = 2 * (U.filter (fun t => i ∈ t)).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    calc (E.filter (fun e => i ∈ e)).card
        ≤ (((edges U).filter (fun e => i ∈ e)) ∪ (R.filter (fun e => i ∈ e))).card :=
          Finset.card_le_card hcov
      _ ≤ ((edges U).filter (fun e => i ∈ e)).card + (R.filter (fun e => i ∈ e)).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * (U.filter (fun t => i ∈ t)).card + (R.filter (fun e => i ∈ e)).card :=
          Nat.add_le_add_right hc1 _
  have hsumE : (∑ i ∈ X, (E.filter (fun e => i ∈ e)).card) = 2 * E.card :=
    sum_incidences_eq hEX hE
  have hsumU : (∑ i ∈ X, (U.filter (fun t => i ∈ t)).card) = 3 * U.card :=
    sum_incidences_eq (fun t ht => hTX t (hUT ht)) (fun t ht => (hT t (hUT ht)).1)
  have hsumR : (∑ i ∈ X, (R.filter (fun e => i ∈ e)).card) = 2 * R.card :=
    sum_incidences_eq (fun e he => hEX e (Finset.mem_sdiff.mp he).1)
      (fun e he => hE e (Finset.mem_sdiff.mp he).1)
  have hsumOdd : (X.filter (fun i => Odd (E.filter (fun e => i ∈ e)).card)).card =
      ∑ i ∈ X, if Odd (E.filter (fun e => i ∈ e)).card then 1 else 0 := by
    rw [Finset.card_filter]
  have hmain : (∑ i ∈ X, ((E.filter (fun e => i ∈ e)).card +
        if Odd (E.filter (fun e => i ∈ e)).card then 1 else 0)) ≤
      ∑ i ∈ X, (2 * (U.filter (fun t => i ∈ t)).card + 2 * (R.filter (fun e => i ∈ e)).card) :=
    Finset.sum_le_sum fun i hi => pointwise_odd_le (hdeg i hi)
  rw [Finset.sum_add_distrib, hsumE, ← hsumOdd] at hmain
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumU, hsumR] at hmain
  change 2 * E.card + (X.filter (fun i => Odd (E.filter (fun e => i ∈ e)).card)).card ≤
    6 * (U.card + R.card)
  omega
