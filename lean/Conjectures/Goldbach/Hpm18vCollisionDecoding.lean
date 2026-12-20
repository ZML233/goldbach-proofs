import Mathlib

private lemma hpm18v_bin_sdiff (A B : Finset ℕ) (m r : ℕ) :
    (A \ B).filter (fun x => x % m = r) =
      A.filter (fun x => x % m = r) \ B.filter (fun x => x % m = r) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  tauto

private lemma hpm18v_sdiff_card_sum {U V : Finset ℕ}
    (hc : U.card = V.card) (hs : (∑ x ∈ U, x) = ∑ x ∈ V, x) :
    (U \ V).card = (V \ U).card ∧ (∑ x ∈ U \ V, x) = ∑ x ∈ V \ U, x := by
  have hd1 : Disjoint (U \ V) (U ∩ V) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have hd2 : Disjoint (V \ U) (V ∩ U) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have h1c : U.card = (U \ V).card + (U ∩ V).card := by
    rw [← Finset.card_union_of_disjoint hd1, Finset.sdiff_union_inter]
  have h2c : V.card = (V \ U).card + (V ∩ U).card := by
    rw [← Finset.card_union_of_disjoint hd2, Finset.sdiff_union_inter]
  have h1s : (∑ x ∈ U, x) = (∑ x ∈ U \ V, x) + ∑ x ∈ U ∩ V, x := by
    rw [← Finset.sum_union hd1, Finset.sdiff_union_inter]
  have h2s : (∑ x ∈ V, x) = (∑ x ∈ V \ U, x) + ∑ x ∈ V ∩ U, x := by
    rw [← Finset.sum_union hd2, Finset.sdiff_union_inter]
  rw [Finset.inter_comm V U] at h2c h2s
  exact ⟨by omega, by omega⟩

private lemma hpm18v_card_eq_sum_bins (A : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    A.card = ∑ r ∈ Finset.range m, (A.filter (fun x => x % m = r)).card := by
  rw [Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to (g := fun x => x % m)
      (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x hm))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.card_eq_sum_ones]

theorem Conjectures.Goldbach.Hpm18vCollisionDecoding : (by
  classical
  exact
    ∀ (W M S T : Finset ℕ) (d : ℕ), S ⊆ W → T ⊆ W → S ≠ T →
    (∀ m ∈ M, 0 < m) →
    (∀ x ∈ W, ∀ y ∈ W, x ≠ y → (M.filter (fun m => x % m = y % m)).card ≤ d) →
    let B := fun (S : Finset ℕ) (m r : ℕ) => S.filter (fun x => x % m = r)
    let F := fun (S : Finset ℕ) (m r : ℕ) => ((B S m r).card, ∑ x ∈ B S m r, x)
    2 * (M.filter (fun m => ∀ r < m, F S m r = F T m r)).card ≤
     d * min (S \ T).card (T \ S).card) := by
  classical
  intro W M S T d hSW hTW hST hM hd
  dsimp only
  set B := fun (A : Finset ℕ) (m r : ℕ) => A.filter (fun x => x % m = r)
  set F := fun (A : Finset ℕ) (m r : ℕ) => ((B A m r).card, ∑ x ∈ B A m r, x)
  set G := M.filter (fun m => ∀ r < m, F S m r = F T m r)
  by_cases hG : G.Nonempty
  · obtain ⟨m₀, hm₀⟩ := hG
    have hm₀M : m₀ ∈ M := (Finset.mem_filter.mp hm₀).1
    have hm₀pos : 0 < m₀ := hM m₀ hm₀M
    have hm₀F : ∀ r < m₀, F S m₀ r = F T m₀ r := (Finset.mem_filter.mp hm₀).2
    have hcardST : S.card = T.card := by
      rw [hpm18v_card_eq_sum_bins S hm₀pos, hpm18v_card_eq_sum_bins T hm₀pos]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hFr := hm₀F r (Finset.mem_range.mp hr)
      exact congrArg Prod.fst hFr
    have hdiff_eq : (S \ T).card = (T \ S).card := by
      have hd1 : Disjoint (S \ T) (S ∩ T) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
      have hd2 : Disjoint (T \ S) (T ∩ S) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
      have h1 : S.card = (S \ T).card + (S ∩ T).card := by
        rw [← Finset.card_union_of_disjoint hd1, Finset.sdiff_union_inter]
      have h2 : T.card = (T \ S).card + (T ∩ S).card := by
        rw [← Finset.card_union_of_disjoint hd2, Finset.sdiff_union_inter]
      rw [Finset.inter_comm T S] at h2
      omega
    have hST_ne : (S \ T).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hsub1 : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hne
      have h2empty : (T \ S).card = 0 := by rw [← hdiff_eq, hne, Finset.card_empty]
      have hsub2 : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h2empty)
      exact hST (Finset.Subset.antisymm hsub1 hsub2)
    obtain ⟨x₀, hx₀⟩ := hST_ne
    have htwo : ∀ m ∈ G, 2 ≤ ((T \ S).filter (fun y => x₀ % m = y % m)).card := by
      intro m hm
      have hmpos : 0 < m := hM m (Finset.mem_filter.mp hm).1
      have hmF : ∀ r < m, F S m r = F T m r := (Finset.mem_filter.mp hm).2
      set r := x₀ % m
      have hr : r < m := Nat.mod_lt x₀ hmpos
      have hFr := hmF r hr
      have hc : (B S m r).card = (B T m r).card := congrArg Prod.fst hFr
      have hs : (∑ x ∈ B S m r, x) = ∑ x ∈ B T m r, x := congrArg Prod.snd hFr
      have hpair := hpm18v_sdiff_card_sum hc hs
      rw [← hpm18v_bin_sdiff S T m r, ← hpm18v_bin_sdiff T S m r] at hpair
      change (B (S \ T) m r).card = (B (T \ S) m r).card ∧
        (∑ x ∈ B (S \ T) m r, x) = ∑ x ∈ B (T \ S) m r, x at hpair
      have hx₀in : x₀ ∈ B (S \ T) m r := Finset.mem_filter.mpr ⟨hx₀, rfl⟩
      have hpos1 : 1 ≤ (B (S \ T) m r).card := Finset.card_pos.mpr ⟨x₀, hx₀in⟩
      have hne1 : (B (S \ T) m r).card ≠ 1 := by
        intro hc1
        have hc2 : (B (T \ S) m r).card = 1 := hpair.1.symm.trans hc1
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc2
        have hab : a = b := by
          have := hpair.2
          rw [ha, hb, Finset.sum_singleton, Finset.sum_singleton] at this
          exact this
        have ha_mem : a ∈ B (S \ T) m r := by rw [ha]; exact Finset.mem_singleton_self a
        have hb_mem : b ∈ B (T \ S) m r := by rw [hb]; exact Finset.mem_singleton_self b
        rw [← hab] at hb_mem
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha_mem).1).2
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb_mem).1).1
      have hge2 : 2 ≤ (B (T \ S) m r).card := by
        have h1 := hpair.1
        omega
      have hfilt_eq : (T \ S).filter (fun y => x₀ % m = y % m) = B (T \ S) m r := by
        ext y
        simp only [B, r, Finset.mem_filter, eq_comm]
      rw [hfilt_eq]
      exact hge2
    have hleft : 2 * G.card ≤ ∑ m ∈ G, ((T \ S).filter (fun y => x₀ % m = y % m)).card := by
      calc 2 * G.card = ∑ _m ∈ G, 2 := by simp [mul_comm]
        _ ≤ ∑ m ∈ G, ((T \ S).filter (fun y => x₀ % m = y % m)).card :=
            Finset.sum_le_sum htwo
    have hswap :
        (∑ m ∈ G, ((T \ S).filter (fun y => x₀ % m = y % m)).card) =
        ∑ y ∈ T \ S, (G.filter (fun m => x₀ % m = y % m)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hright :
        (∑ y ∈ T \ S, (G.filter (fun m => x₀ % m = y % m)).card) ≤ d * (T \ S).card := by
      calc (∑ y ∈ T \ S, (G.filter (fun m => x₀ % m = y % m)).card)
        _ ≤ ∑ _y ∈ T \ S, d := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hsub : G.filter (fun m => x₀ % m = y % m) ⊆
                M.filter (fun m => x₀ % m = y % m) :=
              Finset.filter_subset_filter _ (Finset.filter_subset _ _)
            have hxW : x₀ ∈ W := hSW (Finset.mem_sdiff.mp hx₀).1
            have hyW : y ∈ W := hTW (Finset.mem_sdiff.mp hy).1
            have hne : x₀ ≠ y := by
              intro h
              exact (Finset.mem_sdiff.mp hx₀).2 (h ▸ (Finset.mem_sdiff.mp hy).1)
            exact (Finset.card_le_card hsub).trans (hd x₀ hxW y hyW hne)
        _ = d * (T \ S).card := by simp [mul_comm]
    rw [hdiff_eq, min_self]
    exact hleft.trans (hswap.le.trans hright)
  · rw [Finset.not_nonempty_iff_eq_empty] at hG
    rw [hG, Finset.card_empty]
    exact Nat.zero_le _
