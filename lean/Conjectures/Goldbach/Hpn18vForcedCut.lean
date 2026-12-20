import Mathlib

private lemma hpn18v_fc_dist_add_two_min {δ k c : ℕ} (hδ : δ ≤ 1) :
    Nat.dist (δ + k) c + 2 * min k (c - δ) = Nat.dist δ c + k := by
  unfold Nat.dist
  omega

private lemma hpn18v_fc_sum_bins (A : Finset ℕ) {l : ℕ} (hl : 0 < l) :
    (∑ r ∈ Finset.range l, (A.filter (fun y => y % l = r)).card) = A.card := by
  classical
  symm
  rw [Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to (g := fun y => y % l)
      (fun y _ => Finset.mem_range.mpr (Nat.mod_lt y hl))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.card_eq_sum_ones]

private lemma hpn18v_fc_sum_bins_subset (A S : Finset ℕ) {l : ℕ} :
    (∑ r ∈ S, (A.filter (fun y => y % l = r)).card) =
      (A.filter (fun y => y % l ∈ S)).card := by
  classical
  rw [Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to (g := fun y => y % l)
      (s := A.filter (fun y => y % l ∈ S)) (t := S)
      (fun y hy => (Finset.mem_filter.mp hy).2)]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.card_eq_sum_ones]
  congr 1
  ext y
  simp only [Finset.mem_filter]
  constructor
  · intro ⟨hyA, hmod⟩; exact ⟨⟨hyA, hmod.symm ▸ hr⟩, hmod⟩
  · intro ⟨⟨hyA, _⟩, hmod⟩; exact ⟨hyA, hmod⟩

private def hpn18v_fc_deg (M : Finset ℕ) (l r : ℕ) : ℕ :=
  (M.filter (fun y => y % l = r)).card

private def hpn18v_fc_valid (W' : Finset ℕ) (m n : ℕ) (a' b' : ℕ → ℕ) (M : Finset ℕ) : Prop :=
  M ⊆ W' ∧ (∀ r < m, hpn18v_fc_deg M m r ≤ a' r) ∧ (∀ s < n, hpn18v_fc_deg M n s ≤ b' s)

private def hpn18v_fc_reachL (W' : Finset ℕ) (m n : ℕ) (a' : ℕ → ℕ) (M : Finset ℕ) :
    ℕ → ℕ → Prop
  | 0, r => r < m ∧ hpn18v_fc_deg M m r < a' r
  | k + 1, r =>
      r < m ∧ ∃ s < n,
        (∃ r0 < m, hpn18v_fc_reachL W' m n a' M k r0 ∧
          ∃ y ∈ W' \ M, y % m = r0 ∧ y % n = s) ∧
        ∃ y ∈ M, y % m = r ∧ y % n = s

private def hpn18v_fc_reachR (W' : Finset ℕ) (m n : ℕ) (a' : ℕ → ℕ) (M : Finset ℕ)
    (k s : ℕ) : Prop :=
  s < n ∧ ∃ r < m, hpn18v_fc_reachL W' m n a' M k r ∧
    ∃ y ∈ W' \ M, y % m = r ∧ y % n = s

private lemma hpn18v_fc_deg_insert {M : Finset ℕ} {y l r : ℕ} (hy : y ∉ M) :
    hpn18v_fc_deg (insert y M) l r = hpn18v_fc_deg M l r + if y % l = r then 1 else 0 := by
  classical
  simp only [hpn18v_fc_deg, Finset.filter_insert]
  by_cases h : y % l = r
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    have hnot : y ∉ M.filter (fun z => z % l = r) := fun hm => hy (Finset.mem_filter.mp hm).1
    rw [Finset.card_insert_of_notMem hnot]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h),
      Nat.add_zero]

private lemma hpn18v_fc_deg_erase {M : Finset ℕ} {y l r : ℕ} (hy : y ∈ M) :
    hpn18v_fc_deg (M.erase y) l r + (if y % l = r then 1 else 0) = hpn18v_fc_deg M l r := by
  classical
  have h1 := hpn18v_fc_deg_insert (M := M.erase y) (y := y) (l := l) (r := r) (Finset.notMem_erase y M)
  rw [Finset.insert_erase hy] at h1
  exact h1.symm

private lemma hpn18v_fc_augment {W' : Finset ℕ} {m n : ℕ} {a' b' : ℕ → ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    ∀ k : ℕ, ∀ M : Finset ℕ, hpn18v_fc_valid W' m n a' b' M →
      ∀ s : ℕ, hpn18v_fc_reachR W' m n a' M k s → hpn18v_fc_deg M n s < b' s →
      ∃ M' : Finset ℕ, hpn18v_fc_valid W' m n a' b' M' ∧ M'.card = M.card + 1 := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro M hval s hRs hds
      cases k with
      | zero =>
          obtain ⟨hs, r, hr, hL0, y, hy, hym, hyn⟩ := hRs
          have hyW : y ∈ W' := (Finset.mem_sdiff.mp hy).1
          have hyM : y ∉ M := (Finset.mem_sdiff.mp hy).2
          refine ⟨insert y M, ?_, Finset.card_insert_of_notMem hyM⟩
          refine ⟨Finset.insert_subset_iff.mpr ⟨hyW, hval.1⟩, ?_, ?_⟩
          · intro u hu
            rw [hpn18v_fc_deg_insert hyM]
            by_cases h : y % m = u
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
              have := hL0.2
              rw [← hym, h] at this
              omega
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h), Nat.add_zero]
              exact hval.2.1 u hu
          · intro v hv
            rw [hpn18v_fc_deg_insert hyM]
            by_cases h : y % n = v
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
              rw [← hyn, h] at hds
              omega
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h), Nat.add_zero]
              exact hval.2.2 v hv
      | succ k =>
          by_cases h_early : ∃ j < k + 1, hpn18v_fc_reachR W' m n a' M j s
          · obtain ⟨j, hjlt, hRj⟩ := h_early
            exact ih j hjlt M hval s hRj hds
          · obtain ⟨hs, r, hr, hLsucc, y1, hy1, hy1m, hy1n⟩ := hRs
            obtain ⟨_, s', hs', ⟨r0, hr0, hLk, y0, hy0, hy0m, hy0n⟩, y2, hy2, hy2m, hy2n⟩ := hLsucc
            have hRs'k : hpn18v_fc_reachR W' m n a' M k s' :=
              ⟨hs', r0, hr0, hLk, y0, hy0, hy0m, hy0n⟩
            by_cases hss' : s' = s
            · rw [hss'] at hRs'k
              exact ih k (Nat.lt_succ_self k) M hval s hRs'k hds
            · have hy1W : y1 ∈ W' := (Finset.mem_sdiff.mp hy1).1
              have hy1M : y1 ∉ M := (Finset.mem_sdiff.mp hy1).2
              have hy1ne2 : y1 ≠ y2 := fun h => hy1M (h ▸ hy2)
              have hy1_not_erase : y1 ∉ M.erase y2 := fun h => hy1M (Finset.mem_of_mem_erase h)
              set M1 : Finset ℕ := insert y1 (M.erase y2)
              have hM1_card : M1.card = M.card := by
                rw [Finset.card_insert_of_notMem hy1_not_erase, Finset.card_erase_of_mem hy2]
                have hpos : 0 < M.card := Finset.card_pos.mpr ⟨y2, hy2⟩
                omega
              have hdegL1 : ∀ u, hpn18v_fc_deg M1 m u = hpn18v_fc_deg M m u := by
                intro u
                have he := hpn18v_fc_deg_erase (l := m) (r := u) hy2
                have hi := hpn18v_fc_deg_insert (l := m) (r := u) hy1_not_erase
                rw [hy1m] at hi
                rw [hy2m] at he
                change hpn18v_fc_deg (insert y1 (M.erase y2)) m u = _
                omega
              have hdegR1 : ∀ v,
                  hpn18v_fc_deg M1 n v + (if s' = v then 1 else 0) =
                    hpn18v_fc_deg M n v + (if s = v then 1 else 0) := by
                intro v
                have he := hpn18v_fc_deg_erase (l := n) (r := v) hy2
                have hi := hpn18v_fc_deg_insert (l := n) (r := v) hy1_not_erase
                rw [hy1n] at hi
                rw [hy2n] at he
                change hpn18v_fc_deg (insert y1 (M.erase y2)) n v + _ = _
                omega
              have hval1 : hpn18v_fc_valid W' m n a' b' M1 := by
                refine ⟨Finset.insert_subset_iff.mpr ⟨hy1W, (Finset.erase_subset y2 M).trans hval.1⟩,
                  ?_, ?_⟩
                · intro u hu
                  rw [hdegL1 u]
                  exact hval.2.1 u hu
                · intro v hv
                  have h1 := hdegR1 v
                  have h2 := hval.2.2 v hv
                  by_cases hvs : s = v
                  · subst hvs
                    have hne' : s' ≠ s := hss'
                    rw [ite_eq_right_of_eq_false _ _ (eq_false hne'),
                      ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h1
                    omega
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false hvs)] at h1
                    split_ifs at h1 <;> omega
              have hds1 : hpn18v_fc_deg M1 n s' < b' s' := by
                have h1 := hdegR1 s'
                have h2 := hval.2.2 s' hs'
                have hne_sym : s ≠ s' := fun h => hss' h.symm
                rw [ite_eq_left_of_eq_true _ _ (eq_true rfl),
                  ite_eq_right_of_eq_false _ _ (eq_false hne_sym)] at h1
                omega
              have hex_s' : ∃ j, hpn18v_fc_reachR W' m n a' M j s' := ⟨k, hRs'k⟩
              set j0 : ℕ := Nat.find hex_s'
              have hj0_le : j0 ≤ k := Nat.find_min' hex_s' hRs'k
              have hj0_reach : hpn18v_fc_reachR W' m n a' M j0 s' := Nat.find_spec hex_s'
              have hno_s' : ∀ j < j0, ¬ hpn18v_fc_reachR W' m n a' M j s' :=
                fun j hj => Nat.find_min hex_s' hj
              have hno_s : ∀ j ≤ j0, ¬ hpn18v_fc_reachR W' m n a' M j s :=
                fun j hj hR => h_early ⟨j, by omega, hR⟩
              have htransfer : ∀ j ≤ j0,
                  (∀ u, hpn18v_fc_reachL W' m n a' M j u → hpn18v_fc_reachL W' m n a' M1 j u) ∧
                  (∀ v, hpn18v_fc_reachR W' m n a' M j v → hpn18v_fc_reachR W' m n a' M1 j v) := by
                intro j
                induction j with
                | zero =>
                    intro hj0
                    have hL : ∀ u, hpn18v_fc_reachL W' m n a' M 0 u →
                        hpn18v_fc_reachL W' m n a' M1 0 u := by
                      intro u hu
                      exact ⟨hu.1, by rw [hdegL1 u]; exact hu.2⟩
                    refine ⟨hL, ?_⟩
                    intro v hv
                    obtain ⟨hv_lt, u, hu, hLu, y, hy, hym, hyn⟩ := hv
                    have hyne1 : y ≠ y1 := by
                      intro heq
                      have hvs : v = s := hyn.symm.trans (heq ▸ hy1n)
                      exact hno_s 0 hj0 (hvs ▸ ⟨hv_lt, u, hu, hLu, y, hy, hym, hyn⟩)
                    have hyM1 : y ∈ W' \ M1 := by
                      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1, ?_⟩
                      intro hmem
                      rcases Finset.mem_insert.mp hmem with rfl | hmem2
                      · exact hyne1 rfl
                      · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_of_mem_erase hmem2)
                    exact ⟨hv_lt, u, hu, hL u hLu, y, hyM1, hym, hyn⟩
                | succ j ihj =>
                    intro hj_le
                    have ⟨ihL, ihR⟩ := ihj (by omega)
                    have hL : ∀ u, hpn18v_fc_reachL W' m n a' M (j + 1) u →
                        hpn18v_fc_reachL W' m n a' M1 (j + 1) u := by
                      intro u hu
                      obtain ⟨hu_lt, v, hv_lt, ⟨r1, hr1, hLj, y, hy, hym, hyn⟩, z, hz, hzm, hzn⟩ := hu
                      have hRvM : hpn18v_fc_reachR W' m n a' M j v :=
                        ⟨hv_lt, r1, hr1, hLj, y, hy, hym, hyn⟩
                      have hRv1 : hpn18v_fc_reachR W' m n a' M1 j v := ihR v hRvM
                      have hzne2 : z ≠ y2 := by
                        intro heq
                        have hvs' : v = s' := hzn.symm.trans (heq ▸ hy2n)
                        exact hno_s' j (by omega) (hvs' ▸ hRvM)
                      have hzM1 : z ∈ M1 :=
                        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzne2, hz⟩)
                      exact ⟨hu_lt, v, hv_lt, hRv1.2, z, hzM1, hzm, hzn⟩
                    refine ⟨hL, ?_⟩
                    intro v hv
                    obtain ⟨hv_lt, u, hu, hLu, y, hy, hym, hyn⟩ := hv
                    have hyne1 : y ≠ y1 := by
                      intro heq
                      have hvs : v = s := hyn.symm.trans (heq ▸ hy1n)
                      exact hno_s (j + 1) hj_le (hvs ▸ ⟨hv_lt, u, hu, hLu, y, hy, hym, hyn⟩)
                    have hyM1 : y ∈ W' \ M1 := by
                      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1, ?_⟩
                      intro hmem
                      rcases Finset.mem_insert.mp hmem with rfl | hmem2
                      · exact hyne1 rfl
                      · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_of_mem_erase hmem2)
                    exact ⟨hv_lt, u, hu, hL u hLu, y, hyM1, hym, hyn⟩
              have hRs'1 : hpn18v_fc_reachR W' m n a' M1 j0 s' := (htransfer j0 le_rfl).2 s' hj0_reach
              obtain ⟨M', hval', hcard'⟩ := ih j0 (by omega) M1 hval1 s' hRs'1 hds1
              exact ⟨M', hval', by omega⟩

theorem Conjectures.Goldbach.Hpn18vForcedCut : (by
  classical
  exact
    ∀ (W : Finset ℕ) (x m n : ℕ) (a b : ℕ → ℕ), x ∈ W → 0 < m → 0 < n →
    let loss := fun (T : Finset ℕ) (l : ℕ) (c : ℕ → ℕ) =>
      ∑ r ∈ Finset.range l, Nat.dist (T.filter (fun y => y % l = r)).card (c r)
    let E := fun T => loss T m a + loss T n b
    let C := fun (I J : Finset ℕ) =>
      (∑ r ∈ Finset.range m \ I, (a r - (if x % m = r then 1 else 0))) +
      (∑ r ∈ J, (b r - (if x % n = r then 1 else 0))) +
      ((W.erase x).filter (fun y => y % m ∈ I ∧ y % n ∉ J)).card
    ∃ T ⊆ W, x ∈ T ∧ ∃ I ⊆ Finset.range m, ∃ J ⊆ Finset.range n,
     E T + 2 * C I J = E {x} ∧
     (∀ U ⊆ W, x ∈ U → E T ≤ E U) ∧
     (∀ A ⊆ Finset.range m, ∀ B ⊆ Finset.range n, C I J ≤ C A B)) := by
  classical
  dsimp only
  intro W x m n a b hxW hm hn
  set W' := W.erase x
  set a' : ℕ → ℕ := fun r => a r - if x % m = r then 1 else 0
  set b' : ℕ → ℕ := fun s => b s - if x % n = s then 1 else 0
  set loss := fun (T : Finset ℕ) (l : ℕ) (c : ℕ → ℕ) =>
    ∑ r ∈ Finset.range l, Nat.dist (T.filter (fun y => y % l = r)).card (c r)
  set E := fun T => loss T m a + loss T n b
  set C := fun (I J : Finset ℕ) =>
    (∑ r ∈ Finset.range m \ I, a' r) +
    (∑ r ∈ J, b' r) +
    (W'.filter (fun y => y % m ∈ I ∧ y % n ∉ J)).card
  have hloss_id : ∀ (U : Finset ℕ) (l : ℕ) (c : ℕ → ℕ), x ∈ U → 0 < l →
      loss U l c + 2 * (∑ r ∈ Finset.range l,
        min (hpn18v_fc_deg (U.erase x) l r) (c r - if x % l = r then 1 else 0)) =
      loss {x} l c + (U.erase x).card := by
    intro U l c hxU hl
    have hpt : ∀ r ∈ Finset.range l,
        Nat.dist (U.filter (fun y => y % l = r)).card (c r) +
          2 * min (hpn18v_fc_deg (U.erase x) l r) (c r - if x % l = r then 1 else 0) =
        Nat.dist (({x} : Finset ℕ).filter (fun y => y % l = r)).card (c r) +
          hpn18v_fc_deg (U.erase x) l r := by
      intro r _
      have hUcard : (U.filter (fun y => y % l = r)).card =
          (if x % l = r then 1 else 0) + hpn18v_fc_deg (U.erase x) l r := by
        have h1 := hpn18v_fc_deg_insert (M := U.erase x) (y := x) (l := l) (r := r)
          (Finset.notMem_erase x U)
        rw [Finset.insert_erase hxU] at h1
        change hpn18v_fc_deg U l r = _
        omega
      have hxcard : (({x} : Finset ℕ).filter (fun y => y % l = r)).card =
          if x % l = r then 1 else 0 := by
        by_cases h : x % l = r <;> simp [h, Finset.filter_singleton]
      rw [hUcard, hxcard]
      exact hpn18v_fc_dist_add_two_min (by split_ifs <;> omega)
    have hsum := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have hbins : (∑ r ∈ Finset.range l, hpn18v_fc_deg (U.erase x) l r) = (U.erase x).card :=
      hpn18v_fc_sum_bins (U.erase x) hl
    rw [hbins] at hsum
    exact hsum
  have hE_id : ∀ U : Finset ℕ, x ∈ U →
      E U + 2 * ((∑ r ∈ Finset.range m, min (hpn18v_fc_deg (U.erase x) m r) (a' r)) +
                 (∑ s ∈ Finset.range n, min (hpn18v_fc_deg (U.erase x) n s) (b' s))) =
      E {x} + 2 * (U.erase x).card := by
    intro U hxU
    have hm_id := hloss_id U m a hxU hm
    have hn_id := hloss_id U n b hxU hn
    change loss U m a + 2 * (∑ r ∈ Finset.range m, min (hpn18v_fc_deg (U.erase x) m r) (a' r)) =
      loss {x} m a + (U.erase x).card at hm_id
    change loss U n b + 2 * (∑ s ∈ Finset.range n, min (hpn18v_fc_deg (U.erase x) n s) (b' s)) =
      loss {x} n b + (U.erase x).card at hn_id
    change loss U m a + loss U n b + _ = loss {x} m a + loss {x} n b + _
    omega
  have hweak : ∀ U ⊆ W, x ∈ U → ∀ A ⊆ Finset.range m, ∀ B ⊆ Finset.range n,
      E {x} ≤ E U + 2 * C A B := by
    intro U hUW hxU A hAm B hBn
    set U' := U.erase x
    have hU'W' : U' ⊆ W' := Finset.erase_subset_erase x hUW
    have hpartA : (∑ r ∈ Finset.range m, min (hpn18v_fc_deg U' m r) (a' r)) ≤
        (∑ r ∈ Finset.range m \ A, a' r) + (U'.filter (fun y => y % m ∈ A)).card := by
      have hdisj : Disjoint (Finset.range m \ A) A := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        exact (Finset.mem_sdiff.mp hr1).2 hr2
      have hunion : (Finset.range m \ A) ∪ A = Finset.range m := Finset.sdiff_union_of_subset hAm
      calc (∑ r ∈ Finset.range m, min (hpn18v_fc_deg U' m r) (a' r))
        _ = ∑ r ∈ (Finset.range m \ A) ∪ A, min (hpn18v_fc_deg U' m r) (a' r) := by rw [hunion]
        _ = (∑ r ∈ Finset.range m \ A, min (hpn18v_fc_deg U' m r) (a' r)) +
            (∑ r ∈ A, min (hpn18v_fc_deg U' m r) (a' r)) := Finset.sum_union hdisj
        _ ≤ (∑ r ∈ Finset.range m \ A, a' r) + (U'.filter (fun y => y % m ∈ A)).card := by
            refine Nat.add_le_add ?_ ?_
            · exact Finset.sum_le_sum fun r _ => min_le_right _ _
            · rw [← hpn18v_fc_sum_bins_subset U' A (l := m)]
              exact Finset.sum_le_sum fun r _ => min_le_left _ _
    have hpartB : (∑ s ∈ Finset.range n, min (hpn18v_fc_deg U' n s) (b' s)) ≤
        (∑ s ∈ B, b' s) + (U'.filter (fun y => y % n ∉ B)).card := by
      have hdisj : Disjoint B (Finset.range n \ B) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        exact (Finset.mem_sdiff.mp hs2).2 hs1
      have hunion : B ∪ (Finset.range n \ B) = Finset.range n := Finset.union_sdiff_of_subset hBn
      calc (∑ s ∈ Finset.range n, min (hpn18v_fc_deg U' n s) (b' s))
        _ = ∑ s ∈ B ∪ (Finset.range n \ B), min (hpn18v_fc_deg U' n s) (b' s) := by rw [hunion]
        _ = (∑ s ∈ B, min (hpn18v_fc_deg U' n s) (b' s)) +
            (∑ s ∈ Finset.range n \ B, min (hpn18v_fc_deg U' n s) (b' s)) := Finset.sum_union hdisj
        _ ≤ (∑ s ∈ B, b' s) + (U'.filter (fun y => y % n ∉ B)).card := by
            refine Nat.add_le_add ?_ ?_
            · exact Finset.sum_le_sum fun s _ => min_le_right _ _
            · have hfilt : (U'.filter (fun y => y % n ∈ Finset.range n \ B)) =
                  U'.filter (fun y => y % n ∉ B) := by
                ext y
                simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
                exact ⟨fun ⟨hy, _, hnot⟩ => ⟨hy, hnot⟩,
                       fun ⟨hy, hnot⟩ => ⟨hy, Nat.mod_lt y hn, hnot⟩⟩
              rw [← hfilt, ← hpn18v_fc_sum_bins_subset U' (Finset.range n \ B) (l := n)]
              exact Finset.sum_le_sum fun s _ => min_le_left _ _
    have hcards : (U'.filter (fun y => y % m ∈ A)).card + (U'.filter (fun y => y % n ∉ B)).card ≤
        U'.card + (W'.filter (fun y => y % m ∈ A ∧ y % n ∉ B)).card := by
      have h1 : (U'.filter (fun y => y % m ∈ A)).card + (U'.filter (fun y => y % n ∉ B)).card =
          ((U'.filter (fun y => y % m ∈ A)) ∪ (U'.filter (fun y => y % n ∉ B))).card +
          ((U'.filter (fun y => y % m ∈ A)) ∩ (U'.filter (fun y => y % n ∉ B))).card :=
        (Finset.card_union_add_card_inter _ _).symm
      have h2 : ((U'.filter (fun y => y % m ∈ A)) ∪ (U'.filter (fun y => y % n ∉ B))).card ≤
          U'.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have h3 : (U'.filter (fun y => y % m ∈ A)) ∩ (U'.filter (fun y => y % n ∉ B)) ⊆
          W'.filter (fun y => y % m ∈ A ∧ y % n ∉ B) := by
        intro y hy
        have hy1 := Finset.mem_filter.mp (Finset.mem_inter.mp hy).1
        have hy2 := Finset.mem_filter.mp (Finset.mem_inter.mp hy).2
        exact Finset.mem_filter.mpr ⟨hU'W' hy1.1, hy1.2, hy2.2⟩
      have h4 := Finset.card_le_card h3
      omega
    have hE : E U + 2 * ((∑ r ∈ Finset.range m, min (hpn18v_fc_deg U' m r) (a' r)) +
                         (∑ s ∈ Finset.range n, min (hpn18v_fc_deg U' n s) (b' s))) =
        E {x} + 2 * U'.card := hE_id U hxU
    have hCdef : C A B = (∑ r ∈ Finset.range m \ A, a' r) + (∑ s ∈ B, b' s) +
        (W'.filter (fun y => y % m ∈ A ∧ y % n ∉ B)).card := rfl
    omega
  set validSet : Finset (Finset ℕ) :=
    W'.powerset.filter (fun M => hpn18v_fc_valid W' m n a' b' M)
  have hempty_mem : ∅ ∈ validSet := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    refine ⟨Finset.empty_subset _, ?_, ?_⟩
    · intro r _; simp [hpn18v_fc_deg]
    · intro s _; simp [hpn18v_fc_deg]
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image validSet Finset.card ⟨∅, hempty_mem⟩
  have hMval : hpn18v_fc_valid W' m n a' b' M := (Finset.mem_filter.mp hMmem).2
  set I : Finset ℕ := (Finset.range m).filter (fun r => ∃ k, hpn18v_fc_reachL W' m n a' M k r)
  set J : Finset ℕ := (Finset.range n).filter (fun s => ∃ k, hpn18v_fc_reachR W' m n a' M k s)
  have hIm : I ⊆ Finset.range m := Finset.filter_subset _ _
  have hJn : J ⊆ Finset.range n := Finset.filter_subset _ _
  have hsatL : ∀ r ∈ Finset.range m \ I, hpn18v_fc_deg M m r = a' r := by
    intro r hr
    have hr_lt : r < m := Finset.mem_range.mp (Finset.mem_sdiff.mp hr).1
    have hnotI : r ∉ I := (Finset.mem_sdiff.mp hr).2
    have hle : hpn18v_fc_deg M m r ≤ a' r := hMval.2.1 r hr_lt
    by_contra hne
    have hlt : hpn18v_fc_deg M m r < a' r := by omega
    exact hnotI (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, 0, hr_lt, hlt⟩)
  have hsatR : ∀ s ∈ J, hpn18v_fc_deg M n s = b' s := by
    intro s hs
    have hs_lt : s < n := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    obtain ⟨k, hRk⟩ := (Finset.mem_filter.mp hs).2
    have hle : hpn18v_fc_deg M n s ≤ b' s := hMval.2.2 s hs_lt
    by_contra hne
    have hlt : hpn18v_fc_deg M n s < b' s := by omega
    obtain ⟨M', hM'val, hM'card⟩ := hpn18v_fc_augment hm hn k M hMval s hRk hlt
    have hM'mem : M' ∈ validSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'val.1, hM'val⟩
    have hle_max := hMmax M' hM'mem
    omega
  have hcross_in_M : ∀ y ∈ W', y % m ∈ I → y % n ∉ J → y ∈ M := by
    intro y hyW' hymI hynJ
    by_contra hyM
    obtain ⟨k, hLk⟩ := (Finset.mem_filter.mp hymI).2
    have hRk : hpn18v_fc_reachR W' m n a' M k (y % n) :=
      ⟨Nat.mod_lt y hn, y % m, Nat.mod_lt y hm, hLk, y, Finset.mem_sdiff.mpr ⟨hyW', hyM⟩, rfl, rfl⟩
    exact hynJ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt y hn), k, hRk⟩)
  have hback_in_I : ∀ y ∈ M, y % n ∈ J → y % m ∈ I := by
    intro y hyM hynJ
    obtain ⟨k, hRk⟩ := (Finset.mem_filter.mp hynJ).2
    have hLsucc : hpn18v_fc_reachL W' m n a' M (k + 1) (y % m) :=
      ⟨Nat.mod_lt y hm, y % n, Nat.mod_lt y hn, hRk.2, y, hyM, rfl, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt y hm), k + 1, hLsucc⟩
  have hC_eq_M : C I J = M.card := by
    set M1 := M.filter (fun y => y % m ∉ I)
    set M2 := M.filter (fun y => y % n ∈ J)
    set M3 := M.filter (fun y => y % m ∈ I ∧ y % n ∉ J)
    have hM1 : M1.card = ∑ r ∈ Finset.range m \ I, a' r := by
      have hfilt : M1 = M.filter (fun y => y % m ∈ Finset.range m \ I) := by
        ext y
        simp only [M1, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
        exact ⟨fun ⟨hy, hnot⟩ => ⟨hy, Nat.mod_lt y hm, hnot⟩, fun ⟨hy, _, hnot⟩ => ⟨hy, hnot⟩⟩
      rw [hfilt, ← hpn18v_fc_sum_bins_subset M (Finset.range m \ I) (l := m)]
      exact Finset.sum_congr rfl fun r hr => hsatL r hr
    have hM2 : M2.card = ∑ s ∈ J, b' s := by
      rw [← hpn18v_fc_sum_bins_subset M J (l := n)]
      exact Finset.sum_congr rfl fun s hs => hsatR s hs
    have hM3 : M3 = W'.filter (fun y => y % m ∈ I ∧ y % n ∉ J) := by
      ext y
      simp only [M3, Finset.mem_filter]
      exact ⟨fun ⟨hyM, h1, h2⟩ => ⟨hMval.1 hyM, h1, h2⟩,
             fun ⟨hyW', h1, h2⟩ => ⟨hcross_in_M y hyW' h1 h2, h1, h2⟩⟩
    have hd12 : Disjoint M1 M2 := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact (Finset.mem_filter.mp hy1).2 (hback_in_I y (Finset.mem_filter.mp hy2).1 (Finset.mem_filter.mp hy2).2)
    have hd123 : Disjoint (M1 ∪ M2) M3 := by
      rw [Finset.disjoint_left]
      intro y hy12 hy3
      have h3 := (Finset.mem_filter.mp hy3).2
      rcases Finset.mem_union.mp hy12 with hy1 | hy2
      · exact (Finset.mem_filter.mp hy1).2 h3.1
      · exact h3.2 (Finset.mem_filter.mp hy2).2
    have hunion : (M1 ∪ M2) ∪ M3 = M := by
      ext y
      simp only [M1, M2, M3, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : y % m ∈ I <;> by_cases h2 : y % n ∈ J <;> tauto
    have hcard : M.card = M1.card + M2.card + M3.card := by
      rw [← hunion, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
    change (∑ r ∈ Finset.range m \ I, a' r) + (∑ s ∈ J, b' s) +
      (W'.filter (fun y => y % m ∈ I ∧ y % n ∉ J)).card = M.card
    rw [← hM1, ← hM2, ← hM3, hcard]
  set T : Finset ℕ := insert x M
  have hxnotM : x ∉ M := fun h => (Finset.mem_erase.mp (hMval.1 h)).1 rfl
  have hTW : T ⊆ W := Finset.insert_subset_iff.mpr ⟨hxW, hMval.1.trans (Finset.erase_subset x W)⟩
  have hxT : x ∈ T := Finset.mem_insert_self x M
  have hTerase : T.erase x = M := Finset.erase_insert hxnotM
  have hET_eq : E T + 2 * C I J = E {x} := by
    have hE := hE_id T hxT
    rw [hTerase] at hE
    have hm_sum : (∑ r ∈ Finset.range m, min (hpn18v_fc_deg M m r) (a' r)) = M.card := by
      calc (∑ r ∈ Finset.range m, min (hpn18v_fc_deg M m r) (a' r))
        _ = ∑ r ∈ Finset.range m, hpn18v_fc_deg M m r :=
            Finset.sum_congr rfl fun r hr => min_eq_left (hMval.2.1 r (Finset.mem_range.mp hr))
        _ = M.card := hpn18v_fc_sum_bins M hm
    have hn_sum : (∑ s ∈ Finset.range n, min (hpn18v_fc_deg M n s) (b' s)) = M.card := by
      calc (∑ s ∈ Finset.range n, min (hpn18v_fc_deg M n s) (b' s))
        _ = ∑ s ∈ Finset.range n, hpn18v_fc_deg M n s :=
            Finset.sum_congr rfl fun s hs => min_eq_left (hMval.2.2 s (Finset.mem_range.mp hs))
        _ = M.card := hpn18v_fc_sum_bins M hn
    rw [hm_sum, hn_sum] at hE
    omega
  refine ⟨T, hTW, hxT, I, hIm, J, hJn, hET_eq, ?_, ?_⟩
  · intro U hUW hxU
    change E T ≤ E U
    have hw := hweak U hUW hxU I hIm J hJn
    omega
  · intro A hAm B hBn
    change C I J ≤ C A B
    have hw := hweak T hTW hxT A hAm B hBn
    omega
