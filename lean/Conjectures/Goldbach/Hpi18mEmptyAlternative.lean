import Mathlib

theorem Conjectures.Goldbach.Hpi18mEmptyAlternative : (by
  classical
  exact
    ∀ (S : Finset ℕ) (f : ℕ → ℕ) (m n t : ℕ), 0 < m → 0 < n → t ∈ S → f t = 0 →
    let C := fun (X : Finset ℕ) (p a : ℕ) => X.filter (fun i => i % p = a)
    ((∃ g : ℕ → ℕ, 0 < g t ∧ ∀ p ∈ ({m,n} : Finset ℕ), ∀ a < p,
      (∑ i ∈ C S p a, g i) = ∑ i ∈ C S p a, f i) ↔
     (∃ U V : Finset ℕ, U ⊆ S ∧ V ⊆ S ∧ Disjoint U V ∧ t ∈ U ∧
      (∀ i ∈ V, 0 < f i) ∧ ∀ p ∈ ({m,n} : Finset ℕ), ∀ a < p,
      (C U p a).card = (C V p a).card ∧ (C U p a).card ≤ 1))) := by
  classical
  intro S f m n t hm hn htS hft
  dsimp only
  constructor
  · rintro ⟨g, hgt0, hfsum⟩
    let d : ℕ → ℤ := fun i => (g i : ℤ) - (f i : ℤ)
    have hdt : 0 < d t := by
      have h1 : (0 : ℤ) < (g t : ℤ) := by exact_mod_cast hgt0
      have h2 : d t = (g t : ℤ) := by simp [d, hft]
      omega
    have hnegpos : ∀ i, d i < 0 → 0 < f i := by
      intro i hi
      have h1 : (g i : ℤ) < (f i : ℤ) := by
        dsimp [d] at hi
        omega
      have h2 : g i < f i := by exact_mod_cast h1
      omega
    have hdclass : ∀ p ∈ ({m,n} : Finset ℕ), ∀ a < p,
        ∑ i ∈ S.filter (fun i => i % p = a), d i = 0 := by
      intro p hp a ha
      let F : Finset ℕ := S.filter (fun i => i % p = a)
      have h := hfsum p hp a ha
      have hcast : (∑ i ∈ F, (g i : ℤ)) = ∑ i ∈ F, (f i : ℤ) := by
        exact_mod_cast h
      have hsub : (∑ i ∈ F, d i) = (∑ i ∈ F, (g i : ℤ)) - ∑ i ∈ F, (f i : ℤ) := by
        rw [← Finset.sum_sub_distrib]
      rw [hsub, hcast]
      simp
    let head : ℕ → ℕ := fun i => if 0 < d i then i % m else m + i % n
    let tail : ℕ → ℕ := fun i => if 0 < d i then m + i % n else i % m
    let wt : ℕ → ℤ := fun i => if 0 < d i then d i else -d i
    have hhead_lt : ∀ i, head i < m + n := by
      intro i
      dsimp [head]
      by_cases h : 0 < d i
      · simp only [h, if_true]
        have := Nat.mod_lt i hm
        omega
      · simp only [h, if_false]
        have := Nat.mod_lt i hn
        omega
    have htail_lt : ∀ i, tail i < m + n := by
      intro i
      dsimp [tail]
      by_cases h : 0 < d i
      · simp only [h, if_true]
        have := Nat.mod_lt i hn
        omega
      · simp only [h, if_false]
        have := Nat.mod_lt i hm
        omega
    have hwt_pos : ∀ i, d i ≠ 0 → 0 < wt i := by
      intro i hi
      dsimp [wt]
      by_cases h : 0 < d i
      · simp only [h, if_true]
      · simp only [h, if_false]; omega
    have hhead_m : ∀ i v, v < m → d i ≠ 0 →
        (head i = v ↔ 0 < d i ∧ i % m = v) := by
      intro i v hv hdi
      dsimp [head]
      by_cases h : 0 < d i
      · simp [h]
      · have hneg : d i < 0 := by omega
        simp only [h, if_false, not_true_eq_false, false_and, iff_false]
        intro hh
        omega
    have htail_m : ∀ i v, v < m → d i ≠ 0 →
        (tail i = v ↔ d i < 0 ∧ i % m = v) := by
      intro i v hv hdi
      dsimp [tail]
      by_cases h : 0 < d i
      · have hnot : ¬ d i < 0 := by omega
        simp only [h, if_true, hnot, false_and, iff_false]
        intro hh
        omega
      · have hneg : d i < 0 := by omega
        simp [h, hneg]
    have hhead_n : ∀ i a, a < n → d i ≠ 0 →
        (head i = m + a ↔ d i < 0 ∧ i % n = a) := by
      intro i a ha hdi
      dsimp [head]
      by_cases h : 0 < d i
      · have hnot : ¬ d i < 0 := by omega
        simp only [h, if_true, hnot, false_and, iff_false]
        intro hh
        have := Nat.mod_lt i hm
        omega
      · have hneg : d i < 0 := by omega
        simp only [h, if_false, hneg, true_and]
        constructor
        · intro hh; omega
        · intro hh; omega
    have htail_n : ∀ i a, a < n → d i ≠ 0 →
        (tail i = m + a ↔ 0 < d i ∧ i % n = a) := by
      intro i a ha hdi
      dsimp [tail]
      by_cases h : 0 < d i
      · simp only [h, if_true, true_and]
        constructor
        · intro hh; omega
        · intro hh; omega
      · have hneg : d i < 0 := by omega
        have hnot : ¬ 0 < d i := h
        simp only [h, if_false, hnot, false_and, iff_false]
        intro hh
        have := Nat.mod_lt i hm
        omega
    have hpsum : ∀ F : Finset ℕ, (∑ i ∈ F, d i = 0) →
        (∑ i ∈ F.filter (fun i => 0 < d i), d i) =
        ∑ i ∈ F.filter (fun i => d i < 0), (-d i) := by
      intro F hF
      have hsplit := Finset.sum_filter_add_sum_filter_not F (fun i => 0 < d i) d
      rw [hF] at hsplit
      have hzero : (∑ i ∈ F.filter (fun i => ¬ 0 < d i), d i) =
          ∑ i ∈ F.filter (fun i => d i < 0), d i := by
        let A := F.filter (fun i => ¬ 0 < d i)
        let B := F.filter (fun i => d i < 0)
        have hBA : B ⊆ A := by
          intro i hi
          simp only [A, B, Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, by omega⟩
        have hsd := Finset.sum_sdiff hBA (f := d)
        have hdiff : ∑ i ∈ A \ B, d i = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_sdiff] at hi
          have h1 : ¬ 0 < d i := (Finset.mem_filter.mp hi.1).2
          have h2 : ¬ d i < 0 := by
            intro hlt
            apply hi.2
            simp only [B, Finset.mem_filter]
            exact ⟨(Finset.mem_filter.mp hi.1).1, hlt⟩
          omega
        rw [hdiff, zero_add] at hsd
        exact hsd.symm
      rw [hzero] at hsplit
      rw [Finset.sum_neg_distrib]
      omega
    have hbal_v : ∀ v < m + n,
        (∑ i ∈ S.filter (fun i => d i ≠ 0 ∧ head i = v), wt i) =
        (∑ i ∈ S.filter (fun i => d i ≠ 0 ∧ tail i = v), wt i) := by
      intro v hv
      by_cases hvm : v < m
      · let F : Finset ℕ := S.filter (fun i => i % m = v)
        have hdF : ∑ i ∈ F, d i = 0 := hdclass m (by simp) v hvm
        have heq_in : S.filter (fun i => d i ≠ 0 ∧ head i = v) =
            F.filter (fun i => 0 < d i) := by
          ext i
          simp only [F, Finset.mem_filter]
          constructor
          · rintro ⟨hiS, hdi, hhead⟩
            exact ⟨⟨hiS, (hhead_m i v hvm hdi).mp hhead |>.2⟩,
              ((hhead_m i v hvm hdi).mp hhead).1⟩
          · rintro ⟨⟨hiS, himod⟩, hpos⟩
            exact ⟨hiS, by omega, (hhead_m i v hvm (by omega)).mpr ⟨hpos, himod⟩⟩
        have heq_out : S.filter (fun i => d i ≠ 0 ∧ tail i = v) =
            F.filter (fun i => d i < 0) := by
          ext i
          simp only [F, Finset.mem_filter]
          constructor
          · rintro ⟨hiS, hdi, htail⟩
            have hh := (htail_m i v hvm hdi).mp htail
            exact ⟨⟨hiS, hh.2⟩, hh.1⟩
          · rintro ⟨⟨hiS, himod⟩, hneg⟩
            exact ⟨hiS, by omega, (htail_m i v hvm (by omega)).mpr ⟨hneg, himod⟩⟩
        rw [heq_in, heq_out]
        have hin : (∑ i ∈ F.filter (fun i => 0 < d i), wt i) =
            ∑ i ∈ F.filter (fun i => 0 < d i), d i := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : 0 < d i := (Finset.mem_filter.mp hi).2
          dsimp [wt]
          rw [if_pos hi']
        have hout : (∑ i ∈ F.filter (fun i => d i < 0), wt i) =
            ∑ i ∈ F.filter (fun i => d i < 0), (-d i) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : d i < 0 := (Finset.mem_filter.mp hi).2
          dsimp [wt]
          rw [if_neg (by omega : ¬ 0 < d i)]
        rw [hin, hout]
        exact hpsum F hdF
      · let a : ℕ := v - m
        have hva : v = m + a := by omega
        have han : a < n := by omega
        let F : Finset ℕ := S.filter (fun i => i % n = a)
        have hdF : ∑ i ∈ F, d i = 0 := hdclass n (by simp) a han
        have heq_in : S.filter (fun i => d i ≠ 0 ∧ head i = v) =
            F.filter (fun i => d i < 0) := by
          ext i
          simp only [F, Finset.mem_filter]
          constructor
          · rintro ⟨hiS, hdi, hhead⟩
            have hh := (hhead_n i a han hdi).mp (by rw [← hva]; exact hhead)
            exact ⟨⟨hiS, hh.2⟩, hh.1⟩
          · rintro ⟨⟨hiS, himod⟩, hneg⟩
            exact ⟨hiS, by omega,
              (hhead_n i a han (by omega)).mpr ⟨hneg, himod⟩ |>.trans (by rw [hva])⟩
        have heq_out : S.filter (fun i => d i ≠ 0 ∧ tail i = v) =
            F.filter (fun i => 0 < d i) := by
          ext i
          simp only [F, Finset.mem_filter]
          constructor
          · rintro ⟨hiS, hdi, htail⟩
            have hh := (htail_n i a han hdi).mp (by rw [← hva]; exact htail)
            exact ⟨⟨hiS, hh.2⟩, hh.1⟩
          · rintro ⟨⟨hiS, himod⟩, hpos⟩
            exact ⟨hiS, by omega,
              (htail_n i a han (by omega)).mpr ⟨hpos, himod⟩ |>.trans (by rw [hva])⟩
        rw [heq_in, heq_out]
        have hin : (∑ i ∈ F.filter (fun i => d i < 0), wt i) =
            ∑ i ∈ F.filter (fun i => d i < 0), (-d i) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : d i < 0 := (Finset.mem_filter.mp hi).2
          dsimp [wt]
          rw [if_neg (by omega : ¬ 0 < d i)]
        have hout : (∑ i ∈ F.filter (fun i => 0 < d i), wt i) =
            ∑ i ∈ F.filter (fun i => 0 < d i), d i := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : 0 < d i := (Finset.mem_filter.mp hi).2
          dsimp [wt]
          rw [if_pos hi']
        rw [hin, hout]
        exact (hpsum F hdF).symm
    let K : ℕ := m + n
    let VS : Finset ℕ := Finset.range (m + n)
    let step : Finset ℕ → Finset ℕ := fun X =>
      X ∪ (S.filter (fun i => d i ≠ 0 ∧ tail i ∈ X)).image head
    let A : ℕ → Finset ℕ := fun k => Nat.rec {head t} (fun _ X => step X) k
    have hA0 : A 0 = {head t} := rfl
    have hAsucc : ∀ k, A (k + 1) = step (A k) := fun k => rfl
    have hAsubstep : ∀ k, A k ⊆ A (k + 1) := by
      intro k z hz
      rw [hAsucc]
      exact Finset.mem_union_left _ hz
    have hAmono : ∀ k l, k ≤ l → A k ⊆ A l := by
      intro k l hkl
      induction l with
      | zero =>
          have hk : k = 0 := Nat.eq_zero_of_le_zero hkl
          subst hk
          exact Finset.Subset.refl _
      | succ l ih =>
          by_cases h : k ≤ l
          · exact (ih h).trans (hAsubstep l)
          · have hk : k = l + 1 := by omega
            subst hk
            exact Finset.Subset.refl _
    have hAsubVS : ∀ k, A k ⊆ VS := by
      intro k
      induction k with
      | zero =>
          intro z hz
          rw [hA0] at hz
          simp only [Finset.mem_singleton] at hz
          subst hz
          simp only [VS, Finset.mem_range]
          exact hhead_lt t
      | succ k ih =>
          intro z hz
          rw [hAsucc] at hz
          simp only [step, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hz
          rcases hz with hz | ⟨i, ⟨hiS, hdi, hti⟩, rfl⟩
          · exact ih hz
          · simp only [VS, Finset.mem_range]
            exact hhead_lt i
    have hA0card : (A 0).card = 1 := by
      rw [hA0]
      simp
    have hAeq_beyond : ∀ k j, A k = A (k + 1) → k ≤ j → A j = A k := by
      intro k j hkj hle
      induction j with
      | zero =>
          have hk : k = 0 := Nat.eq_zero_of_le_zero hle
          subst hk
          rfl
      | succ j ih =>
          by_cases hje : j < k
          · have hk : k = j + 1 := by omega
            subst hk
            rfl
          · have hkj' : k ≤ j := by omega
            have ih' := ih hkj'
            rw [hAsucc, ih', ← hAsucc]
            exact hkj.symm
    have hstable : A K = A (K + 1) := by
      rcases Classical.em (A K = A (K + 1)) with hEq | hne
      · exact hEq
      · exfalso
        have hstrict : ∀ k ≤ K, A k ≠ A (k + 1) := by
          intro k hk hEk
          exact hne (by
            have h1 : A K = A k := hAeq_beyond k K hEk hk
            have h2 : A (K + 1) = A k := hAeq_beyond k (K + 1) hEk (by omega)
            exact h1.trans h2.symm)
        have hcardlow : ∀ k ≤ K + 1, k + 1 ≤ (A k).card := by
          intro k hk
          induction k with
          | zero =>
              rw [hA0]
              simp
          | succ k ih =>
              have hk' : k ≤ K := by omega
              have hsub := hAsubstep k
              have hlt : (A k).card < (A (k + 1)).card := by
                apply Finset.card_lt_card
                rw [Finset.ssubset_iff_subset_ne]
                exact ⟨hsub, hstrict k hk'⟩
              have := ih (by omega)
              omega
        have hle := Finset.card_le_card (hAsubVS (K + 1))
        have hVS_card : VS.card = K := by
          simp [VS, K]
        have h1 := hcardlow (K + 1) (by omega)
        omega
    have hclosed : ∀ i, i ∈ S → d i ≠ 0 → tail i ∈ A K → head i ∈ A K := by
      intro i hiS hdi hti
      have hmem : head i ∈ step (A K) := by
        simp only [step, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        exact Or.inr ⟨i, ⟨hiS, hdi, hti⟩, rfl⟩
      have hEq : step (A K) = A K := hstable.symm
      rwa [hEq] at hmem
    have hwt_nonneg : ∀ i, d i ≠ 0 → 0 ≤ wt i := by
      intro i hi
      have hp := hwt_pos i hi
      omega
    have htailR : tail t ∈ A K := by
      rcases Classical.em (tail t ∈ A K) with hmemR | hnot
      · exact hmemR
      · exfalso
        let R : Finset ℕ := A K
        let Sp : Finset ℕ := S.filter (fun i => d i ≠ 0)
        let In : Finset ℕ := by
          classical
          exact S.filter (fun i => d i ≠ 0 ∧ head i ∈ R)
        let Out : Finset ℕ := by
          classical
          exact S.filter (fun i => d i ≠ 0 ∧ tail i ∈ R)
        have hbalR : (∑ v ∈ R, (∑ i ∈ S.filter (fun i => d i ≠ 0 ∧ head i = v), wt i)) =
            (∑ v ∈ R, (∑ i ∈ S.filter (fun i => d i ≠ 0 ∧ tail i = v), wt i)) := by
          apply Finset.sum_congr rfl
          intro v hv
          have hv' : v < m + n := by
            have := hAsubVS K hv
            simpa [VS] using this
          exact hbal_v v hv'
        have hIn_eq : (∑ v ∈ R, (∑ i ∈ S.filter (fun i => d i ≠ 0 ∧ head i = v), wt i)) =
            ∑ i ∈ In, wt i := by
          have hfib := Finset.sum_fiberwise_eq_sum_filter Sp R head wt
          have hL : ∀ v, (∑ i ∈ S.filter (fun i => d i ≠ 0 ∧ head i = v), wt i) =
              ∑ i ∈ Sp with head i = v, wt i := by
            intro v
            congr 1
            ext i
            simp only [Sp, Finset.mem_filter]
            tauto
          simp_rw [hL]
          rw [hfib]
          congr 1
          ext i
          simp only [In, Sp, Finset.mem_filter]
          tauto
        have hOut_eq : (∑ v ∈ R, (∑ i ∈ S.filter (fun i => d i ≠ 0 ∧ tail i = v), wt i)) =
            ∑ i ∈ Out, wt i := by
          have hfib := Finset.sum_fiberwise_eq_sum_filter Sp R tail wt
          have hL : ∀ v, (∑ i ∈ S.filter (fun i => d i ≠ 0 ∧ tail i = v), wt i) =
              ∑ i ∈ Sp with tail i = v, wt i := by
            intro v
            congr 1
            ext i
            simp only [Sp, Finset.mem_filter]
            tauto
          simp_rw [hL]
          rw [hfib]
          congr 1
          ext i
          simp only [Out, Sp, Finset.mem_filter]
          tauto
        rw [hIn_eq, hOut_eq] at hbalR
        have hOutSubIn : Out ⊆ In := by
          intro i hi
          simp only [Out, In, Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, hi.2.1, hclosed i hi.1 hi.2.1 hi.2.2⟩
        have htIn : t ∈ In := by
          simp only [In, Finset.mem_filter]
          refine ⟨htS, by omega, ?_⟩
          have h0 : head t ∈ A 0 := by rw [hA0]; simp
          exact hAmono 0 K (Nat.zero_le K) h0
        have htNotOut : t ∉ Out := by
          intro h
          simp only [Out, Finset.mem_filter] at h
          exact hnot h.2.2
        have hlt := Finset.sum_lt_sum_of_subset hOutSubIn htIn htNotOut
          (hwt_pos t (by omega))
          (fun j hj hjnot => hwt_nonneg j (by
            simp only [In, Finset.mem_filter] at hj
            exact hj.2.1))
        omega
    let ds : ℕ → ℕ := fun x =>
      @dite ℕ (∃ k, x ∈ A k) (Classical.propDecidable _)
        (fun h => @Nat.find (fun k => x ∈ A k) (Classical.decPred (fun k => x ∈ A k)) h)
        (fun _ => 0)
    have hds_eq : ∀ x (h : ∃ k, x ∈ A k), ds x =
        @Nat.find (fun k => x ∈ A k) (Classical.decPred (fun k => x ∈ A k)) h := by
      intro x h
      show @dite ℕ (∃ k, x ∈ A k) (Classical.propDecidable _)
        (fun h => @Nat.find (fun k => x ∈ A k) (Classical.decPred (fun k => x ∈ A k)) h)
        (fun _ => 0) = _
      rw [@dite_eq_left (∃ k, x ∈ A k) (Classical.propDecidable _) h]
    have hds_spec : ∀ x (h : ∃ k, x ∈ A k), x ∈ A (ds x) := by
      intro x h
      rw [hds_eq x h]
      exact @Nat.find_spec (fun k => x ∈ A k)
        (Classical.decPred (fun k => x ∈ A k)) h
    have hds_le_of_mem : ∀ x k, x ∈ A k → ds x ≤ k := by
      intro x k hk
      have h : ∃ j, x ∈ A j := ⟨k, hk⟩
      rw [hds_eq x h]
      exact @Nat.find_le k (fun j => x ∈ A j)
        (Classical.decPred (fun j => x ∈ A j)) h hk
    have hds_min : ∀ x (h : ∃ k, x ∈ A k), ∀ j < ds x, x ∉ A j := by
      intro x h j hj
      rw [hds_eq x h] at hj
      exact @Nat.find_min (fun k => x ∈ A k)
        (Classical.decPred (fun k => x ∈ A k)) h j hj
    have hds_zero : ∀ x ∈ A K, ds x = 0 → x = head t := by
      intro x hx h0
      have h := hds_spec x ⟨K, hx⟩
      rw [h0] at h
      rw [hA0] at h
      simpa using h
    have hds_head : ds (head t) = 0 := by
      have h0 : head t ∈ A 0 := by rw [hA0]; simp
      have hle := hds_le_of_mem (head t) 0 h0
      omega
    have hhead_tail_neq : head t ≠ tail t := by
      have hpos : 0 < d t := hdt
      dsimp only [head, tail]
      rw [if_pos hpos, if_pos hpos]
      have h1 := Nat.mod_lt t hm
      have h2 := Nat.mod_lt t hn
      omega
    let D : ℕ := ds (tail t)
    have hD_eq : D = ds (tail t) := rfl
    have hDle : D ≤ K := hds_le_of_mem (tail t) K htailR
    have hDpos : 0 < D := by
      rcases Classical.em (D = 0) with h0 | h0
      · exfalso
        have hds0 : ds (tail t) = 0 := by rw [← hD_eq]; exact h0
        have heq := hds_zero (tail t) htailR hds0
        exact hhead_tail_neq heq.symm
      · omega
    have hpred : ∀ y ∈ A K, 0 < ds y →
        ∃ i, i ∈ S ∧ d i ≠ 0 ∧ tail i ∈ A (ds y - 1) ∧ head i = y := by
      intro y hy hpos
      have hmem : y ∈ A (ds y) := hds_spec y ⟨K, hy⟩
      have hnotprev : y ∉ A (ds y - 1) := by
        refine hds_min y ⟨K, hy⟩ (ds y - 1) ?_
        omega
      have hsucc : A (ds y) = step (A (ds y - 1)) := by
        have hd : ds y = (ds y - 1) + 1 := by omega
        rw [hd]
        exact hAsucc (ds y - 1)
      rw [hsucc] at hmem
      simp only [step, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hmem
      rcases hmem with hmem | ⟨i, ⟨hiS, hdi, hti⟩, hhead⟩
      · exact absurd hmem hnotprev
      · exact ⟨i, hiS, hdi, hti, hhead⟩
    have hpred_ex : ∀ y : ℕ, ∃ i : ℕ,
        (y ∈ A K ∧ 0 < ds y ∧ i ∈ S ∧ d i ≠ 0 ∧ tail i ∈ A (ds y - 1) ∧ head i = y) ∨
        (¬ (y ∈ A K ∧ 0 < ds y) ∧ i = t) := by
      intro y
      rcases Classical.em (y ∈ A K ∧ 0 < ds y) with hc | hnc
      · obtain ⟨i, hi⟩ := hpred y hc.1 hc.2
        exact ⟨i, Or.inl ⟨hc.1, hc.2, hi⟩⟩
      · exact ⟨t, Or.inr ⟨hnc, rfl⟩⟩
    let predE : ℕ → ℕ := fun y => Classical.choose (hpred_ex y)
    have hpredE_spec : ∀ y : ℕ,
        (y ∈ A K ∧ 0 < ds y ∧ predE y ∈ S ∧ d (predE y) ≠ 0 ∧
          tail (predE y) ∈ A (ds y - 1) ∧ head (predE y) = y) ∨
        (¬ (y ∈ A K ∧ 0 < ds y) ∧ predE y = t) :=
      fun y => Classical.choose_spec (hpred_ex y)
    have hpredE_good : ∀ y ∈ A K, 0 < ds y →
        predE y ∈ S ∧ d (predE y) ≠ 0 ∧
          tail (predE y) ∈ A (ds y - 1) ∧ head (predE y) = y := by
      intro y hy hpos
      rcases hpredE_spec y with h | h
      · exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
      · exact absurd ⟨hy, hpos⟩ h.1
    let vnext : ℕ → ℕ := fun y => tail (predE y)
    let xseq : ℕ → ℕ := fun n => Nat.rec (tail t) (fun _ x => vnext x) n
    have hx0 : xseq 0 = tail t := rfl
    have hxsucc : ∀ n, xseq (n + 1) = vnext (xseq n) := fun n => rfl
    have hstep_mem : ∀ y ∈ A K, 0 < ds y → vnext y ∈ A K := by
      intro y hy hpos
      obtain ⟨_, _, hti, _⟩ := hpredE_good y hy hpos
      exact hAmono (ds y - 1) K (by have h := hds_le_of_mem y K hy; omega) hti
    have hstep_ds : ∀ y ∈ A K, 0 < ds y → ds (vnext y) ≤ ds y - 1 := by
      intro y hy hpos
      obtain ⟨_, _, hti, _⟩ := hpredE_good y hy hpos
      exact hds_le_of_mem (vnext y) (ds y - 1) hti
    have hind : ∀ n, n ≤ D → (∃ j ≤ n, ds (xseq j) = 0) ∨
        (xseq n ∈ A K ∧ ds (xseq n) ≤ D - n) := by
      intro n
      induction n with
      | zero =>
          intro _
          rcases Classical.em (ds (xseq 0) = 0) with h0 | h0
          · exact Or.inl ⟨0, by omega, h0⟩
          · refine Or.inr ⟨?_, ?_⟩
            · rw [hx0]; exact htailR
            · rw [hx0]; exact le_of_eq hD_eq
      | succ n ih =>
          intro hn
          rcases ih (by omega) with ⟨j, hj, hzero⟩ | ⟨hmem, hle⟩
          · exact Or.inl ⟨j, by omega, hzero⟩
          · rcases Classical.em (ds (xseq n) = 0) with hz | hnz
            · exact Or.inl ⟨n, by omega, hz⟩
            · have hpos : 0 < ds (xseq n) := by omega
              have hmem' := hstep_mem (xseq n) hmem hpos
              have hds' := hstep_ds (xseq n) hmem hpos
              refine Or.inr ⟨?_, ?_⟩
              · rw [hxsucc n]; exact hmem'
              · rw [hxsucc n]; omega
    have h_exists_zero : ∃ n, ds (xseq n) = 0 := by
      rcases hind D (le_refl D) with ⟨j, _, hz⟩ | ⟨_, hle⟩
      · exact ⟨j, hz⟩
      · exact ⟨D, by omega⟩
    have hex_le : ∃ j, j ≤ D ∧ ds (xseq j) = 0 := by
      rcases hind D (le_refl D) with ⟨j, hj, hz⟩ | ⟨_, hle⟩
      · exact ⟨j, hj, hz⟩
      · exact ⟨D, le_refl D, by omega⟩
    let r : ℕ := Nat.find h_exists_zero
    have hr_spec : ds (xseq r) = 0 := Nat.find_spec h_exists_zero
    have hr_min : ∀ j < r, ds (xseq j) ≠ 0 := by
      intro j hj
      exact Nat.find_min h_exists_zero hj
    have hr_le : r ≤ D := by
      rcases hex_le with ⟨j, hjD, hj0⟩
      have hle : r ≤ j := Nat.find_le hj0
      omega
    have hr_pos : 0 < r := by
      rcases Classical.em (r = 0) with h0 | h0
      · exfalso
        have hds0 : ds (xseq 0) = 0 := by
          have h := hr_spec
          rw [h0] at h
          exact h
        rw [hx0] at hds0
        have : D = 0 := by rw [hD_eq]; exact hds0
        omega
      · omega
    have hx_AK_le_r : ∀ j ≤ r, xseq j ∈ A K := by
      intro j hj
      induction j with
      | zero => rw [hx0]; exact htailR
      | succ j ih =>
          have hjr : j < r := by omega
          have ih' := ih (by omega)
          have hnz : ds (xseq j) ≠ 0 := hr_min j hjr
          have hpos : 0 < ds (xseq j) := by omega
          have hmem := hstep_mem (xseq j) ih' hpos
          rw [hxsucc j]
          exact hmem
    have hr_xr : xseq r = head t := hds_zero (xseq r) (hx_AK_le_r r (le_refl r)) hr_spec
    have hx_dec : ∀ v u, u ≤ v → v ≤ r → ds (xseq v) + (v - u) ≤ ds (xseq u) := by
      intro v
      induction v with
      | zero =>
          intro u huv _
          have hu0 : u = 0 := by omega
          subst hu0
          simp
      | succ v ih =>
          intro u huv hvr
          rcases Classical.em (u = v + 1) with heq | hne
          · subst heq; simp
          · have huv' : u ≤ v := by omega
            have hvr' : v ≤ r := by omega
            have hih := ih u huv' hvr'
            have hlt : v < r := by omega
            have hnz : ds (xseq v) ≠ 0 := hr_min v hlt
            have hpos : 0 < ds (xseq v) := by omega
            have hmem : xseq v ∈ A K := hx_AK_le_r v (by omega)
            have hds' := hstep_ds (xseq v) hmem hpos
            rw [← hxsucc v] at hds'
            omega
    have hx_inj : ∀ u v, u ≤ r → v ≤ r → xseq u = xseq v → u = v := by
      intro u v hur hvr heq
      rcases Nat.lt_trichotomy u v with hlt | hEq | hgt
      · exfalso
        have hdec := hx_dec v u (le_of_lt hlt) hvr
        rw [heq] at hdec
        omega
      · exact hEq
      · exfalso
        have hdec := hx_dec u v (le_of_lt hgt) hur
        rw [heq] at hdec
        omega
    let m1 : ℕ := r + 1
    let cfun : ℕ → ℕ := fun k => if k ≤ r then xseq (r - k) else 0
    let gfun : ℕ → ℕ := fun k => if k < r then predE (xseq (r - 1 - k)) else if k = r then t else 0
    let succF : ℕ → ℕ := fun k => if k < r then k + 1 else 0
    let predF : ℕ → ℕ := fun k => if k = 0 then r else k - 1
    have hm1_le : ∀ k < m1, k ≤ r := by
      intro k hk
      simp only [m1] at hk
      omega
    have hm1_pos : 0 < m1 := by simp [m1]
    have hcfun_lt : ∀ k < m1, cfun k = xseq (r - k) := by
      intro k hk
      have hk' : k ≤ r := hm1_le k hk
      simp only [cfun]
      rw [if_pos hk']
    have hgfun_lt : ∀ k < r, gfun k = predE (xseq (r - 1 - k)) := by
      intro k hk
      simp only [gfun]
      rw [if_pos hk]
    have hgfun_eqr : gfun r = t := by
      simp only [gfun]
      rw [if_neg (lt_irrefl r)]
      simp
    have hsuccF_lt : ∀ k < m1, succF k < m1 := by
      intro k hk
      simp only [succF]
      rcases Classical.em (k < r) with h | h
      · rw [if_pos h]
        simp only [m1] at hk ⊢
        omega
      · rw [if_neg h]
        omega
    have hpredF_lt : ∀ k < m1, predF k < m1 := by
      intro k hk
      simp only [predF]
      rcases Classical.em (k = 0) with h | h
      · rw [if_pos h]
        simp only [m1] at hk ⊢
        omega
      · rw [if_neg h]
        simp only [m1] at hk ⊢
        omega
    have hpredF_succF : ∀ k < m1, predF (succF k) = k := by
      intro k hk
      simp only [succF, predF]
      rcases Classical.em (k < r) with h | h
      · rw [if_pos h]
        have hk0 : k + 1 ≠ 0 := by omega
        rw [if_neg hk0]
        omega
      · rw [if_neg h]
        have hkeq : k = r := by
          simp only [m1] at hk
          omega
        simp
        omega
    have hsuccF_predF : ∀ k < m1, succF (predF k) = k := by
      intro k hk
      rcases Classical.em (k = 0) with h | h
      · subst h
        have h1 : predF 0 = r := by simp only [predF]; simp
        rw [h1]
        have h2 : succF r = 0 := by simp only [succF]; rw [if_neg (lt_irrefl r)]
        exact h2
      · have h1 : predF k = k - 1 := by simp only [predF]; rw [if_neg h]
        rw [h1]
        have hlt : k - 1 < r := by simp only [m1] at hk; omega
        have h2 : succF (k - 1) = (k - 1) + 1 := by simp only [succF]; rw [if_pos hlt]
        rw [h2]
        omega
    have hsuccF_inj : ∀ k < m1, ∀ l < m1, succF k = succF l → k = l := by
      intro k hk l hl h
      have h1 := congrArg predF h
      rw [hpredF_succF k hk, hpredF_succF l hl] at h1
      exact h1
    have hg_tail : ∀ k < m1, tail (gfun k) = cfun k := by
      intro k hk
      rcases Classical.em (k < r) with hlt | hge
      · rw [hgfun_lt k hlt]
        have hv : tail (predE (xseq (r - 1 - k))) = vnext (xseq (r - 1 - k)) := rfl
        rw [hv, ← hxsucc (r - 1 - k)]
        have hidx : r - 1 - k + 1 = r - k := by omega
        rw [hidx, hcfun_lt k hk]
      · have hkeq : k = r := by
          simp only [m1] at hk
          omega
        subst hkeq
        rw [hgfun_eqr]
        have hcr := hcfun_lt r (by simp [m1])
        rw [hcr]
        have hrz : r - r = 0 := by omega
        rw [hrz, hx0]
    have hg_head : ∀ k < m1, head (gfun k) = cfun (succF k) := by
      intro k hk
      rcases Classical.em (k < r) with hlt | hge
      · rw [hgfun_lt k hlt]
        have hk1 : r - 1 - k < r := by omega
        have hmem : xseq (r - 1 - k) ∈ A K := hx_AK_le_r (r - 1 - k) (by omega)
        have hnz : ds (xseq (r - 1 - k)) ≠ 0 := hr_min (r - 1 - k) hk1
        have hpos : 0 < ds (xseq (r - 1 - k)) := by omega
        obtain ⟨_, _, _, hhead_eq⟩ := hpredE_good (xseq (r - 1 - k)) hmem hpos
        rw [hhead_eq]
        have hs : succF k = k + 1 := by simp only [succF]; rw [if_pos hlt]
        rw [hs, hcfun_lt (k + 1) (by simp only [m1]; omega)]
        have hidx : r - (k + 1) = r - 1 - k := by omega
        rw [hidx]
      · have hkeq : k = r := by
          simp only [m1] at hk
          omega
        subst hkeq
        rw [hgfun_eqr]
        have hs : succF r = 0 := by simp only [succF]; rw [if_neg (lt_irrefl r)]
        rw [hs]
        have hc0 := hcfun_lt 0 (by simp [m1])
        rw [hc0]
        have hrz : r - 0 = r := by omega
        rw [hrz, hr_xr]
    have hg_SS : ∀ k < m1, gfun k ∈ S ∧ d (gfun k) ≠ 0 := by
      intro k hk
      rcases Classical.em (k < r) with hlt | hge
      · rw [hgfun_lt k hlt]
        have hk1 : r - 1 - k < r := by omega
        have hmem : xseq (r - 1 - k) ∈ A K := hx_AK_le_r (r - 1 - k) (by omega)
        have hnz : ds (xseq (r - 1 - k)) ≠ 0 := hr_min (r - 1 - k) hk1
        have hpos : 0 < ds (xseq (r - 1 - k)) := by omega
        obtain ⟨hS, hdne, _, _⟩ := hpredE_good (xseq (r - 1 - k)) hmem hpos
        exact ⟨hS, hdne⟩
      · have hkeq : k = r := by
          simp only [m1] at hk
          omega
        subst hkeq
        rw [hgfun_eqr]
        exact ⟨htS, by omega⟩
    have hcfun_inj : ∀ k < m1, ∀ l < m1, cfun k = cfun l → k = l := by
      intro k hk l hl h
      rw [hcfun_lt k hk, hcfun_lt l hl] at h
      have hk' := hm1_le k hk
      have hl' := hm1_le l hl
      have h1 := hx_inj (r - k) (r - l) (by omega) (by omega) h
      omega
    have hgfun_inj : ∀ k < m1, ∀ l < m1, gfun k = gfun l → k = l := by
      intro k hk l hl h
      have ht : tail (gfun k) = tail (gfun l) := by rw [h]
      rw [hg_tail k hk, hg_tail l hl] at ht
      exact hcfun_inj k hk l hl ht
    let Ecyc : Finset ℕ := (Finset.range m1).image gfun
    have hEcyc_def : Ecyc = (Finset.range m1).image gfun := rfl
    have hEcard_head : ∀ v : ℕ,
        (Ecyc.filter (fun e => head e = v)).card =
        ((Finset.range m1).filter (fun k => cfun (succF k) = v)).card := by
      intro v
      rw [hEcyc_def, Finset.filter_image]
      have hinj : Set.InjOn gfun
          ↑((Finset.range m1).filter (fun k => head (gfun k) = v)) := by
        intro a ha b hb hab
        obtain ⟨ha1, _⟩ := Finset.mem_filter.mp ha
        obtain ⟨hb1, _⟩ := Finset.mem_filter.mp hb
        exact hgfun_inj a (Finset.mem_range.mp ha1) b (Finset.mem_range.mp hb1) hab
      rw [Finset.card_image_of_injOn hinj]
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro k hk
      have hkm : k < m1 := Finset.mem_range.mp hk
      rw [hg_head k hkm]
    have hEcard_tail : ∀ v : ℕ,
        (Ecyc.filter (fun e => tail e = v)).card =
        ((Finset.range m1).filter (fun k => cfun k = v)).card := by
      intro v
      rw [hEcyc_def, Finset.filter_image]
      have hinj : Set.InjOn gfun
          ↑((Finset.range m1).filter (fun k => tail (gfun k) = v)) := by
        intro a ha b hb hab
        obtain ⟨ha1, _⟩ := Finset.mem_filter.mp ha
        obtain ⟨hb1, _⟩ := Finset.mem_filter.mp hb
        exact hgfun_inj a (Finset.mem_range.mp ha1) b (Finset.mem_range.mp hb1) hab
      rw [Finset.card_image_of_injOn hinj]
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro k hk
      have hkm : k < m1 := Finset.mem_range.mp hk
      rw [hg_tail k hkm]
    have hsucc_card : ∀ v : ℕ,
        ((Finset.range m1).filter (fun k => cfun (succF k) = v)).card =
        ((Finset.range m1).filter (fun k => cfun k = v)).card := by
      intro v
      refine Finset.card_bij (fun k hk => succF k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        obtain ⟨hkm, hcv⟩ := hk
        exact ⟨hsuccF_lt k hkm, hcv⟩
      · intro a ha b hb hab
        have ham : a < m1 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hbm : b < m1 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        exact hsuccF_inj a ham b hbm hab
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_range] at hb
        obtain ⟨hbm, hcv⟩ := hb
        refine ⟨predF b, ?_, hsuccF_predF b hbm⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨hpredF_lt b hbm, ?_⟩
        rw [hsuccF_predF b hbm]
        exact hcv
    have hcfun_one : ∀ v : ℕ,
        ((Finset.range m1).filter (fun k => cfun k = v)).card ≤ 1 := by
      intro v
      rw [Finset.card_le_one]
      intro a ha b hb
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
      exact hcfun_inj a (Finset.mem_range.mp ha1) b (Finset.mem_range.mp hb1)
        (by rw [ha2, hb2])
    have hE_v_cards : ∀ v : ℕ,
        (Ecyc.filter (fun e => head e = v)).card =
          (Ecyc.filter (fun e => tail e = v)).card ∧
        (Ecyc.filter (fun e => head e = v)).card ≤ 1 := by
      intro v
      constructor
      · rw [hEcard_head v, hEcard_tail v, hsucc_card v]
      · rw [hEcard_head v, hsucc_card v]
        exact hcfun_one v
    let U : Finset ℕ := Ecyc.filter (fun i => 0 < d i)
    let V : Finset ℕ := Ecyc.filter (fun i => d i < 0)
    have hE_dne : ∀ e ∈ Ecyc, d e ≠ 0 := by
      intro e he
      rw [hEcyc_def] at he
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
      exact (hg_SS k (Finset.mem_range.mp hk)).2
    have hE_S : ∀ e ∈ Ecyc, e ∈ S := by
      intro e he
      rw [hEcyc_def] at he
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
      exact (hg_SS k (Finset.mem_range.mp hk)).1
    have hU_sub : U ⊆ S := by
      intro e he
      obtain ⟨heE, _⟩ := Finset.mem_filter.mp he
      exact hE_S e heE
    have hV_sub : V ⊆ S := by
      intro e he
      obtain ⟨heE, _⟩ := Finset.mem_filter.mp he
      exact hE_S e heE
    have hdisj : Disjoint U V := by
      apply Finset.disjoint_left.mpr
      intro e heU heV
      obtain ⟨_, hpos⟩ := Finset.mem_filter.mp heU
      obtain ⟨_, hneg⟩ := Finset.mem_filter.mp heV
      omega
    have htU : t ∈ U := by
      have htE : t ∈ Ecyc := by
        rw [hEcyc_def]
        apply Finset.mem_image.mpr
        refine ⟨r, ?_, hgfun_eqr⟩
        simp only [Finset.mem_range, m1]
        omega
      exact Finset.mem_filter.mpr ⟨htE, hdt⟩
    have hVpos : ∀ e ∈ V, 0 < f e := by
      intro e he
      obtain ⟨_, hneg⟩ := Finset.mem_filter.mp he
      exact hnegpos e hneg
    have hUm_eq : ∀ a < m,
        (U.filter (fun e => e % m = a)) = Ecyc.filter (fun e => head e = a) := by
      intro a ha
      ext e
      simp only [U, Finset.mem_filter]
      constructor
      · rintro ⟨⟨heE, hpos⟩, hmod⟩
        exact ⟨heE, (hhead_m e a ha (hE_dne e heE)).mpr ⟨hpos, hmod⟩⟩
      · rintro ⟨heE, hhead⟩
        obtain ⟨hpos, hmod⟩ := (hhead_m e a ha (hE_dne e heE)).mp hhead
        exact ⟨⟨heE, hpos⟩, hmod⟩
    have hVm_eq : ∀ a < m,
        (V.filter (fun e => e % m = a)) = Ecyc.filter (fun e => tail e = a) := by
      intro a ha
      ext e
      simp only [V, Finset.mem_filter]
      constructor
      · rintro ⟨⟨heE, hneg⟩, hmod⟩
        exact ⟨heE, (htail_m e a ha (hE_dne e heE)).mpr ⟨hneg, hmod⟩⟩
      · rintro ⟨heE, htail⟩
        obtain ⟨hneg, hmod⟩ := (htail_m e a ha (hE_dne e heE)).mp htail
        exact ⟨⟨heE, hneg⟩, hmod⟩
    have hUn_eq : ∀ a < n,
        (U.filter (fun e => e % n = a)) = Ecyc.filter (fun e => tail e = m + a) := by
      intro a ha
      ext e
      simp only [U, Finset.mem_filter]
      constructor
      · rintro ⟨⟨heE, hpos⟩, hmod⟩
        exact ⟨heE, (htail_n e a ha (hE_dne e heE)).mpr ⟨hpos, hmod⟩⟩
      · rintro ⟨heE, htail⟩
        obtain ⟨hpos, hmod⟩ := (htail_n e a ha (hE_dne e heE)).mp htail
        exact ⟨⟨heE, hpos⟩, hmod⟩
    have hVn_eq : ∀ a < n,
        (V.filter (fun e => e % n = a)) = Ecyc.filter (fun e => head e = m + a) := by
      intro a ha
      ext e
      simp only [V, Finset.mem_filter]
      constructor
      · rintro ⟨⟨heE, hneg⟩, hmod⟩
        exact ⟨heE, (hhead_n e a ha (hE_dne e heE)).mpr ⟨hneg, hmod⟩⟩
      · rintro ⟨heE, hhead⟩
        obtain ⟨hneg, hmod⟩ := (hhead_n e a ha (hE_dne e heE)).mp hhead
        exact ⟨⟨heE, hneg⟩, hmod⟩
    refine ⟨U, V, hU_sub, hV_sub, hdisj, htU, hVpos, ?_⟩
    intro p hp a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hpm | hpn
    · subst hpm
      rw [hUm_eq a ha, hVm_eq a ha]
      exact hE_v_cards a
    · subst hpn
      constructor
      · rw [hUn_eq a ha, hVn_eq a ha]
        exact (hE_v_cards (m + a)).1.symm
      · rw [hUn_eq a ha]
        rw [← (hE_v_cards (m + a)).1]
        exact (hE_v_cards (m + a)).2
  · rintro ⟨U, V, hUS, hVS, hdisj, htU, hVpos, hcnt⟩
    let g : ℕ → ℕ := fun i => f i + (if i ∈ U then 1 else 0) - (if i ∈ V then 1 else 0)
    refine ⟨g, ?_, ?_⟩
    · have htV : t ∉ V := fun h => Finset.disjoint_left.mp hdisj htU h
      simp [g, htU, htV, hft]
    · intro p hp a ha
      have hpoint : ∀ i, g i + (if i ∈ V then 1 else 0) = f i + (if i ∈ U then 1 else 0) := by
        intro i
        by_cases hiV : i ∈ V
        · have hiU : i ∉ U := fun h => Finset.disjoint_left.mp hdisj h hiV
          have hpos := hVpos i hiV
          simp [g, hiV, hiU]
          omega
        · by_cases hiU : i ∈ U
          · simp [g, hiV, hiU]
          · simp [g, hiV, hiU]
      let F : Finset ℕ := S.filter (fun i => i % p = a)
      have hsp : ∑ i ∈ F, (g i + (if i ∈ V then 1 else 0)) =
          ∑ i ∈ F, (f i + (if i ∈ U then 1 else 0)) :=
        Finset.sum_congr rfl (fun i _ => hpoint i)
      have hFU : F.filter (fun i => i ∈ U) = U.filter (fun i => i % p = a) := by
        ext i
        simp only [F, Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h3, h2⟩; exact ⟨⟨hUS h3, h2⟩, h3⟩
      have hFV : F.filter (fun i => i ∈ V) = V.filter (fun i => i % p = a) := by
        ext i
        simp only [F, Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h3, h2⟩; exact ⟨⟨hVS h3, h2⟩, h3⟩
      have hUsum : (∑ i ∈ F, (if i ∈ U then 1 else 0)) = (U.filter (fun i => i % p = a)).card := by
        rw [Finset.sum_boole (R := ℕ) (p := fun i => i ∈ U) (s := F)]
        rw [hFU]
        simp
      have hVsum : (∑ i ∈ F, (if i ∈ V then 1 else 0)) = (V.filter (fun i => i % p = a)).card := by
        rw [Finset.sum_boole (R := ℕ) (p := fun i => i ∈ V) (s := F)]
        rw [hFV]
        simp
      have e1 : (∑ i ∈ F, g i) + (∑ i ∈ F, (if i ∈ V then 1 else 0)) =
          (∑ i ∈ F, f i) + (∑ i ∈ F, (if i ∈ U then 1 else 0)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact hsp
      rw [hUsum, hVsum] at e1
      have hc : (U.filter (fun i => i % p = a)).card = (V.filter (fun i => i % p = a)).card := (hcnt p hp a ha).1
      change (∑ i ∈ F, g i) = ∑ i ∈ F, f i
      omega
