import Mathlib

private lemma hpo18a_hp_int_le_of_lt_add_one {c m : ℤ} (h : (c : ℚ) < (m : ℚ) + 1) :
    (c : ℚ) ≤ (m : ℚ) := by
  have hZ : c < m + 1 := by exact_mod_cast h
  have hle : c ≤ m := by omega
  exact_mod_cast hle

private lemma hpo18a_hp_int_ne_of_between {c m : ℤ} {x : ℚ}
    (h1 : (m : ℚ) < x) (h2 : x < (m : ℚ) + 1) : (c : ℚ) ≠ x := by
  intro heq
  rw [← heq] at h1 h2
  have hZ1 : m < c := by exact_mod_cast h1
  have hZ2 : c < m + 1 := by exact_mod_cast h2
  omega

private lemma hpo18a_hp_half_int_cases {x : ℚ} (hx : ∃ z : ℤ, 2 * x = (z : ℚ)) :
    (∃ m : ℤ, x = (m : ℚ)) ∨ (∃ m : ℤ, x = (m : ℚ) + 1 / 2) := by
  obtain ⟨z, hz⟩ := hx
  rcases Int.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    refine ⟨k, ?_⟩
    have hzk : (z : ℚ) = 2 * (k : ℚ) := by exact_mod_cast (by omega : z = 2 * k)
    linarith
  · right
    refine ⟨k, ?_⟩
    have hzk : (z : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast hk
    linarith

private lemma hpo18a_hp_not_half_int_dichotomy {x : ℚ}
    (hnot : ¬ ∃ z : ℤ, 2 * x = (z : ℚ)) :
    (0 < x - (⌊x⌋ : ℚ) ∧ x - (⌊x⌋ : ℚ) < 1 / 2) ∨
    (1 / 2 < x - (⌊x⌋ : ℚ) ∧ x - (⌊x⌋ : ℚ) < 1) := by
  have hge : (⌊x⌋ : ℚ) ≤ x := Int.floor_le x
  have hlt : x < (⌊x⌋ : ℚ) + 1 := Int.lt_floor_add_one x
  have hne0 : x - (⌊x⌋ : ℚ) ≠ 0 := by
    intro h0
    apply hnot
    refine ⟨2 * ⌊x⌋, ?_⟩
    push_cast
    linarith
  have hneh : x - (⌊x⌋ : ℚ) ≠ 1 / 2 := by
    intro hh
    apply hnot
    refine ⟨2 * ⌊x⌋ + 1, ?_⟩
    push_cast
    linarith
  rcases lt_or_gt_of_ne hneh with h1 | h2
  · left; exact ⟨lt_of_le_of_ne (by linarith) hne0.symm, h1⟩
  · right; exact ⟨h2, by linarith⟩

theorem Conjectures.Goldbach.Hpo18aHalfPrices : (by
  classical
  exact
    ∀ (A : Finset ℕ) (E : Finset (ℕ × ℕ)) (c : ℕ → ℕ → ℕ) (u : ℕ → ℕ) (p : ℕ → ℚ),
      (∀ i ∈ A, 0 ≤ p i) →
      (∀ i ∈ A, ∀ j ∈ A, (i, j) ∈ E → (c i j : ℚ) ≤ p i + p j) →
      ∃ q : ℕ → ℚ,
        (∀ i ∈ A, 0 ≤ q i ∧ (∃ z : ℤ, 2 * q i = (z : ℚ)) ∧
          (⌊p i⌋ : ℚ) ≤ q i ∧ q i ≤ (⌈p i⌉ : ℚ)) ∧
        (∀ i ∈ A, ∀ j ∈ A, (i, j) ∈ E → (c i j : ℚ) ≤ q i + q j ∧
          ((c i j : ℚ) = p i + p j → (c i j : ℚ) = q i + q j)) ∧
        (∑ i ∈ A, (u i : ℚ) * q i) ≤ ∑ i ∈ A, (u i : ℚ) * p i) := by
  classical
  intro A E c u p hpnn hpedge
  set isHalf : ℚ → Prop := fun x => ∃ z : ℤ, 2 * x = (z : ℚ)
  set inv : (ℕ → ℚ) → Prop := fun q =>
    (∀ i ∈ A, 0 ≤ q i ∧ (⌊p i⌋ : ℚ) ≤ q i ∧ q i ≤ (⌈p i⌉ : ℚ)) ∧
    (∀ i ∈ A, ∀ j ∈ A, (i, j) ∈ E → (c i j : ℚ) ≤ q i + q j ∧
      ((c i j : ℚ) = p i + p j → (c i j : ℚ) = q i + q j)) ∧
    (∑ i ∈ A, (u i : ℚ) * q i) ≤ ∑ i ∈ A, (u i : ℚ) * p i
  have hmain : ∀ k : ℕ, ∀ q : ℕ → ℚ, inv q →
      (A.filter (fun i => ¬ isHalf (q i))).card = k →
      ∃ r : ℕ → ℚ, inv r ∧ ∀ i ∈ A, isHalf (r i) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro q hinv hk
        set bad := A.filter (fun i => ¬ isHalf (q i))
        by_cases hbad : bad.Nonempty
        · set f : ℕ → ℚ := fun i => q i - (⌊q i⌋ : ℚ)
          set U := bad.filter (fun i => f i < 1 / 2)
          set V := bad.filter (fun i => 1 / 2 < f i)
          have hUV_union : U ∪ V = bad := by
            ext i
            simp only [U, V, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
            · intro hb
              have hnot : ¬ isHalf (q i) := (Finset.mem_filter.mp hb).2
              rcases hpo18a_hp_not_half_int_dichotomy hnot with ⟨_, hlt⟩ | ⟨hgt, _⟩
              · exact Or.inl ⟨hb, hlt⟩
              · exact Or.inr ⟨hb, hgt⟩
          have hUV_disj : Disjoint U V := by
            rw [Finset.disjoint_left]
            intro i hiU hiV
            have h1 := (Finset.mem_filter.mp hiU).2
            have h2 := (Finset.mem_filter.mp hiV).2
            linarith
          have hU_bounds : ∀ i ∈ U, 0 < f i ∧ f i < 1 / 2 := by
            intro i hi
            have hb := (Finset.mem_filter.mp hi).1
            have hlt := (Finset.mem_filter.mp hi).2
            rcases hpo18a_hp_not_half_int_dichotomy (Finset.mem_filter.mp hb).2 with ⟨hpos, _⟩ | ⟨hgt, _⟩
            · exact ⟨hpos, hlt⟩
            · linarith
          have hV_bounds : ∀ i ∈ V, 1 / 2 < f i ∧ f i < 1 := by
            intro i hi
            have hb := (Finset.mem_filter.mp hi).1
            have hgt := (Finset.mem_filter.mp hi).2
            rcases hpo18a_hp_not_half_int_dichotomy (Finset.mem_filter.mp hb).2 with ⟨_, hlt⟩ | ⟨_, hlt1⟩
            · linarith
            · exact ⟨hgt, hlt1⟩
          have hfloor_ceil : ∀ i ∈ bad,
              0 ≤ (⌊q i⌋ : ℚ) ∧ (⌊p i⌋ : ℚ) ≤ (⌊q i⌋ : ℚ) ∧ (⌊q i⌋ : ℚ) + 1 ≤ (⌈p i⌉ : ℚ) := by
            intro i hi
            have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
            have hnot : ¬ isHalf (q i) := (Finset.mem_filter.mp hi).2
            have hqi := hinv.1 i hiA
            have hfl_nn : (0 : ℤ) ≤ ⌊q i⌋ := Int.floor_nonneg.mpr hqi.1
            have hfl_p : ⌊p i⌋ ≤ ⌊q i⌋ := Int.le_floor.mpr hqi.2.1
            have hlt_q : (⌊q i⌋ : ℚ) < q i := by
              rcases hpo18a_hp_not_half_int_dichotomy hnot with ⟨hpos, _⟩ | ⟨hgt, _⟩ <;> linarith
            have hlt_ceil : (⌊q i⌋ : ℚ) < (⌈p i⌉ : ℚ) := lt_of_lt_of_le hlt_q hqi.2.2
            have hZ_lt : ⌊q i⌋ < ⌈p i⌉ := by exact_mod_cast hlt_ceil
            have hZ_le : ⌊q i⌋ + 1 ≤ ⌈p i⌉ := by omega
            refine ⟨by exact_mod_cast hfl_nn, by exact_mod_cast hfl_p, by exact_mod_cast hZ_le⟩
          have hgood_of_not_bad : ∀ i ∈ A, i ∉ U → i ∉ V → isHalf (q i) := by
            intro i hiA hnU hnV
            by_contra hnot
            have hb : i ∈ bad := Finset.mem_filter.mpr ⟨hiA, hnot⟩
            rw [← hUV_union] at hb
            rcases Finset.mem_union.mp hb with h | h
            · exact hnU h
            · exact hnV h
          by_cases hsum_cmp : (∑ i ∈ U, (u i : ℚ)) ≤ ∑ i ∈ V, (u i : ℚ)
          · -- Case 1: U moves UP toward 1/2, V moves DOWN toward 1/2
            set step : ℕ → ℚ := fun i => if i ∈ U then 1 / 2 - f i else f i - 1 / 2
            have hstep_pos : ∀ i ∈ bad, 0 < step i := by
              intro i hi
              rw [← hUV_union] at hi
              rcases Finset.mem_union.mp hi with hiU | hiV
              · simp only [step, hiU, ite_true]
                have := (hU_bounds i hiU).2; linarith
              · have hnotU : i ∉ U := fun h => Finset.disjoint_left.mp hUV_disj h hiV
                simp only [step, hnotU, ite_false]
                have := (hV_bounds i hiV).1; linarith
            obtain ⟨i0, hi0, hi0min⟩ := Finset.exists_min_image bad step hbad
            set ε : ℚ := step i0
            have hε_pos : 0 < ε := hstep_pos i0 hi0
            have hε_U : ∀ i ∈ U, ε ≤ 1 / 2 - f i := by
              intro i hiU
              have hb : i ∈ bad := Finset.mem_filter.mp hiU |>.1
              have hm := hi0min i hb
              simp only [step, hiU, ite_true] at hm
              exact hm
            have hε_V : ∀ i ∈ V, ε ≤ f i - 1 / 2 := by
              intro i hiV
              have hb : i ∈ bad := Finset.mem_filter.mp hiV |>.1
              have hnotU : i ∉ U := fun h => Finset.disjoint_left.mp hUV_disj h hiV
              have hm := hi0min i hb
              simp only [step, hnotU, ite_false] at hm
              exact hm
            set q' : ℕ → ℚ := fun i => if i ∈ U then q i + ε else if i ∈ V then q i - ε else q i
            have hinv' : inv q' := by
              refine ⟨?_, ?_, ?_⟩
              · intro i hiA
                by_cases hiU : i ∈ U
                · have hb : i ∈ bad := (Finset.mem_filter.mp hiU).1
                  have hfc := hfloor_ceil i hb
                  have hUb := hU_bounds i hiU
                  have hεu := hε_U i hiU
                  simp only [q', hiU, ite_true]
                  refine ⟨by linarith, by linarith, by linarith⟩
                · by_cases hiV : i ∈ V
                  · have hb : i ∈ bad := (Finset.mem_filter.mp hiV).1
                    have hfc := hfloor_ceil i hb
                    have hVb := hV_bounds i hiV
                    have hεv := hε_V i hiV
                    simp only [q', hiU, hiV, ite_false, ite_true]
                    refine ⟨by linarith, by linarith, by linarith⟩
                  · simp only [q', hiU, hiV, ite_false]
                    exact hinv.1 i hiA
              · intro i hiA j hjA hij
                have hqij := hinv.2.1 i hiA j hjA hij
                have hc_le : ((c i j : ℤ) : ℚ) ≤ q i + q j := by exact_mod_cast hqij.1
                by_cases hiU : i ∈ U <;> by_cases hjU : j ∈ U
                · have hiB := (hU_bounds i hiU); have hjB := (hU_bounds j hjU)
                  have hne : ((c i j : ℤ) : ℚ) ≠ q i + q j :=
                    hpo18a_hp_int_ne_of_between (m := ⌊q i⌋ + ⌊q j⌋) (by push_cast; linarith) (by push_cast; linarith)
                  simp only [q', hiU, hjU, ite_true]
                  exact ⟨by linarith, fun heq => False.elim (hne (by exact_mod_cast (hqij.2 heq)))⟩
                · by_cases hjV : j ∈ V
                  · simp only [q', hiU, hjU, hjV, ite_true, ite_false]
                    have hsum : q i + ε + (q j - ε) = q i + q j := by ring
                    rw [hsum]; exact hqij
                  · have hiB := hU_bounds i hiU
                    have hjH := hgood_of_not_bad j hjA hjU hjV
                    have hne : ((c i j : ℤ) : ℚ) ≠ q i + q j := by
                      rcases hpo18a_hp_half_int_cases hjH with ⟨m, hm⟩ | ⟨m, hm⟩
                      · exact hpo18a_hp_int_ne_of_between (m := ⌊q i⌋ + m) (by push_cast; linarith) (by push_cast; linarith)
                      · exact hpo18a_hp_int_ne_of_between (m := ⌊q i⌋ + m) (by push_cast; linarith) (by push_cast; linarith)
                    simp only [q', hiU, hjU, hjV, ite_true, ite_false]
                    exact ⟨by linarith, fun heq => False.elim (hne (by exact_mod_cast (hqij.2 heq)))⟩
                · by_cases hiV : i ∈ V
                  · simp only [q', hiU, hiV, hjU, ite_true, ite_false]
                    have hsum : q i - ε + (q j + ε) = q i + q j := by ring
                    rw [hsum]; exact hqij
                  · have hjB := hU_bounds j hjU
                    have hiH := hgood_of_not_bad i hiA hiU hiV
                    have hne : ((c i j : ℤ) : ℚ) ≠ q i + q j := by
                      rcases hpo18a_hp_half_int_cases hiH with ⟨m, hm⟩ | ⟨m, hm⟩
                      · exact hpo18a_hp_int_ne_of_between (m := m + ⌊q j⌋) (by push_cast; linarith) (by push_cast; linarith)
                      · exact hpo18a_hp_int_ne_of_between (m := m + ⌊q j⌋) (by push_cast; linarith) (by push_cast; linarith)
                    simp only [q', hiU, hiV, hjU, ite_true, ite_false]
                    exact ⟨by linarith, fun heq => False.elim (hne (by exact_mod_cast (hqij.2 heq)))⟩
                · by_cases hiV : i ∈ V <;> by_cases hjV : j ∈ V
                  · have hiB := hV_bounds i hiV; have hjB := hV_bounds j hjV
                    have hεi := hε_V i hiV; have hεj := hε_V j hjV
                    have hle1 : ((c i j : ℤ) : ℚ) ≤ ((⌊q i⌋ + ⌊q j⌋ + 1 : ℤ) : ℚ) :=
                      hpo18a_hp_int_le_of_lt_add_one (by push_cast; linarith)
                    have hne : ((c i j : ℤ) : ℚ) ≠ q i + q j :=
                      hpo18a_hp_int_ne_of_between (m := ⌊q i⌋ + ⌊q j⌋ + 1) (by push_cast; linarith) (by push_cast; linarith)
                    simp only [q', hiU, hjU, hiV, hjV, ite_false, ite_true]
                    exact ⟨by push_cast at hle1; linarith, fun heq => False.elim (hne (by exact_mod_cast (hqij.2 heq)))⟩
                  · have hiB := hV_bounds i hiV; have hεi := hε_V i hiV
                    have hjH := hgood_of_not_bad j hjA hjU hjV
                    simp only [q', hiU, hjU, hiV, hjV, ite_false, ite_true]
                    rcases hpo18a_hp_half_int_cases hjH with ⟨m, hm⟩ | ⟨m, hm⟩
                    · have hle1 : ((c i j : ℤ) : ℚ) ≤ ((⌊q i⌋ + m : ℤ) : ℚ) :=
                        hpo18a_hp_int_le_of_lt_add_one (by push_cast; linarith)
                      have hne : ((c i j : ℤ) : ℚ) ≠ q i + q j :=
                        hpo18a_hp_int_ne_of_between (m := ⌊q i⌋ + m) (by push_cast; linarith) (by push_cast; linarith)
                      exact ⟨by push_cast at hle1; linarith, fun heq => False.elim (hne (by exact_mod_cast (hqij.2 heq)))⟩
                    · have hle1 : ((c i j : ℤ) : ℚ) ≤ ((⌊q i⌋ + m + 1 : ℤ) : ℚ) :=
                        hpo18a_hp_int_le_of_lt_add_one (by push_cast; linarith)
                      have hne : ((c i j : ℤ) : ℚ) ≠ q i + q j :=
                        hpo18a_hp_int_ne_of_between (m := ⌊q i⌋ + m + 1) (by push_cast; linarith) (by push_cast; linarith)
                      exact ⟨by push_cast at hle1; linarith, fun heq => False.elim (hne (by exact_mod_cast (hqij.2 heq)))⟩
                  · have hjB := hV_bounds j hjV; have hεj := hε_V j hjV
                    have hiH := hgood_of_not_bad i hiA hiU hiV
                    simp only [q', hiU, hjU, hiV, hjV, ite_false, ite_true]
                    rcases hpo18a_hp_half_int_cases hiH with ⟨m, hm⟩ | ⟨m, hm⟩
                    · have hle1 : ((c i j : ℤ) : ℚ) ≤ ((m + ⌊q j⌋ : ℤ) : ℚ) :=
                        hpo18a_hp_int_le_of_lt_add_one (by push_cast; linarith)
                      have hne : ((c i j : ℤ) : ℚ) ≠ q i + q j :=
                        hpo18a_hp_int_ne_of_between (m := m + ⌊q j⌋) (by push_cast; linarith) (by push_cast; linarith)
                      exact ⟨by push_cast at hle1; linarith, fun heq => False.elim (hne (by exact_mod_cast (hqij.2 heq)))⟩
                    · have hle1 : ((c i j : ℤ) : ℚ) ≤ ((m + ⌊q j⌋ + 1 : ℤ) : ℚ) :=
                        hpo18a_hp_int_le_of_lt_add_one (by push_cast; linarith)
                      have hne : ((c i j : ℤ) : ℚ) ≠ q i + q j :=
                        hpo18a_hp_int_ne_of_between (m := m + ⌊q j⌋ + 1) (by push_cast; linarith) (by push_cast; linarith)
                      exact ⟨by push_cast at hle1; linarith, fun heq => False.elim (hne (by exact_mod_cast (hqij.2 heq)))⟩
                  · simp only [q', hiU, hjU, hiV, hjV, ite_false]
                    exact hqij
              · have hdiff : (∑ i ∈ A, (u i : ℚ) * q' i) - ∑ i ∈ A, (u i : ℚ) * q i =
                    ε * ((∑ i ∈ U, (u i : ℚ)) - ∑ i ∈ V, (u i : ℚ)) := by
                  have hU_sub : U ⊆ A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
                  have hV_sub : V ⊆ A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
                  have hpt : ∀ i ∈ A, (u i : ℚ) * q' i - (u i : ℚ) * q i =
                      (if i ∈ U then ε * (u i : ℚ) else 0) - (if i ∈ V then ε * (u i : ℚ) else 0) := by
                    intro i _
                    by_cases hiU : i ∈ U
                    · have hiV : i ∉ V := fun h => Finset.disjoint_left.mp hUV_disj hiU h
                      simp only [q', hiU, hiV, ite_true, ite_false]; ring
                    · by_cases hiV : i ∈ V
                      · simp only [q', hiU, hiV, ite_true, ite_false]; ring
                      · simp only [q', hiU, hiV, ite_false]; ring
                  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hpt, Finset.sum_sub_distrib,
                    ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
                    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU_sub,
                    Finset.inter_eq_right.mpr hV_sub, ← Finset.mul_sum, ← Finset.mul_sum, mul_sub]
                have hnonpos : ε * ((∑ i ∈ U, (u i : ℚ)) - ∑ i ∈ V, (u i : ℚ)) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos hε_pos.le (by linarith)
                linarith [hinv.2.2]
            have hbad'_ssub : A.filter (fun i => ¬ isHalf (q' i)) ⊂ bad := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨?_, ?_⟩
              · intro i hi
                have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
                have hnot' : ¬ isHalf (q' i) := (Finset.mem_filter.mp hi).2
                by_contra hnotb
                have hiH : isHalf (q i) := by
                  by_contra hn; exact hnotb (Finset.mem_filter.mpr ⟨hiA, hn⟩)
                have hnU : i ∉ U := fun h => hnotb (Finset.mem_filter.mp h).1
                have hnV : i ∉ V := fun h => hnotb (Finset.mem_filter.mp h).1
                have hqeq : q' i = q i := by simp [q', hnU, hnV]
                exact hnot' (hqeq ▸ hiH)
              · intro heq
                have hi0' : i0 ∈ A.filter (fun i => ¬ isHalf (q' i)) := heq ▸ hi0
                have hnot' : ¬ isHalf (q' i0) := (Finset.mem_filter.mp hi0').2
                apply hnot'
                refine ⟨2 * ⌊q i0⌋ + 1, ?_⟩
                have hi0UV : i0 ∈ U ∪ V := hUV_union ▸ hi0
                rcases Finset.mem_union.mp hi0UV with hi0U | hi0V
                · simp only [q', ε, step, hi0U, ite_true, f]
                  push_cast; ring
                · have hnotU : i0 ∉ U := fun h => Finset.disjoint_left.mp hUV_disj h hi0V
                  simp only [q', ε, step, hnotU, hi0V, ite_false, ite_true, f]
                  push_cast; ring
            have hlt_card : (A.filter (fun i => ¬ isHalf (q' i))).card < k := by
              rw [← hk]
              exact Finset.card_lt_card hbad'_ssub
            exact ih _ hlt_card q' hinv' rfl
          · -- Case 2: SV < SU, U moves DOWN toward 0, V moves UP toward 1
            set step : ℕ → ℚ := fun i => if i ∈ U then f i else 1 - f i
            have hstep_pos : ∀ i ∈ bad, 0 < step i := by
              intro i hi
              rw [← hUV_union] at hi
              rcases Finset.mem_union.mp hi with hiU | hiV
              · simp only [step, hiU, ite_true]
                exact (hU_bounds i hiU).1
              · have hnotU : i ∉ U := fun h => Finset.disjoint_left.mp hUV_disj h hiV
                simp only [step, hnotU, ite_false]
                have := (hV_bounds i hiV).2; linarith
            obtain ⟨i0, hi0, hi0min⟩ := Finset.exists_min_image bad step hbad
            set ε : ℚ := step i0
            have hε_pos : 0 < ε := hstep_pos i0 hi0
            have hε_U : ∀ i ∈ U, ε ≤ f i := by
              intro i hiU
              have hb : i ∈ bad := (Finset.mem_filter.mp hiU).1
              have hm := hi0min i hb
              simp only [step, hiU, ite_true] at hm
              exact hm
            have hε_V : ∀ i ∈ V, ε ≤ 1 - f i := by
              intro i hiV
              have hb : i ∈ bad := (Finset.mem_filter.mp hiV).1
              have hnotU : i ∉ U := fun h => Finset.disjoint_left.mp hUV_disj h hiV
              have hm := hi0min i hb
              simp only [step, hnotU, ite_false] at hm
              exact hm
            set q' : ℕ → ℚ := fun i => if i ∈ U then q i - ε else if i ∈ V then q i + ε else q i
            have hinv' : inv q' := by
              refine ⟨?_, ?_, ?_⟩
              · intro i hiA
                by_cases hiU : i ∈ U
                · have hb : i ∈ bad := (Finset.mem_filter.mp hiU).1
                  have hfc := hfloor_ceil i hb
                  have hUb := hU_bounds i hiU
                  have hεu := hε_U i hiU
                  simp only [q', hiU, ite_true]
                  refine ⟨by linarith, by linarith, by linarith⟩
                · by_cases hiV : i ∈ V
                  · have hb : i ∈ bad := (Finset.mem_filter.mp hiV).1
                    have hfc := hfloor_ceil i hb
                    have hVb := hV_bounds i hiV
                    have hεv := hε_V i hiV
                    simp only [q', hiU, hiV, ite_false, ite_true]
                    refine ⟨by linarith, by linarith, by linarith⟩
                  · simp only [q', hiU, hiV, ite_false]
                    exact hinv.1 i hiA
              · intro i hiA j hjA hij
                have hqij := hinv.2.1 i hiA j hjA hij
                have hc_le : ((c i j : ℤ) : ℚ) ≤ q i + q j := by exact_mod_cast hqij.1
                by_cases hiU : i ∈ U <;> by_cases hjU : j ∈ U
                · have hiB := hU_bounds i hiU; have hjB := hU_bounds j hjU
                  have hεi := hε_U i hiU; have hεj := hε_U j hjU
                  have hle1 : ((c i j : ℤ) : ℚ) ≤ ((⌊q i⌋ + ⌊q j⌋ : ℤ) : ℚ) :=
                    hpo18a_hp_int_le_of_lt_add_one (by push_cast; linarith)
                  have hne : ((c i j : ℤ) : ℚ) ≠ q i + q j :=
                    hpo18a_hp_int_ne_of_between (m := ⌊q i⌋ + ⌊q j⌋) (by push_cast; linarith) (by push_cast; linarith)
                  simp only [q', hiU, hjU, ite_true]
                  exact ⟨by push_cast at hle1; linarith, fun heq => False.elim (hne (by exact_mod_cast (hqij.2 heq)))⟩
                · by_cases hjV : j ∈ V
                  · simp only [q', hiU, hjU, hjV, ite_true, ite_false]
                    have hsum : q i - ε + (q j + ε) = q i + q j := by ring
                    rw [hsum]; exact hqij
                  · have hiB := hU_bounds i hiU; have hεi := hε_U i hiU
                    have hjH := hgood_of_not_bad j hjA hjU hjV
                    simp only [q', hiU, hjU, hjV, ite_true, ite_false]
                    rcases hpo18a_hp_half_int_cases hjH with ⟨m, hm⟩ | ⟨m, hm⟩
                    · have hle1 : ((c i j : ℤ) : ℚ) ≤ ((⌊q i⌋ + m : ℤ) : ℚ) :=
                        hpo18a_hp_int_le_of_lt_add_one (by push_cast; linarith)
                      have hne : ((c i j : ℤ) : ℚ) ≠ q i + q j :=
                        hpo18a_hp_int_ne_of_between (m := ⌊q i⌋ + m) (by push_cast; linarith) (by push_cast; linarith)
                      exact ⟨by push_cast at hle1; linarith, fun heq => False.elim (hne (by exact_mod_cast (hqij.2 heq)))⟩
                    · have hle1 : ((c i j : ℤ) : ℚ) ≤ ((⌊q i⌋ + m : ℤ) : ℚ) :=
                        hpo18a_hp_int_le_of_lt_add_one (by push_cast; linarith)
                      have hne : ((c i j : ℤ) : ℚ) ≠ q i + q j :=
                        hpo18a_hp_int_ne_of_between (m := ⌊q i⌋ + m) (by push_cast; linarith) (by push_cast; linarith)
                      exact ⟨by push_cast at hle1; linarith, fun heq => False.elim (hne (by exact_mod_cast (hqij.2 heq)))⟩
                · by_cases hiV : i ∈ V
                  · simp only [q', hiU, hiV, hjU, ite_true, ite_false]
                    have hsum : q i + ε + (q j - ε) = q i + q j := by ring
                    rw [hsum]; exact hqij
                  · have hjB := hU_bounds j hjU; have hεj := hε_U j hjU
                    have hiH := hgood_of_not_bad i hiA hiU hiV
                    simp only [q', hiU, hiV, hjU, ite_true, ite_false]
                    rcases hpo18a_hp_half_int_cases hiH with ⟨m, hm⟩ | ⟨m, hm⟩
                    · have hle1 : ((c i j : ℤ) : ℚ) ≤ ((m + ⌊q j⌋ : ℤ) : ℚ) :=
                        hpo18a_hp_int_le_of_lt_add_one (by push_cast; linarith)
                      have hne : ((c i j : ℤ) : ℚ) ≠ q i + q j :=
                        hpo18a_hp_int_ne_of_between (m := m + ⌊q j⌋) (by push_cast; linarith) (by push_cast; linarith)
                      exact ⟨by push_cast at hle1; linarith, fun heq => False.elim (hne (by exact_mod_cast (hqij.2 heq)))⟩
                    · have hle1 : ((c i j : ℤ) : ℚ) ≤ ((m + ⌊q j⌋ : ℤ) : ℚ) :=
                        hpo18a_hp_int_le_of_lt_add_one (by push_cast; linarith)
                      have hne : ((c i j : ℤ) : ℚ) ≠ q i + q j :=
                        hpo18a_hp_int_ne_of_between (m := m + ⌊q j⌋) (by push_cast; linarith) (by push_cast; linarith)
                      exact ⟨by push_cast at hle1; linarith, fun heq => False.elim (hne (by exact_mod_cast (hqij.2 heq)))⟩
                · by_cases hiV : i ∈ V <;> by_cases hjV : j ∈ V
                  · have hiB := hV_bounds i hiV; have hjB := hV_bounds j hjV
                    have hne : ((c i j : ℤ) : ℚ) ≠ q i + q j :=
                      hpo18a_hp_int_ne_of_between (m := ⌊q i⌋ + ⌊q j⌋ + 1) (by push_cast; linarith) (by push_cast; linarith)
                    simp only [q', hiU, hjU, hiV, hjV, ite_false, ite_true]
                    exact ⟨by linarith, fun heq => False.elim (hne (by exact_mod_cast (hqij.2 heq)))⟩
                  · have hiB := hV_bounds i hiV
                    have hjH := hgood_of_not_bad j hjA hjU hjV
                    have hne : ((c i j : ℤ) : ℚ) ≠ q i + q j := by
                      rcases hpo18a_hp_half_int_cases hjH with ⟨m, hm⟩ | ⟨m, hm⟩
                      · exact hpo18a_hp_int_ne_of_between (m := ⌊q i⌋ + m) (by push_cast; linarith) (by push_cast; linarith)
                      · exact hpo18a_hp_int_ne_of_between (m := ⌊q i⌋ + m + 1) (by push_cast; linarith) (by push_cast; linarith)
                    simp only [q', hiU, hjU, hiV, hjV, ite_false, ite_true]
                    exact ⟨by linarith, fun heq => False.elim (hne (by exact_mod_cast (hqij.2 heq)))⟩
                  · have hjB := hV_bounds j hjV
                    have hiH := hgood_of_not_bad i hiA hiU hiV
                    have hne : ((c i j : ℤ) : ℚ) ≠ q i + q j := by
                      rcases hpo18a_hp_half_int_cases hiH with ⟨m, hm⟩ | ⟨m, hm⟩
                      · exact hpo18a_hp_int_ne_of_between (m := m + ⌊q j⌋) (by push_cast; linarith) (by push_cast; linarith)
                      · exact hpo18a_hp_int_ne_of_between (m := m + ⌊q j⌋ + 1) (by push_cast; linarith) (by push_cast; linarith)
                    simp only [q', hiU, hjU, hiV, hjV, ite_false, ite_true]
                    exact ⟨by linarith, fun heq => False.elim (hne (by exact_mod_cast (hqij.2 heq)))⟩
                  · simp only [q', hiU, hjU, hiV, hjV, ite_false]
                    exact hqij
              · have hdiff : (∑ i ∈ A, (u i : ℚ) * q' i) - ∑ i ∈ A, (u i : ℚ) * q i =
                    ε * ((∑ i ∈ V, (u i : ℚ)) - ∑ i ∈ U, (u i : ℚ)) := by
                  have hU_sub : U ⊆ A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
                  have hV_sub : V ⊆ A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
                  have hpt : ∀ i ∈ A, (u i : ℚ) * q' i - (u i : ℚ) * q i =
                      (if i ∈ V then ε * (u i : ℚ) else 0) - (if i ∈ U then ε * (u i : ℚ) else 0) := by
                    intro i _
                    by_cases hiU : i ∈ U
                    · have hiV : i ∉ V := fun h => Finset.disjoint_left.mp hUV_disj hiU h
                      simp only [q', hiU, hiV, ite_true, ite_false]; ring
                    · by_cases hiV : i ∈ V
                      · simp only [q', hiU, hiV, ite_true, ite_false]; ring
                      · simp only [q', hiU, hiV, ite_false]; ring
                  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hpt, Finset.sum_sub_distrib,
                    ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
                    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU_sub,
                    Finset.inter_eq_right.mpr hV_sub, ← Finset.mul_sum, ← Finset.mul_sum, mul_sub]
                have hnonpos : ε * ((∑ i ∈ V, (u i : ℚ)) - ∑ i ∈ U, (u i : ℚ)) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos hε_pos.le (by linarith)
                linarith [hinv.2.2]
            have hbad'_ssub : A.filter (fun i => ¬ isHalf (q' i)) ⊂ bad := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨?_, ?_⟩
              · intro i hi
                have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
                have hnot' : ¬ isHalf (q' i) := (Finset.mem_filter.mp hi).2
                by_contra hnotb
                have hiH : isHalf (q i) := by
                  by_contra hn; exact hnotb (Finset.mem_filter.mpr ⟨hiA, hn⟩)
                have hnU : i ∉ U := fun h => hnotb (Finset.mem_filter.mp h).1
                have hnV : i ∉ V := fun h => hnotb (Finset.mem_filter.mp h).1
                have hqeq : q' i = q i := by simp [q', hnU, hnV]
                exact hnot' (hqeq ▸ hiH)
              · intro heq
                have hi0' : i0 ∈ A.filter (fun i => ¬ isHalf (q' i)) := heq ▸ hi0
                have hnot' : ¬ isHalf (q' i0) := (Finset.mem_filter.mp hi0').2
                apply hnot'
                have hi0UV : i0 ∈ U ∪ V := hUV_union ▸ hi0
                rcases Finset.mem_union.mp hi0UV with hi0U | hi0V
                · refine ⟨2 * ⌊q i0⌋, ?_⟩
                  simp only [q', ε, step, hi0U, ite_true, f]
                  push_cast; ring
                · refine ⟨2 * ⌊q i0⌋ + 2, ?_⟩
                  have hnotU : i0 ∉ U := fun h => Finset.disjoint_left.mp hUV_disj h hi0V
                  simp only [q', ε, step, hnotU, hi0V, ite_false, ite_true, f]
                  push_cast; ring
            have hlt_card : (A.filter (fun i => ¬ isHalf (q' i))).card < k := by
              rw [← hk]
              exact Finset.card_lt_card hbad'_ssub
            exact ih _ hlt_card q' hinv' rfl
        · rw [Finset.not_nonempty_iff_eq_empty] at hbad
          refine ⟨q, hinv, fun i hiA => ?_⟩
          by_contra hnot
          have : i ∈ bad := Finset.mem_filter.mpr ⟨hiA, hnot⟩
          rw [hbad] at this
          exact Finset.notMem_empty i this
  have hinv_p : inv p := by
    refine ⟨fun i hi => ⟨hpnn i hi, Int.floor_le (p i), Int.le_ceil (p i)⟩,
      fun i hi j hj hij => ⟨hpedge i hi j hj hij, fun h => h⟩, le_rfl⟩
  obtain ⟨q, hinvq, hhalfq⟩ := hmain _ p hinv_p rfl
  refine ⟨q, ?_, hinvq.2.1, hinvq.2.2⟩
  intro i hi
  have h1 := hinvq.1 i hi
  exact ⟨h1.1, hhalfq i hi, h1.2.1, h1.2.2⟩
