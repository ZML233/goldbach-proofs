import Mathlib

theorem Conjectures.Goldbach.Hpl18aGreedyAnchors : (by
  classical
  exact
    ∀ (T I : Finset ℕ) (L R : ℕ → ℕ),
    let C := fun i x : ℕ => L i ≤ x ∧ x ≤ R i

    let cover := fun J : Finset ℕ => ∀ x ∈ T, ∃ i ∈ J, C i x
    cover I → ∃ (m : ℕ) (a b : ℕ → ℕ),
      (∀ j < m, a j ∈ T ∧ b j ∈ I ∧ C (b j) (a j) ∧
        (∀ i ∈ I, C i (a j) → R i ≤ R (b j)) ∧
        (∀ k < j, ¬ C (b k) (a j)) ∧
        (∀ x ∈ T, x < a j → ∃ k < j, C (b k) x)) ∧
      cover ((Finset.range m).image b) ∧
      (∀ i ∈ I, ((Finset.range m).filter (fun j => C i (a j))).card ≤ 1) ∧
      ∀ J : Finset ℕ, J ⊆ I → cover J → m ≤ J.card) := by
  classical
  intro T I L R C cover hCover
  have go (U : Finset ℕ) : U ⊆ T → ∃ (m : ℕ) (a b : ℕ → ℕ),
      (∀ j < m, a j ∈ U ∧ b j ∈ I ∧ C (b j) (a j) ∧
        (∀ i ∈ I, C i (a j) → R i ≤ R (b j)) ∧
        (∀ k < j, ¬ C (b k) (a j)) ∧
        (∀ x ∈ U, x < a j → ∃ k < j, C (b k) x)) ∧
      (∀ x ∈ U, ∃ i ∈ (Finset.range m).image b, C i x) ∧
      (∀ i ∈ I, ∀ j < m, ∀ k < m, j < k → C i (a j) → C i (a k) → False) := by
    refine Finset.strongInductionOn U ?_
    intro D ih hDT
    by_cases hne : D.Nonempty
    · let x := D.min' hne
      have hx : x ∈ D := Finset.min'_mem _ _
      have hmin (y : ℕ) (hy : y ∈ D) : x ≤ y := Finset.min'_le _ _ hy
      obtain ⟨e, heI, he⟩ := hCover x (hDT hx)
      have hsome : (I.filter (fun i => C i x)).Nonempty := ⟨e, Finset.mem_filter.mpr ⟨heI,he⟩⟩
      obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (I.filter (fun i => C i x)) R hsome
      obtain ⟨hzI,hzx⟩ := Finset.mem_filter.mp hz
      have hzMax (i : ℕ) (hi : i ∈ I) (hix : C i x) : R i ≤ R z :=
        hmax i (Finset.mem_filter.mpr ⟨hi,hix⟩)
      let D' := D.filter (fun y => ¬ C z y)
      have hsub : D' ⊆ D := Finset.filter_subset _ _
      have hstrict : D' ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h =>
        (Finset.mem_filter.mp (show x ∈ D' from h.symm ▸ hx)).2 hzx⟩
      have hfar (y : ℕ) (hy : y ∈ D') : R z < y := by
        obtain ⟨hyD,hyNot⟩ := Finset.mem_filter.mp hy
        exact lt_of_not_ge (fun h => hyNot ⟨hzx.1.trans (hmin y hyD),h⟩)
      obtain ⟨m,a,b,hr,hc,hsep⟩ := ih D' hstrict (hsub.trans hDT)
      let A (j : ℕ) := match j with | 0 => x | j+1 => a j
      let B (j : ℕ) := match j with | 0 => z | j+1 => b j
      refine ⟨m+1,A,B,?_,?_,?_⟩
      · intro j hj
        cases j with
        | zero =>
          exact ⟨hx,hzI,hzx,hzMax,(fun k hk => (Nat.not_lt_zero k hk).elim),
            fun y hy hly => (not_lt_of_ge (hmin y hy) hly).elim⟩
        | succ j =>
          obtain ⟨hjD,hjI,hjC,hjM,hjPrev,hjLow⟩ := hr j (by omega)
          refine ⟨hsub hjD,hjI,hjC,hjM,?_,?_⟩
          · intro k hk
            cases k with
            | zero => exact (Finset.mem_filter.mp hjD).2
            | succ k => exact hjPrev k (by omega)
          · intro y hy hyl
            by_cases hyz : C z y
            · exact ⟨0,by omega,hyz⟩
            · obtain ⟨k,hk,hky⟩ := hjLow y (Finset.mem_filter.mpr ⟨hy,hyz⟩) hyl
              exact ⟨k+1,by omega,hky⟩
      · intro y hy
        by_cases hyz : C z y
        · exact ⟨z, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩, hyz⟩
        · obtain ⟨i,hi,hiy⟩ := hc y (Finset.mem_filter.mpr ⟨hy,hyz⟩)
          obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
          exact ⟨b k, Finset.mem_image.mpr ⟨k+1,
            Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), rfl⟩, hiy⟩
      · intro i hi j hj k hk hjk hji hki
        cases k with
        | zero => omega
        | succ k =>
          have hkm : k < m := by omega
          cases j with
          | zero =>
            have hfar' := hfar (a k) (hr k hkm).1
            exact (not_lt_of_ge ((show a k ≤ R i from hki.2).trans (hzMax i hi hji))) hfar'
          | succ j => exact hsep i hi j (by omega) k hkm (by omega) hji hki
    · have hD : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst D
      refine ⟨0,fun _ => 0, fun _ => 0, ?_, ?_, ?_⟩
      · intro j hj
        omega
      · simp
      · intro i hi j hj
        omega
  obtain ⟨m,a,b,hr,hc,hsep⟩ := go T (fun _ h => h)
  have unique (i : ℕ) (hi : i ∈ I) (j k : ℕ) (hj : j < m) (hk : k < m)
      (hji : C i (a j)) (hki : C i (a k)) : j = k := by
    rcases lt_trichotomy j k with h | h | h
    · exact (hsep i hi j hj k hk h hji hki).elim
    · exact h
    · exact (hsep i hi k hk j hj h hki hji).elim
  refine ⟨m,a,b,hr,hc,?_,?_⟩
  · intro i hi
    apply Finset.card_le_one.mpr
    intro j hj k hk
    obtain ⟨hj,hji⟩ := Finset.mem_filter.mp hj
    obtain ⟨hk,hki⟩ := Finset.mem_filter.mp hk
    exact unique i hi j k (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) hji hki
  · intro J hJI hJ
    have existsPick (j : ℕ) : ∃ i : ℕ, j < m → i ∈ J ∧ C i (a j) := by
      by_cases h : j < m
      · obtain ⟨i,hi,hci⟩ := hJ (a j) (hr j h).1
        exact ⟨i, fun _ => ⟨hi,hci⟩⟩
      · exact ⟨0,fun hj => (h hj).elim⟩
    choose pick hPick using existsPick
    have hh : (Finset.range m).card ≤ J.card := by
      apply Finset.card_le_card_of_injOn pick
      · intro j hj
        exact (hPick j (Finset.mem_range.mp hj)).1
      · intro j hj k hk heq
        have hj' := Finset.mem_range.mp hj
        have hk' := Finset.mem_range.mp hk
        exact unique (pick j) (hJI (hPick j hj').1) j k hj' hk'
          (hPick j hj').2 (heq ▸ (hPick k hk').2)
    simpa using hh
