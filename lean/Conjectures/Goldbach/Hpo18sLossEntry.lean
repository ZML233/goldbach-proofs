import Mathlib

open scoped BigOperators

theorem Conjectures.Goldbach.Hpo18sLossEntry : (by
  classical
  exact
    ∀ (C : Finset ℕ) (w : ℕ → ℕ) (b : ℕ),
      let cost := fun S : Finset ℕ => ∑ i ∈ S, w i
      b < cost C → (∀ i ∈ C, cost (C.erase i) ≤ b) →

      ∀ x : ℕ, x ∉ C → w x ≤ b →
      ∃ T ⊆ C, cost T + w x ≤ b ∧
        (∀ i ∈ T, ∀ j ∈ C.erase i, j ∉ T → w i ≤ w j) ∧
        (∀ j ∈ C, j ∉ T → b < cost T + w x + w j) ∧
        ∀ a : ℕ, ((∀ U ⊆ insert x C, cost U ≤ b →
          (U ∩ C).card + (if x ∈ U then a else 0) ≤ C.card - 1) ↔
          a ≤ C.card - 1 - T.card)) := by
  classical
  intro C w b
  dsimp only
  intro hb hErase x hxC hwx
  let cost : Finset ℕ → ℕ := fun S => ∑ i ∈ S, w i
  change b < cost C at hb
  change ∃ T ⊆ C, cost T + w x ≤ b ∧
    (∀ i ∈ T, ∀ j ∈ C.erase i, j ∉ T → w i ≤ w j) ∧
    (∀ j ∈ C, j ∉ T → b < cost T + w x + w j) ∧
    ∀ a : ℕ, ((∀ U ⊆ insert x C, cost U ≤ b →
      (U ∩ C).card + (if x ∈ U then a else 0) ≤ C.card - 1) ↔
      a ≤ C.card - 1 - T.card)
  let Feas : Finset (Finset ℕ) :=
    C.powerset.filter (fun S => cost S + w x ≤ b)
  have hEmptyFeas : (∅ : Finset ℕ) ∈ Feas := by
    dsimp only [Feas]
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.empty_subset C, ?_⟩
    dsimp only [cost]
    simp [hwx]
  have hFeasNe : Feas.Nonempty := ⟨∅, hEmptyFeas⟩
  obtain ⟨T0, hT0Feas, hT0max⟩ :=
    Finset.exists_max_image Feas (fun S => S.card) hFeasNe
  let Best : Finset (Finset ℕ) := Feas.filter (fun S => S.card = T0.card)
  have hT0Best : T0 ∈ Best := by
    dsimp only [Best]
    rw [Finset.mem_filter]
    exact ⟨hT0Feas, rfl⟩
  have hBestNe : Best.Nonempty := ⟨T0, hT0Best⟩
  obtain ⟨T, hTBest, hTmin⟩ :=
    Finset.exists_min_image Best cost hBestNe
  have hTBest' := Finset.mem_filter.mp hTBest
  have hTFeas : T ∈ Feas := hTBest'.1
  have hTcardT0 : T.card = T0.card := hTBest'.2
  have hTFeas' := Finset.mem_filter.mp hTFeas
  have hTC : T ⊆ C := Finset.mem_powerset.mp hTFeas'.1
  have hTbudget : cost T + w x ≤ b := hTFeas'.2
  have hTcardmax : ∀ S ∈ Feas, S.card ≤ T.card := by
    intro S hS
    have := hT0max S hS
    omega
  have hTCne : T ≠ C := by
    intro hEq
    rw [hEq] at hTbudget
    omega
  have hTcard_lt : T.card < C.card := by
    have hssub : T ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hTC, hTCne⟩
    exact Finset.card_lt_card hssub
  have hprefix : ∀ i ∈ T, ∀ j ∈ C.erase i, j ∉ T → w i ≤ w j := by
    intro i hiT j hj jnotT
    have hjC : j ∈ C := (Finset.mem_of_mem_erase hj)
    by_contra hle
    have hlt : w j < w i := by omega
    let T' : Finset ℕ := insert j (T.erase i)
    have hjnotErase : j ∉ T.erase i := by
      intro hmem
      exact jnotT (Finset.mem_of_mem_erase hmem)
    have hT'sub : T' ⊆ C := by
      intro y hy
      simp only [T', Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact hjC
      · exact hTC (Finset.mem_of_mem_erase hy)
    have hT'card : T'.card = T.card := by
      dsimp only [T']
      rw [Finset.card_insert_of_notMem hjnotErase, Finset.card_erase_of_mem hiT]
      have hpos : 0 < T.card := Finset.card_pos.mpr ⟨i, hiT⟩
      omega
    have hT'sum : cost T' + w i = cost T + w j := by
      have hErase : cost (T.erase i) + w i = cost T := by
        dsimp only [cost]
        exact Finset.sum_erase_add T w hiT
      have hIns : cost T' = w j + cost (T.erase i) := by
        dsimp only [cost, T']
        rw [Finset.sum_insert hjnotErase]
      omega
    have hT'budget : cost T' + w x ≤ b := by
      omega
    have hT'Feas : T' ∈ Feas := by
      dsimp only [Feas]
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hT'sub, hT'budget⟩
    have hT'Best : T' ∈ Best := by
      dsimp only [Best]
      rw [Finset.mem_filter]
      exact ⟨hT'Feas, by omega⟩
    have hlemin := hTmin T' hT'Best
    omega
  have haugment : ∀ j ∈ C, j ∉ T → b < cost T + w x + w j := by
    intro j hjC hjnotT
    by_contra hnot
    have hle : cost T + w x + w j ≤ b := by omega
    let T' : Finset ℕ := insert j T
    have hT'sub : T' ⊆ C := by
      intro y hy
      simp only [T', Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact hjC
      · exact hTC hy
    have hT'sum : cost T' = w j + cost T := by
      dsimp only [cost, T']
      rw [Finset.sum_insert hjnotT]
    have hT'budget : cost T' + w x ≤ b := by
      omega
    have hT'Feas : T' ∈ Feas := by
      dsimp only [Feas]
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hT'sub, hT'budget⟩
    have hcard := hTcardmax T' hT'Feas
    have hT'card : T'.card = T.card + 1 := by
      dsimp only [T']
      rw [Finset.card_insert_of_notMem hjnotT]
    omega
  refine ⟨T, hTC, hTbudget, hprefix, haugment, ?_⟩
  intro a
  constructor
  · intro hall
    have hUsub : insert x T ⊆ insert x C := Finset.insert_subset_insert x hTC
    have hxnotT : x ∉ T := fun h => hxC (hTC h)
    have hUcost : cost (insert x T) = w x + cost T := by
      dsimp only [cost]
      rw [Finset.sum_insert hxnotT]
    have hUbudget : cost (insert x T) ≤ b := by omega
    have h := hall (insert x T) hUsub hUbudget
    have hinter : (insert x T) ∩ C = T := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hy, hyC⟩
        rcases hy with rfl | hyT
        · exact absurd hyC hxC
        · exact hyT
      · intro hyT
        exact ⟨Or.inr hyT, hTC hyT⟩
    have hxmem : x ∈ insert x T := Finset.mem_insert_self x T
    rw [hinter, if_pos hxmem] at h
    omega
  · intro ha U hUsub hUbudget
    by_cases hxU : x ∈ U
    · let V : Finset ℕ := U.erase x
      have hVsubC : V ⊆ C := by
        intro y hy
        have hyU : y ∈ U := Finset.mem_of_mem_erase hy
        have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
        have hyins := hUsub hyU
        simp only [Finset.mem_insert] at hyins
        rcases hyins with rfl | hyC
        · exact absurd rfl hyne
        · exact hyC
      have hxnotV : x ∉ V := by simp [V]
      have hUeq : U = insert x V := by
        ext y
        simp only [V, Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro hy
          by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr ⟨hyx, hy⟩
        · rintro (rfl | ⟨_, hy⟩)
          · exact hxU
          · exact hy
      have hUcost : cost U = w x + cost V := by
        rw [hUeq]
        dsimp only [cost]
        rw [Finset.sum_insert hxnotV]
      have hVbudget : cost V + w x ≤ b := by omega
      have hVFeas : V ∈ Feas := by
        dsimp only [Feas]
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hVsubC, hVbudget⟩
      have hVcard : V.card ≤ T.card := hTcardmax V hVFeas
      have hinter : U ∩ C = V := by
        rw [hUeq]
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hy, hyC⟩
          rcases hy with rfl | hyV
          · exact absurd hyC hxC
          · exact hyV
        · intro hyV
          exact ⟨Or.inr hyV, hVsubC hyV⟩
      rw [hinter, if_pos hxU]
      omega
    · have hUsubC : U ⊆ C := by
        intro y hyU
        have hyins := hUsub hyU
        simp only [Finset.mem_insert] at hyins
        rcases hyins with rfl | hyC
        · exact absurd hyU hxU
        · exact hyC
      have hinter : U ∩ C = U := Finset.inter_eq_left.mpr hUsubC
      have hUneC : U ≠ C := by
        intro hEq
        rw [hEq] at hUbudget
        omega
      have hUcard_lt : U.card < C.card := by
        have hssub : U ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hUsubC, hUneC⟩
        exact Finset.card_lt_card hssub
      rw [hinter, if_neg hxU]
      omega

