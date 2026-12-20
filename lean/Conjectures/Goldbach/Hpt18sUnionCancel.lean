import Mathlib

open scoped BigOperators

theorem Conjectures.Goldbach.Hpt18sUnionCancel : (by
  classical
  exact
    ∀ (X I : Finset ℕ) (F : ℕ → Finset ℕ), (∀ i ∈ I, F i ⊆ X) →
      let keep := fun S : Finset ℕ =>
        ∀ i ∈ I, ¬ F i ⊆ (S.filter (fun j => j < i)).biUnion F

      ∃ f : Finset ℕ → Finset ℕ, ∀ S ⊆ I, ¬ keep S →
        f S ⊆ I ∧ ¬ keep (f S) ∧ f (f S) = S ∧ f S ≠ S ∧
        (f S).biUnion F = S.biUnion F ∧
        ((f S).card + 1 = S.card ∨ S.card + 1 = (f S).card)) := by
  classical
  intro X I F hFX
  let keep : Finset ℕ → Prop := fun S =>
    ∀ i ∈ I, ¬ F i ⊆ (S.filter (fun j => j < i)).biUnion F
  change ∃ f : Finset ℕ → Finset ℕ, ∀ S ⊆ I, ¬ keep S →
    f S ⊆ I ∧ ¬ keep (f S) ∧ f (f S) = S ∧ f S ≠ S ∧
    (f S).biUnion F = S.biUnion F ∧
    ((f S).card + 1 = S.card ∨ S.card + 1 = (f S).card)
  let P : Finset ℕ → ℕ → Prop := fun S i =>
    i ∈ I ∧ F i ⊆ (S.filter (fun j => j < i)).biUnion F
  let f : Finset ℕ → Finset ℕ := fun S =>
    if h : ∃ i, P S i then
      let i := Nat.find h
      if i ∈ S then S.erase i else insert i S
    else S
  refine ⟨f, ?_⟩
  intro S hSI hSbad
  have hSbad' : ∃ i, P S i := by
    by_contra h
    apply hSbad
    intro i hi hsub
    exact h ⟨i, hi, hsub⟩
  let w : ℕ := Nat.find hSbad'
  have hwP : P S w := Nat.find_spec hSbad'
  have hwI : w ∈ I := hwP.1
  have hwSub : F w ⊆ (S.filter (fun j => j < w)).biUnion F := hwP.2
  have hwmin : ∀ m < w, ¬ P S m := by
    intro m hm
    exact ((Nat.find_eq_iff hSbad').1 rfl).2 m hm
  let T : Finset ℕ := if w ∈ S then S.erase w else insert w S
  have hfST : f S = T := by
    dsimp only [f]
    rw [dif_pos hSbad']
  have hT_cases : (w ∈ S ∧ T = S.erase w) ∨ (w ∉ S ∧ T = insert w S) := by
    dsimp only [T]
    by_cases hwS : w ∈ S
    · left
      exact ⟨hwS, if_pos hwS⟩
    · right
      exact ⟨hwS, if_neg hwS⟩
  -- main properties
  have hfilter_eq : ∀ m ≤ w,
      T.filter (fun j => j < m) = S.filter (fun j => j < m) := by
    intro m hm
    rcases hT_cases with ⟨hwS, hTeq⟩ | ⟨hwS, hTeq⟩
    · rw [hTeq]
      ext j
      constructor
      · intro hj
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_filter]
        exact ⟨(Finset.mem_erase.mp hj.1).2, hj.2⟩
      · intro hj
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_erase.mpr ⟨?_, hj.1⟩, hj.2⟩
        rintro rfl
        omega
    · rw [hTeq]
      ext j
      constructor
      · intro hj
        rw [Finset.mem_filter] at hj
        rcases Finset.mem_insert.mp hj.1 with rfl | hjS
        · exact absurd hj.2 (by omega)
        · exact Finset.mem_filter.mpr ⟨hjS, hj.2⟩
      · intro hj
        rw [Finset.mem_filter] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hj.1, hj.2⟩
  have hTsubI : T ⊆ I := by
    rcases hT_cases with ⟨hwS, hTeq⟩ | ⟨hwS, hTeq⟩
    · rw [hTeq]
      intro j hj
      exact hSI (Finset.mem_of_mem_erase hj)
    · rw [hTeq]
      intro j hj
      simp only [Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · exact hwI
      · exact hSI hj
  have hTinf : ∃ i, P T i := by
    refine ⟨w, hwI, ?_⟩
    rw [hfilter_eq w le_rfl]
    exact hwSub
  have hX : ¬ keep T := by
    intro hkeepT
    exact (hkeepT w hwI) (by
      rw [hfilter_eq w le_rfl]
      exact hwSub)
  have hTne : f S ≠ S := by
    rw [hfST]
    rcases hT_cases with ⟨hwS, hTeq⟩ | ⟨hwS, hTeq⟩
    · intro hEq
      have hwT : w ∈ T := by rw [hEq]; exact hwS
      rw [hTeq] at hwT
      exact (Finset.mem_erase.mp hwT).1 rfl
    · intro hEq
      have hwT : w ∈ T := by rw [hTeq]; exact Finset.mem_insert_self w S
      rw [hEq] at hwT
      exact hwS hwT
  have hfindT_eq : ∀ hT : ∃ i, P T i, Nat.find hT = w := by
    intro hT
    apply (Nat.find_eq_iff hT).2
    constructor
    · refine ⟨hwI, ?_⟩
      rw [hfilter_eq w le_rfl]
      exact hwSub
    · intro m hm hPTm
      have hPTm' := hPTm
      dsimp only [P] at hPTm'
      rw [hfilter_eq m (by omega)] at hPTm'
      exact hwmin m hm ⟨hPTm.1, hPTm'.2⟩
  have hfT : f T = S := by
    dsimp only [f]
    rw [dif_pos hTinf]
    have hfind := hfindT_eq hTinf
    rw [hfind]
    rcases hT_cases with ⟨hwS, hTeq⟩ | ⟨hwS, hTeq⟩
    · have hwnotT : w ∉ T := by
        rw [hTeq]
        simp
      rw [if_neg hwnotT, hTeq, Finset.insert_erase hwS]
    · have hwT : w ∈ T := by
        rw [hTeq]
        exact Finset.mem_insert_self w S
      rw [if_pos hwT, hTeq, Finset.erase_insert hwS]
  have hunion : T.biUnion F = S.biUnion F := by
    rcases hT_cases with ⟨hwS, hTeq⟩ | ⟨hwS, hTeq⟩
    · rw [hTeq]
      apply Finset.Subset.antisymm
      · intro x hx
        simp only [Finset.mem_biUnion] at hx ⊢
        obtain ⟨j, hj, hxj⟩ := hx
        exact ⟨j, Finset.mem_of_mem_erase hj, hxj⟩
      · intro x hx
        simp only [Finset.mem_biUnion] at hx ⊢
        obtain ⟨j, hjS, hxj⟩ := hx
        by_cases hjw : j = w
        · subst j
          have hx' : x ∈ (S.filter (fun k => k < w)).biUnion F := hwSub hxj
          simp only [Finset.mem_biUnion, Finset.mem_filter] at hx'
          obtain ⟨k, ⟨hkS, hklt⟩, hxk⟩ := hx'
          refine ⟨k, ?_, hxk⟩
          exact Finset.mem_erase.mpr ⟨by omega, hkS⟩
        · refine ⟨j, Finset.mem_erase.mpr ⟨hjw, hjS⟩, hxj⟩
    · rw [hTeq]
      apply Finset.Subset.antisymm
      · intro x hx
        simp only [Finset.mem_biUnion] at hx ⊢
        obtain ⟨j, hj, hxj⟩ := hx
        simp only [Finset.mem_insert] at hj
        rcases hj with rfl | hjS
        · have hx' : x ∈ (S.filter (fun k => k < w)).biUnion F := hwSub hxj
          simp only [Finset.mem_biUnion, Finset.mem_filter] at hx' ⊢
          obtain ⟨k, ⟨hkS, hklt⟩, hxk⟩ := hx'
          exact ⟨k, hkS, hxk⟩
        · exact ⟨j, hjS, hxj⟩
      · intro x hx
        simp only [Finset.mem_biUnion] at hx ⊢
        obtain ⟨j, hjS, hxj⟩ := hx
        exact ⟨j, Finset.mem_insert_of_mem hjS, hxj⟩
  have hcard : T.card + 1 = S.card ∨ S.card + 1 = T.card := by
    rcases hT_cases with ⟨hwS, hTeq⟩ | ⟨hwS, hTeq⟩
    · left
      rw [hTeq, Finset.card_erase_of_mem hwS]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨w, hwS⟩
      omega
    · right
      rw [hTeq, Finset.card_insert_of_notMem hwS]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfST]; exact hTsubI
  · rw [hfST]; exact hX
  · rw [hfST]; exact hfT
  · exact hTne
  · rw [hfST]; exact hunion
  · rw [hfST]; exact hcard

