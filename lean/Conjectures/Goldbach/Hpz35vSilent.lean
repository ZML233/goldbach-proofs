import Mathlib

theorem Conjectures.Goldbach.Hpz35vSilent :
    ∀ (I U : Finset ℕ) (A : ℕ → Finset ℕ) (t : ℕ), t ∉ U →
      let bad := fun X : Finset ℕ => ∀ i ∈ I, ¬ X ⊆ A i
      let low := fun X : Finset ℕ => bad X ∧
        ∀ Y : Finset ℕ, Y ⊆ X → bad Y → X = Y
      ((∀ X ⊆ insert t U, low X → t ∉ X) ↔
        (∀ i ∈ I, ∃ j ∈ I, t ∈ A j ∧ U ∩ A i ⊆ A j)) := by
  classical
  intro I U A t htU bad low
  constructor
  · intro hLHS i hiI
    by_contra hno
    push Not at hno
    let Z := insert t (U ∩ A i)
    have hZ_bad : bad Z := by
      intro j hjI hZj
      have htAj : t ∈ A j := hZj (Finset.mem_insert_self t _)
      have hsub : U ∩ A i ⊆ A j := Finset.Subset.trans (Finset.subset_insert t _) hZj
      exact hno j hjI htAj hsub
    let S := Z.powerset.filter bad
    have hSne : S.Nonempty := ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl Z), hZ_bad⟩⟩
    rcases Finset.exists_min_image S Finset.card hSne with ⟨X, hXS, hXmin⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hXS
    rcases hXS with ⟨hXZ, hXbad⟩
    have hXlow : low X := by
      refine ⟨hXbad, fun Y hYX hYbad => ?_⟩
      have hYS : Y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hYX hXZ), hYbad⟩
      exact (Finset.eq_of_subset_of_card_le hYX (hXmin Y hYS)).symm
    have hXU : X ⊆ insert t U := Finset.Subset.trans hXZ (Finset.insert_subset_insert t Finset.inter_subset_left)
    have htX : t ∉ X := hLHS X hXU hXlow
    have hX_sub : X ⊆ U ∩ A i := by
      intro x hxX
      have hxZ := hXZ hxX
      rcases Finset.mem_insert.mp hxZ with rfl | hxU
      · exact absurd hxX htX
      · exact hxU
    exact hXbad i hiI (Finset.Subset.trans hX_sub Finset.inter_subset_right)
  · intro hRHS X hXU hXlow htX
    rcases hXlow with ⟨hXbad, hXmin⟩
    have hXe_sub : X.erase t ⊆ X := Finset.erase_subset t X
    have hnot_bad : ¬ bad (X.erase t) := by
      intro hbad
      have heq := hXmin (X.erase t) hXe_sub hbad
      have : t ∈ X.erase t := heq ▸ htX
      exact Finset.notMem_erase t X this
    simp only [bad, not_forall, not_not] at hnot_bad
    rcases hnot_bad with ⟨i, hiI, hsub⟩
    rcases hRHS i hiI with ⟨j, hjI, htAj, hUA⟩
    apply hXbad j hjI
    intro x hxX
    by_cases hxt : x = t
    · exact hxt ▸ htAj
    · have hxXe : x ∈ X.erase t := Finset.mem_erase.mpr ⟨hxt, hxX⟩
      have hxU : x ∈ U := by
        rcases Finset.mem_insert.mp (hXU hxX) with rfl | hxU
        · exact absurd rfl hxt
        · exact hxU
      exact hUA (Finset.mem_inter.mpr ⟨hxU, hsub hxXe⟩)
