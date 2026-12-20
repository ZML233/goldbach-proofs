import Mathlib

theorem Conjectures.Goldbach.Hpw23sCrossWidth : (by
  classical
  exact
    ∀ (I : Finset ℕ) (B : ℕ → Finset ℕ),
      let u := fun J : Finset ℕ => J.biUnion B
      let D := I.powerset.image u
      let priv := fun J : Finset ℕ => ∀ i ∈ J, ∃ y ∈ B i, y ∉ u (J.erase i)
      ∀ r : ℕ, (∀ J ⊆ I, priv J → J.card ≤ r) →
      D.card ≤ ∑ k ∈ Finset.range (r+1), Nat.choose I.card k) := by
  classical
  intro I B u D priv r hWidth
  let R := (Finset.range (r+1)).biUnion (fun k => I.powersetCard k)
  have hStates : D ⊆ R.image u := by
    intro A hA
    obtain ⟨J₀,hJ₀,hu₀⟩ := Finset.mem_image.mp hA
    let G := I.powerset.filter (fun J => u J=A)
    have hn : G.Nonempty := ⟨J₀,Finset.mem_filter.mpr ⟨hJ₀,hu₀⟩⟩
    obtain ⟨J,hJ,hMin⟩ := Finset.exists_min_image G Finset.card hn
    obtain ⟨hJI,huJ⟩ := Finset.mem_filter.mp hJ
    have hJsub := Finset.mem_powerset.mp hJI
    have hPriv : priv J := by
      intro i hi
      by_contra! hn
      have hEq : u (J.erase i) = u J := by
        ext y
        constructor
        · intro hy
          obtain ⟨j,hj,hyB⟩ := Finset.mem_biUnion.mp hy
          exact Finset.mem_biUnion.mpr ⟨j,(Finset.mem_erase.mp hj).2,hyB⟩
        · intro hy
          obtain ⟨j,hj,hyB⟩ := Finset.mem_biUnion.mp hy
          by_cases h : j=i
          · subst j
            exact hn y hyB
          · exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨h,hj⟩,hyB⟩
      have hMem : J.erase i ∈ G := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hJsub),hEq.trans huJ⟩
      have hh := hMin (J.erase i) hMem
      have hlt := Finset.card_erase_add_one hi
      omega
    have hCard := hWidth J hJsub hPriv
    have hJR : J ∈ R := Finset.mem_biUnion.mpr
      ⟨J.card,Finset.mem_range.mpr (by omega),Finset.mem_powersetCard.mpr ⟨hJsub,rfl⟩⟩
    exact Finset.mem_image.mpr ⟨J,hJR,huJ⟩
  calc
    D.card ≤ (R.image u).card := Finset.card_le_card hStates
    _ ≤ R.card := Finset.card_image_le
    _ ≤ ∑ k ∈ Finset.range (r+1), (I.powersetCard k).card := Finset.card_biUnion_le
    _ = _ := by simp only [Finset.card_powersetCard]
