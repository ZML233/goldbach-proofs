import Mathlib

theorem Conjectures.Goldbach.Hpz37vSame : (by
  classical
  exact
    ∀ (F G J : Finset (Finset ℕ)),
      let ok := fun (L : Finset (Finset ℕ)) (X : Finset ℕ) => ∃ U ∈ L, U ⊆ X
      let low := fun L : Finset (Finset ℕ) =>
        L.filter (fun U : Finset ℕ => ∀ V ∈ L, V ⊆ U → V = U)
      ((∀ X : Finset ℕ, ok F X → ok G X → ok J X) ↔
        (∀ U ∈ low F, ∀ V ∈ low G, ok J (U ∪ V)))) := by
  classical
  intro F G J
  let ok : Finset (Finset ℕ) → Finset ℕ → Prop :=
    fun L X => ∃ U ∈ L, U ⊆ X
  let low : Finset (Finset ℕ) → Finset (Finset ℕ) :=
    fun L => L.filter (fun U => ∀ V ∈ L, V ⊆ U → V = U)
  change (∀ X : Finset ℕ, ok F X → ok G X → ok J X) ↔
    (∀ U ∈ low F, ∀ V ∈ low G, ok J (U ∪ V))
  have hlow_mem : ∀ L U, U ∈ low L ↔ U ∈ L ∧ ∀ V ∈ L, V ⊆ U → V = U := by
    intro L U
    dsimp only [low]
    rw [Finset.mem_filter]
  have hmin_below : ∀ L U0, U0 ∈ L → ∃ U ∈ low L, U ⊆ U0 := by
    intro L U0 hU0
    let S := L.filter (fun U => U ⊆ U0)
    have hSne : S.Nonempty :=
      ⟨U0, Finset.mem_filter.mpr ⟨hU0, Finset.Subset.refl U0⟩⟩
    obtain ⟨U, hUS, hUmin⟩ := S.exists_min_image (fun U : Finset ℕ => U.card) hSne
    rw [Finset.mem_filter] at hUS
    obtain ⟨hUL, hUU0⟩ := hUS
    refine ⟨U, ?_, hUU0⟩
    rw [hlow_mem]
    refine ⟨hUL, ?_⟩
    intro V hVL hVU
    have hVS : V ∈ S := Finset.mem_filter.mpr ⟨hVL, hVU.trans hUU0⟩
    have hc1 : U.card ≤ V.card := hUmin V hVS
    exact Finset.eq_of_subset_of_card_le hVU hc1
  constructor
  · intro hok U hU V hV
    rw [hlow_mem] at hU hV
    have hFU : ok F (U ∪ V) := ⟨U, hU.1, Finset.subset_union_left⟩
    have hGV : ok G (U ∪ V) := ⟨V, hV.1, Finset.subset_union_right⟩
    exact hok (U ∪ V) hFU hGV
  · intro hlow X hFX hGX
    obtain ⟨U0, hU0F, hU0X⟩ := hFX
    obtain ⟨V0, hV0G, hV0X⟩ := hGX
    obtain ⟨U, hUlow, hUU0⟩ := hmin_below F U0 hU0F
    obtain ⟨V, hVlow, hVV0⟩ := hmin_below G V0 hV0G
    obtain ⟨W, hWJ, hWsub⟩ := hlow U hUlow V hVlow
    refine ⟨W, hWJ, fun x hxW => ?_⟩
    have hx := hWsub hxW
    rcases Finset.mem_union.mp hx with hxU | hxV
    · exact hU0X (hUU0 hxU)
    · exact hV0X (hVV0 hxV)

