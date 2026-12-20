import Mathlib

theorem Conjectures.Goldbach.Hpz34mSingle : (by
  classical
  exact
    ∀ (F : Finset (Finset ℕ)) (D S : Finset ℕ),
      (∀ t : ℕ, t ∈ D ↔ ({t} : Finset ℕ) ∈ F) →
      let R := F.filter (fun E => Disjoint D E)
      let hit := fun (G : Finset (Finset ℕ)) (X : Finset ℕ) => ∀ E ∈ G, (E ∩ X).Nonempty
      let low := fun (G : Finset (Finset ℕ)) (X : Finset ℕ) =>
        hit G X ∧ ∀ Y : Finset ℕ, Y ⊆ X → hit G Y → X = Y
      (low F S ↔ D ⊆ S ∧ low R (S \ D)) ∧
      (∀ X : Finset ℕ, low R X → low F (D ∪ X) ∧ (D ∪ X) \ D = X)) := by
  classical
  intro F D S hD R hit low
  have hD_sub_hit : ∀ X, hit F X → D ⊆ X := by
    intro X hX t ht
    have hsing : ({t} : Finset ℕ) ∈ F := (hD t).mp ht
    rcases hX {t} hsing with ⟨x, hx⟩
    rw [Finset.mem_inter, Finset.mem_singleton] at hx
    rcases hx with ⟨rfl, hxX⟩
    exact hxX
  have hhit_iff : ∀ X, hit F X ↔ D ⊆ X ∧ hit R (X \ D) := by
    intro X
    constructor
    · intro hX
      refine ⟨hD_sub_hit X hX, ?_⟩
      intro E hE
      rw [Finset.mem_filter] at hE
      rcases hX E hE.1 with ⟨x, hx⟩
      rw [Finset.mem_inter] at hx
      refine ⟨x, Finset.mem_inter.mpr ⟨hx.1, Finset.mem_sdiff.mpr ⟨hx.2, ?_⟩⟩⟩
      exact Finset.disjoint_right.mp hE.2 hx.1
    · rintro ⟨hDX, hRX⟩ E hE
      by_cases hDisj : Disjoint D E
      · rcases hRX E (Finset.mem_filter.mpr ⟨hE, hDisj⟩) with ⟨x, hx⟩
        rw [Finset.mem_inter, Finset.mem_sdiff] at hx
        exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, hx.2.1⟩⟩
      · rw [Finset.not_disjoint_iff] at hDisj
        rcases hDisj with ⟨x, hxD, hxE⟩
        exact ⟨x, Finset.mem_inter.mpr ⟨hxE, hDX hxD⟩⟩
  have hlow_iff : ∀ U, low F U ↔ D ⊆ U ∧ low R (U \ D) := by
    intro U
    constructor
    · rintro ⟨hU, hminU⟩
      have h1 := (hhit_iff U).mp hU
      refine ⟨h1.1, h1.2, ?_⟩
      intro Y hYsub hYhit
      have hDU_sub : D ∪ Y ⊆ U := Finset.union_subset h1.1 (hYsub.trans Finset.sdiff_subset)
      have hDisjDY : Disjoint D Y :=
        Finset.disjoint_left.mpr (fun x hxD hxY => (Finset.mem_sdiff.mp (hYsub hxY)).2 hxD)
      have hDU_sdiff : (D ∪ Y) \ D = Y := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxD | hxY, hnxD⟩
          · exact absurd hxD hnxD
          · exact hxY
        · intro hxY
          exact ⟨Or.inr hxY, Finset.disjoint_right.mp hDisjDY hxY⟩
      have hhitDU : hit F (D ∪ Y) :=
        (hhit_iff (D ∪ Y)).mpr ⟨Finset.subset_union_left, by rwa [hDU_sdiff]⟩
      have heq := hminU (D ∪ Y) hDU_sub hhitDU
      rw [heq, hDU_sdiff]
    · rintro ⟨hDU, hRhit, hRmin⟩
      refine ⟨(hhit_iff U).mpr ⟨hDU, hRhit⟩, ?_⟩
      intro Y hYU hYhit
      have hY := (hhit_iff Y).mp hYhit
      have hsdiff_sub : Y \ D ⊆ U \ D := Finset.sdiff_subset_sdiff hYU (Finset.Subset.refl D)
      have hsdiff_eq : U \ D = Y \ D := hRmin (Y \ D) hsdiff_sub hY.2
      ext x
      by_cases hxD : x ∈ D
      · exact ⟨fun _ => hY.1 hxD, fun _ => hDU hxD⟩
      · have h1 : x ∈ U ↔ x ∈ U \ D := by simp [Finset.mem_sdiff, hxD]
        have h2 : x ∈ Y ↔ x ∈ Y \ D := by simp [Finset.mem_sdiff, hxD]
        rw [h1, h2, hsdiff_eq]
  refine ⟨hlow_iff S, ?_⟩
  intro X hX
  have hDisjDX : Disjoint D X := by
    have hhit_sdiff : hit R (X \ D) := by
      intro E hE
      rw [Finset.mem_filter] at hE
      rcases hX.1 E (Finset.mem_filter.mpr hE) with ⟨x, hx⟩
      rw [Finset.mem_inter] at hx
      exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, Finset.mem_sdiff.mpr ⟨hx.2, Finset.disjoint_right.mp hE.2 hx.1⟩⟩⟩
    have heq : X = X \ D := hX.2 (X \ D) Finset.sdiff_subset hhit_sdiff
    exact Finset.disjoint_left.mpr (fun x hxD hxX => by rw [heq] at hxX; exact (Finset.mem_sdiff.mp hxX).2 hxD)
  have hsdiff : (D ∪ X) \ D = X := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxD | hxX, hnxD⟩
      · exact absurd hxD hnxD
      · exact hxX
    · intro hxX
      exact ⟨Or.inr hxX, Finset.disjoint_right.mp hDisjDX hxX⟩
  refine ⟨(hlow_iff (D ∪ X)).mpr ⟨Finset.subset_union_left, ?_⟩, hsdiff⟩
  rwa [hsdiff]
