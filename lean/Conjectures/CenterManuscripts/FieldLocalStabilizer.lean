import Mathlib

theorem Conjectures.CenterManuscripts.FieldLocalStabilizer : (by
  classical
  exact ∀ (G X : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [TopologicalSpace X] [CompactSpace X] [AddAction G X] [ContinuousVAdd G X] (s : Finset (Set X)), (∀ U ∈ s, IsClopen U) → ∃ m : ℕ, 0 < m ∧ ∀ g : G, ∀ x : X, ∀ U ∈ s, ((m • g) +ᵥ x ∈ U ↔ x ∈ U)) := by
  classical
  intro G X _ _ _ _ _ _ _ _ s hs
  let W : Set G := {g | ∀ x : X, ∀ U ∈ s, (g +ᵥ x ∈ U ↔ x ∈ U)}
  have ha : ∀ {a b : G}, a ∈ W → b ∈ W → a + b ∈ W := by
    intro a b h k x U hu
    rw [add_vadd]
    exact (h (b +ᵥ x) U hu).trans (k x U hu)
  have hn : ∀ {a : G}, a ∈ W → -a ∈ W := by
    intro a h x U hu
    simpa using (h ((-a) +ᵥ x) U hu).symm
  have hz : (0 : G) ∈ W := by intro x U hu; simp
  let H : AddSubgroup G := ⟨⟨⟨W, ha⟩, hz⟩, hn⟩
  let F : Set X → Set (G × X) := fun U => {p | p.1 +ᵥ p.2 ∈ U ↔ p.2 ∈ U}
  have hF : ∀ U ∈ s, IsOpen (F U) := by
    intro U hU
    have h := hs U hU
    have c : Continuous (fun p : G × X => p.1 +ᵥ p.2) :=
      continuous_fst.vadd continuous_snd
    have e : F U = ((fun p : G × X => p.1 +ᵥ p.2) ⁻¹' U ∩ Prod.snd ⁻¹' U) ∪
        ((fun p : G × X => p.1 +ᵥ p.2) ⁻¹' Uᶜ ∩ Prod.snd ⁻¹' Uᶜ) := by
      ext p
      simp only [F, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_compl_iff]
      tauto
    rw [e]
    exact ((h.isOpen.preimage c).inter (h.isOpen.preimage continuous_snd)).union
      ((h.isClosed.isOpen_compl.preimage c).inter (h.isClosed.isOpen_compl.preimage continuous_snd))
  have ho : IsOpen (H : Set G) := by
    have e : (H : Set G) = (Prod.fst '' (⋂ U ∈ s, F U)ᶜ)ᶜ := by
      ext g
      change (∀ x : X, ∀ U ∈ s, (g +ᵥ x ∈ U ↔ x ∈ U)) ↔ _
      constructor
      · rintro h ⟨⟨a,x⟩,hx,ha'⟩
        change a = g at ha'
        subst a
        exact hx (Set.mem_iInter₂.mpr (fun U hU => h x U hU))
      · intro h x U hU
        have hx : (g,x) ∈ ⋂ V ∈ s, F V := by
          by_contra hno
          exact h ⟨(g,x),hno,rfl⟩
        exact Set.mem_iInter₂.mp hx U hU
    rw [e]
    exact (isClosedMap_fst_of_compactSpace _ (isOpen_biInter_finset hF).isClosed_compl).isOpen_compl
  letI : Finite (G ⧸ H) := H.quotient_finite_of_isOpen ho
  refine ⟨H.index, ?_, fun g => H.nsmul_index_mem g⟩
  exact Nat.card_pos (α := G ⧸ H)
