import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomCosetCollar : (by classical exact ∀ {X G A : Type*} [TopologicalSpace X] [TopologicalSpace G] [T2Space G] [CompactSpace G] [TopologicalSpace A] {F F' : Set X}, IsClosed F → IsClosed F' → Disjoint F F' → ∀ {c : A × G → X}, Continuous c → ∀ a : A, ∃ (J : Set G) (U : Set G), IsCompact J ∧ IsOpen U ∧ J ⊆ U ∧ ∀ᶠ s in nhds a, ∀ g : G, (c (s, g) ∈ F → g ∈ J) ∧ (c (s, g) ∈ F' → g ∉ U)) := by
  intro X G A _ _ _ _ _ F F' hF hF' hd c hc a
  have ha : Continuous (fun g : G => c (a, g)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have hv : ((fun g : G => c (a, g)) ⁻¹' F) ⊆ ((fun g : G => c (a, g)) ⁻¹' F')ᶜ :=
    fun _ h h' => Set.disjoint_left.mp hd h h'
  obtain ⟨U, hu, h1, h2⟩ :=
    normal_exists_closure_subset (hF.preimage ha) (hF'.preimage ha).isOpen_compl hv
  obtain ⟨V, hv', h3, h4⟩ := normal_exists_closure_subset (hF.preimage ha) hu h1
  have avoid (D : Set X) (K : Set G) (hD : IsClosed D) (hK : IsClosed K)
      (h : ∀ g, c (a, g) ∈ D → g ∉ K) :
      ∀ᶠ s in nhds a, ∀ g, c (s, g) ∈ D → g ∉ K := by
    let B := (c ⁻¹' D) ∩ (Prod.snd ⁻¹' K)
    have hb : IsClosed (Prod.fst '' B) :=
      isClosedMap_fst_of_compactSpace _ ((hD.preimage hc).inter (hK.preimage continuous_snd))
    have hna : a ∈ (Prod.fst '' B)ᶜ := by
      rintro ⟨⟨s,g⟩,⟨hs,hg⟩,rfl⟩
      exact h g hs hg
    filter_upwards [hb.isOpen_compl.mem_nhds hna] with s hs g hg hk
    exact hs ⟨(s,g),⟨hg,hk⟩,rfl⟩
  refine ⟨closure V, U, isClosed_closure.isCompact, hu, h4, ?_⟩
  filter_upwards [avoid F Vᶜ hF hv'.isClosed_compl (fun _ hg hn => hn (h3 hg)),
    avoid F' (closure U) hF' isClosed_closure (fun _ hg hk => h2 hk hg)] with s hs hs' g
  exact ⟨fun hg => subset_closure (not_not.mp (hs g hg)),
    fun hg hk => hs' g hg (subset_closure hk)⟩
