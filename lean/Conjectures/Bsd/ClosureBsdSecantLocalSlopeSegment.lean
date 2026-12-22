import Mathlib

theorem Conjectures.Bsd.ClosureBsdSecantLocalSlopeSegment : (by classical exact ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (hf : Continuous f) (D H : E) (c : ℝ) {s : ℝ} (hs : 0 ≤ s) (h : ∀ u ∈ Set.Icc 0 s, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Iio 0 ∪ Set.Ioi 0), c ≤ (f (D + u • H + t • H) - f (D + u • H)) / t + ε), s * c ≤ f (D + s • H) - f D) := by
  classical
  intro E _ _ f hf D H c s hs h
  let g : ℝ → ℝ := fun u => f (D + u • H) - c * u
  have hg_cont : Continuous g :=
    (hf.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      (continuous_const.mul continuous_id)
  have hgoal : ∀ ε : ℝ, 0 < ε → g 0 ≤ g s + ε * s := by
    intro ε hε
    let k : ℝ → ℝ := fun u => g u + ε * u
    let S : Set ℝ := { u ∈ Set.Icc 0 s | k 0 ≤ k u }
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hs⟩, le_rfl⟩
    have hS_ne : S.Nonempty := ⟨0, h0S⟩
    have hS_bdd : BddAbove S := ⟨s, fun u hu => hu.1.2⟩
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le continuous_const (hg_cont.add (continuous_const.mul continuous_id)))
    let m : ℝ := sSup S
    have hmS : m ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hm_eq : m = s := by
      by_contra hne
      have hmlt : m < s := lt_of_le_of_ne hmS.1.2 hne
      have hev := h m hmS.1 ε hε
      have hpos_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          c ≤ (f (D + m • H + t • H) - f (D + m • H)) / t + ε :=
        hev.filter_mono (nhdsWithin_mono 0 Set.subset_union_right)
      have hsmall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo 0 (s - m) := by
        have h1 : Set.Iio (s - m) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (sub_pos.mpr hmlt))
        exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin h1) fun t ht => ⟨ht.1, ht.2⟩
      obtain ⟨t, ht_slope, ht_ioo⟩ := (hpos_ev.and hsmall).exists
      have ht_pos : 0 < t := ht_ioo.1
      have hmt_le : m + t ≤ s := by linarith [ht_ioo.2]
      have hmt_icc : m + t ∈ Set.Icc 0 s := ⟨by linarith [hmS.1.1], hmt_le⟩
      have hvec : D + (m + t) • H = D + m • H + t • H := by
        rw [add_smul, add_assoc]
      have hk_le : k m ≤ k (m + t) := by
        have hmul : c * t ≤ (f (D + m • H + t • H) - f (D + m • H)) + ε * t := by
          have := mul_le_mul_of_nonneg_right ht_slope ht_pos.le
          field_simp [ht_pos.ne'] at this
          linarith
        dsimp [k, g]
        rw [hvec]
        linarith
      have hmtS : m + t ∈ S := ⟨hmt_icc, hmS.2.trans hk_le⟩
      have hle_m : m + t ≤ m := le_csSup hS_bdd hmtS
      linarith
    have hks : k 0 ≤ k s := hm_eq ▸ hmS.2
    dsimp [k] at hks
    linarith
  have hge : g 0 ≤ g s := by
    by_contra hlt
    push_neg at hlt
    by_cases hs0 : s = 0
    · subst hs0; linarith
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have := hgoal ((g 0 - g s) / (2 * s)) (by positivity)
      have : ((g 0 - g s) / (2 * s)) * s = (g 0 - g s) / 2 := by
        field_simp [hs_pos.ne']
      linarith
  dsimp [g] at hge
  simp only [zero_smul, add_zero, mul_zero, sub_zero] at hge
  linarith
