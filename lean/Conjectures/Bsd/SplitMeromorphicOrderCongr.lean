import Mathlib

theorem Conjectures.Bsd.SplitMeromorphicOrderCongr : (by classical exact ∀ (f g : ℂ → ℂ), Meromorphic f → Meromorphic g → (∀ s : ℂ, 3 / 2 < s.re → f s = g s) → ∀ z : ℂ, meromorphicOrderAt f z = meromorphicOrderAt g z) := by
  intro f g hf hg he z
  have hz : ∀ u, meromorphicOrderAt (f - g) u = ⊤ := by
    apply (hf.sub hg).exists_meromorphicOrderAt_eq_top_iff_forall.mp
    refine ⟨2, meromorphicOrderAt_eq_top_iff.mpr ?_⟩
    have h : ∀ᶠ s in nhds (2 : ℂ), 3 / 2 < s.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : 3 / 2 < (2 : ℂ).re))
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
    exact sub_eq_zero.mpr (he s hs)
  apply meromorphicOrderAt_congr
  exact (meromorphicOrderAt_eq_top_iff.mp (hz z)).mono fun _ hu => sub_eq_zero.mp hu
