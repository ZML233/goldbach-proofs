import Mathlib
open Filter Topology

theorem Conjectures.Bsd.SplitMeromorphicTrailingCongr : (by classical exact ∀ (f g : ℂ → ℂ), Meromorphic f → Meromorphic g → (∀ s : ℂ, 3 / 2 < s.re → f s = g s) → meromorphicTrailingCoeffAt f 1 = meromorphicTrailingCoeffAt g 1) := by
  intro f g hf hg h
  let U : Set ℂ := {x | f =ᶠ[𝓝[≠] x] g}
  have ho : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have he : ∀ᶠ y in 𝓝[≠] x, ∀ᶠ z in 𝓝 y, f z = g z :=
      eventually_nhdsNE_eventually_nhds_iff.mpr hx
    filter_upwards [eventually_nhdsWithin_iff.mp he] with y hy
    by_cases e : y = x
    · exact e.symm ▸ hx
    · exact (hy e).filter_mono nhdsWithin_le_nhds
  have hc : IsClosed U := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have hn : ¬ ∃ᶠ z in 𝓝[≠] x, f z = g z :=
      fun he => hx (((hf x).frequently_eq_iff_eventuallyEq (hg x)).mp he)
    have he : ∀ᶠ y in 𝓝[≠] x, ∀ᶠ z in 𝓝 y, f z ≠ g z :=
      eventually_nhdsNE_eventually_nhds_iff.mpr (not_frequently.mp hn)
    filter_upwards [eventually_nhdsWithin_iff.mp he] with y hy
    by_cases e : y = x
    · exact e.symm ▸ hx
    · intro hu
      have hu' : ∀ᶠ z in 𝓝[≠] y, f z = g z := hu
      obtain ⟨z, hz, hz'⟩ := (hu'.and ((hy e).filter_mono nhdsWithin_le_nhds)).exists
      exact hz' hz
  have hU : U.Nonempty := by
    refine ⟨2, ?_⟩
    have hr : ∀ᶠ z in 𝓝 (2:ℂ), 3/2 < z.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
    exact (hr.mono h).filter_mono nhdsWithin_le_nhds
  apply meromorphicTrailingCoeffAt_congr_nhdsNE
  change (1:ℂ) ∈ U
  rw [IsClopen.eq_univ ⟨hc, ho⟩ hU]
  exact Set.mem_univ _
