import Mathlib

theorem Conjectures.Bsd.ClosureCoeffMax : (by classical exact ∀ {σ : Type*} {K : Type*} {Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] [LinearOrder σ] (v : Valuation K Γ) (p : MvPolynomial σ K), p ≠ 0 → ∃ a : σ →₀ ℕ, 0 < v (p.coeff a) ∧ (∀ (i : σ →₀ ℕ), v (p.coeff i) ≤ v (p.coeff a)) ∧ ∀ (i : σ →₀ ℕ), toLex a < toLex i → v (p.coeff i) < v (p.coeff a)) := by
  classical
  intro σ K Γ _ _ _ v p hp
  obtain ⟨b,hb,h⟩ := p.support.exists_max_image (fun i => v (p.coeff i))
    (MvPolynomial.support_nonempty.mpr hp)
  have hv : 0 < v (p.coeff b) := pos_iff_ne_zero.mpr (by simpa using MvPolynomial.mem_support_iff.mp hb)
  let s := p.support.filter fun i => v (p.coeff i) = v (p.coeff b)
  obtain ⟨a,ha,hm⟩ := s.exists_max_image toLex ⟨b,Finset.mem_filter.mpr ⟨hb,rfl⟩⟩
  refine ⟨a,?_⟩
  rw [(Finset.mem_filter.mp ha).2]
  have he : ∀ i, v (p.coeff i) ≤ v (p.coeff b) := by
    intro i
    by_cases hi : i ∈ p.support
    · exact h i hi
    · rw [not_iff_not.mpr MvPolynomial.mem_support_iff,not_not] at hi
      rw [hi,map_zero]; exact hv.le
  refine ⟨hv,he,fun i hi => lt_of_le_of_ne (he i) fun h' => ?_⟩
  have h0 : p.coeff i ≠ 0 := by
    intro hh
    rw [hh,map_zero] at h'
    exact hv.ne h'
  exact hi.not_ge (hm i (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr h0,h'⟩))
