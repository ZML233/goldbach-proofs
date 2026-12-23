import Mathlib

theorem Conjectures.CenterManuscripts.FibreShiftExists : (
by
  classical
  exact ∀ (K : Type) [Field K] [Infinite K] (S : Finset K) (f : K → Polynomial K), (∀ x ∈ S, f x ≠ 0) → ∃ t : K, ∀ x ∈ S, (f x).eval t ≠ 0) := by
  classical
  intro K _ _ S f hf
  let U : Set K := ⋃ x ∈ S, {t : K | (f x).IsRoot t}
  have hUfin : U.Finite := by
    refine Set.Finite.biUnion S.finite_toSet ?_
    intro x hx
    exact Polynomial.finite_setOfPred_isRoot (hf x hx)
  obtain ⟨t, ht⟩ := hUfin.exists_notMem
  refine ⟨t, ?_⟩
  intro x hx
  have hnotroot : ¬ (f x).IsRoot t := by
    intro hr
    exact ht (Set.mem_iUnion₂.mpr ⟨x, hx, hr⟩)
  exact hnotroot
