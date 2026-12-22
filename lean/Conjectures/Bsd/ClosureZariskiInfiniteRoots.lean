import Mathlib

theorem Conjectures.Bsd.ClosureZariskiInfiniteRoots : (by classical exact ∀ {K : Type*} [Field K] [CharZero K] [IsAlgClosed K], Set.Infinite {x : K | IsOfFinOrder x}) := by
  intro K _ _ _ h
  obtain ⟨n,hn⟩ := (h.image orderOf).bddAbove
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (n+1)
  exact Nat.not_succ_le_self n (hn ⟨ζ,hζ.isOfFinOrder (Nat.succ_ne_zero _),hζ.eq_orderOf.symm⟩)
