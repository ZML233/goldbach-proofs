import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Finiteness.Basic

theorem Conjectures.Bsd.ClosurePolarSelectIndependent : (by classical exact ∀ {K : Type*} {V : Type*} {ι : Type*} {σ : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] {u : σ → V} {W : Submodule K V} [Module.Finite K W], Submodule.span K (Set.range u) = W → Module.finrank K W = Fintype.card ι → ∃ c : ι → σ, LinearIndependent K (u ∘ c)) := by
  classical
  intro K V ι σ _ _ _ _ u W _ hW hc
  obtain ⟨κ,v,_,hs,hl⟩ := exists_linearIndependent' K u
  have he := hs.trans hW
  obtain ⟨t,ht⟩ := (Module.Finite.iff_fg.mp (inferInstance : Module.Finite K W))
  haveI : Finite κ := hl.finite_of_le_span_finite _ (t : Set V) (by
    rw [ht,← he]
    exact Submodule.subset_span)
  letI := Fintype.ofFinite κ
  have hcard : Fintype.card ι = Fintype.card κ := by
    rw [← hc,← he]
    exact finrank_span_eq_card hl
  let e := Fintype.equivOfCardEq hcard
  exact ⟨v ∘ e, hl.comp e e.injective⟩
