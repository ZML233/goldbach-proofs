import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Module.Basic
open Filter
theorem Conjectures.Bsd.ClosureExistsLimLinear : (by classical exact ∀ {ι : Type*} (l : Filter ι), l ≠ ⊥ → ∃ m : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Filter.Tendsto f l (nhds x) → m f = x) := by
  classical
  intro ι l hl
  letI : NeBot l := ⟨hl⟩
  let S : Set (ι → ℝ) := {f | ∃ x, Tendsto f l (nhds x)}
  let C := Submodule.span ℝ S
  have hs (f : ι → ℝ) (hf : f ∈ Submodule.span ℝ S) : ∃ x, Tendsto f l (nhds x) := by
    induction hf using Submodule.span_induction with
    | mem f h => exact h
    | zero => exact ⟨0,tendsto_const_nhds⟩
    | add f g _ _ ih jh =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨y,hy⟩ := jh
      exact ⟨x+y, hx.add hy⟩
    | smul c f _ ih =>
      obtain ⟨x,hx⟩ := ih
      exact ⟨c • x, hx.const_smul c⟩
  have h (f : C) : ∃ x, Tendsto f.val l (nhds x) := hs _ f.property
  let u (f : C) := Classical.choose (h f)
  have hu (f : C) : Tendsto f.val l (nhds (u f)) := Classical.choose_spec (h f)
  let v : C →ₗ[ℝ] ℝ :=
    { toFun := u
      map_add' := fun f g => tendsto_nhds_unique (hu (f+g)) ((hu f).add (hu g))
      map_smul' := fun c f => tendsto_nhds_unique (hu (c • f)) ((hu f).const_smul c) }
  obtain ⟨m,hm⟩ := LinearMap.exists_extend v
  refine ⟨m, ?_⟩
  intro f x hx
  let y : C := ⟨f, Submodule.subset_span (show f ∈ S from ⟨x,hx⟩)⟩
  exact (LinearMap.congr_fun hm y).trans (tendsto_nhds_unique (hu y) hx)
