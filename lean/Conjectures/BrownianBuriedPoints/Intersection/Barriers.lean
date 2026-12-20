import Conjectures.BrownianBuriedPoints.Splice.MeasureZero
import Conjectures.BrownianBuriedPoints.Splice.LocalAccessMain
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.UrysohnsLemma

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints.Splice modules
(MeasureZero, GridAccess, LocalAccess and LocalAccessMain), Apache-2.0.
-/

open Set Topology TopologicalSpace

namespace Conjectures.BrownianBuriedPoints.IntersectionAux

/-- Separation is tested in the open set U. The obstacle A lives in the whole plane. -/
def Blocks (U : Set ℂ) (p q : ℂ) (A : Set ℂ) : Prop :=
  q ∉ connectedComponentIn (U \ A) p

variable {U A B T : Set ℂ} {p q : ℂ}

lemma Blocks.mono (h : Blocks U p q A) (hab : A ⊆ B) : Blocks U p q B :=
  fun hq => h (connectedComponentIn_mono p (sdiff_subset_sdiff Subset.rfl hab) hq)

lemma Blocks.symm (h : Blocks U p q A) : Blocks U q p A := by
  intro hp
  apply h
  have hq := connectedComponentIn_nonempty_iff.mp (show (connectedComponentIn (U \ A) q).Nonempty from ⟨p, hp⟩)
  rw [← connectedComponentIn_eq hp]
  exact mem_connectedComponentIn hq

lemma link_of_mem (ho : IsOpen U) (h : q ∈ connectedComponentIn U p) :
    ∃ C : Set ℂ, IsCompact C ∧ IsPreconnected C ∧ p ∈ C ∧ q ∈ C ∧ C ⊆ U := by
  have hp : p ∈ U := connectedComponentIn_nonempty_iff.mp ⟨q, h⟩
  have hc := ho.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hp)
  obtain ⟨γ, hγ⟩ := hc.joinedIn p (mem_connectedComponentIn hp) q h
  refine ⟨range γ, isCompact_range γ.continuous, isPreconnected_range γ.continuous,
    ⟨0, γ.source⟩, ⟨1, γ.target⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact connectedComponentIn_subset _ _ (hγ t)

lemma blocks_iInter {ι : Type*} [Nonempty ι] (ho : IsOpen U) (F : ι → Set ℂ)
    (hcl : ∀ i, IsClosed (F i)) (hd : Directed (· ⊇ ·) F)
    (h : ∀ i, Blocks U p q (F i)) : Blocks U p q (⋂ i, F i) := by
  intro hm
  obtain ⟨C, hc, hk, hp, hq, hC⟩ := link_of_mem (ho.sdiff (isClosed_iInter hcl)) hm
  obtain ⟨i, hi⟩ := hc.elim_directed_family_closed F hcl
    (disjoint_left.mpr fun _ hx => (hC hx).2) hd
  exact h i (hk.subset_connectedComponentIn (F := U \ F i) hp
    (fun _ hx => ⟨(hC hx).1, disjoint_left.mp hi hx⟩) hq)

lemma side_closed (ho : IsOpen U) (ha : IsClosed A) (_hp : p ∈ U \ A)
    {x : ℂ} (hx : x ∈ closure (connectedComponentIn (U \ A) p)) (hxu : x ∈ U \ A) :
    x ∈ connectedComponentIn (U \ A) p := by
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp hx _
    (ho.sdiff ha).connectedComponentIn (mem_connectedComponentIn hxu)
  have he := connectedComponentIn_eq hz
  rw [connectedComponentIn_eq hz', ← he]
  exact mem_connectedComponentIn hxu

lemma Blocks.trim (h : Blocks U p q A) (ho : IsOpen U) (ha : IsClosed A)
    (hp : p ∈ U \ A) :
    Blocks U p q (A ∩ closure (connectedComponentIn (U \ A) p)) := by
  let P := connectedComponentIn (U \ A) p
  let R := connectedComponentIn (U \ (A ∩ closure P)) p
  have hsub : R ⊆ P := by
    apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (ho.sdiff ha).connectedComponentIn
    · exact ⟨p, mem_connectedComponentIn ⟨hp.1, fun e => hp.2 e.1⟩,
        mem_connectedComponentIn hp⟩
    · rintro x ⟨hxc, hxr⟩
      have hx := connectedComponentIn_subset _ _ hxr
      exact side_closed ho ha hp hxc ⟨hx.1, fun e => hx.2 ⟨e, hxc⟩⟩
  exact fun hq => h (hsub hq)

lemma Blocks.common (h : Blocks U p q A) (ho : IsOpen U) (ha : IsClosed A)
    (hp : p ∈ U \ A) (hq : q ∈ U \ A) {x : ℂ} (hx : x ∈ U)
    (hxp : x ∈ closure (connectedComponentIn (U \ A) p))
    (hxq : x ∈ closure (connectedComponentIn (U \ A) q)) : x ∈ A := by
  by_contra hn
  have xp := side_closed ho ha hp hxp ⟨hx, hn⟩
  have xq := side_closed ho ha hq hxq ⟨hx, hn⟩
  apply h
  rw [connectedComponentIn_eq xp, ← connectedComponentIn_eq xq]
  exact mem_connectedComponentIn hq

end Conjectures.BrownianBuriedPoints.IntersectionAux
