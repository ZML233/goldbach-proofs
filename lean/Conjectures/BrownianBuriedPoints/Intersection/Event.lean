import Conjectures.BrownianBuriedPoints.Intersection.Tests

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints.Splice modules
(MeasureZero, GridAccess, LocalAccess and LocalAccessMain), Apache-2.0.
-/

open Set Topology TopologicalSpace

namespace Conjectures.BrownianBuriedPoints.IntersectionAux

open MeasureTheory

def ContainsContinuum (A : Set ℂ) : Prop :=
  ∃ C : Set ℂ, C ⊆ A ∧ IsCompact C ∧ IsConnected C ∧ ¬ C.Subsingleton

/-- The reverse implication uses a minimal closed separator. Taking its closure
keeps the set inside the compact obstacle. -/
lemma continuum_iff_tests {A : Set ℂ} (ha : IsCompact A) :
    ContainsContinuum A ↔ ∃ i : Test, lo i ∈ window i \ A ∧ hi i ∈ window i \ A ∧
      Blocks (window i) (lo i) (hi i) A := by
  constructor
  · rintro ⟨C, hca, hc, hk, hn⟩
    obtain ⟨i, hl, hh, hb⟩ := exists_test ha hca hc hk.isPreconnected hn
    exact ⟨i, hl, hh, hb.mono hca⟩
  · rintro ⟨i, hl, hh, hb⟩
    obtain ⟨C, hca, hk, hblock⟩ := connected_obstacle (window_open i)
      (window_convex i) hl ha.isClosed hb
    have hns : ¬ C.Subsingleton := by
      intro hsing
      have hpc : IsPreconnected (window i \ C) := by
        rcases C.eq_empty_or_nonempty with he | ⟨x, hx⟩
        · simpa [he] using (window_convex i).isPreconnected
        · rw [hsing.eq_singleton_of_mem hx]
          exact puncture (window_open i) (window_convex i) x
      exact hblock (hpc.subset_connectedComponentIn ⟨hl.1, fun e => hl.2 (hca e)⟩
        Subset.rfl ⟨hh.1, fun e => hh.2 (hca e)⟩)
    have hsub := closure_minimal hca ha.isClosed
    obtain ⟨x,hx,_,_,_⟩ := not_subsingleton_iff.mp hns
    exact ⟨closure C, hsub, ha.of_isClosed_subset isClosed_closure hsub,
      ⟨⟨x, subset_closure hx⟩, hk.closure⟩, by intro hh; apply hns; intro z hz w hw; exact hh (subset_closure hz) (subset_closure hw)⟩

variable {Z : Type*} [TopologicalSpace Z]

lemma closed_exists_compact {Y : Type*} [TopologicalSpace Y] {C : Set Y}
    (hc : IsCompact C) (P : Z → Y → Prop) (hp : IsClosed {z : Z × Y | P z.1 z.2}) :
    IsClosed {z : Z | ∃ y ∈ C, P z y} := by
  have := isCompact_iff_compactSpace.mp hc
  let g (p : Z × C) : Z × Y := (p.1, p.2.val)
  have he : {z : Z | ∃ y ∈ C, P z y} =
      Prod.fst '' (g ⁻¹' {z : Z × Y | P z.1 z.2}) := by
    ext z
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨(z,⟨y,hy⟩), h, rfl⟩
    · rintro ⟨⟨w,y⟩, h, rfl⟩
      exact ⟨y.val, y.property, h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hp.preimage (show Continuous g by unfold g; fun_prop))

/-- A compact witness joining p to q in the complement persists on an open
set of parameters, by closedness of the incidence relation. -/
lemma closed_blocks (A : Z → Set ℂ) (hA : IsClosed {z : Z × ℂ | z.2 ∈ A z.1})
    (U : Set ℂ) (hu : IsOpen U) (p q : ℂ) :
    IsClosed {z : Z | Blocks U p q (A z)} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  have hm : q ∈ connectedComponentIn (U \ A z) p := not_not.mp hz
  have hcl : IsClosed (A z) := hA.preimage (Continuous.prodMk_right z)
  obtain ⟨C, hc, hk, hp, hq, hs⟩ := link_of_mem (hu.sdiff hcl) hm
  have hhit := closed_exists_compact hc (fun w x => x ∈ A w) hA
  refine ⟨_, ?_, hhit.isOpen_compl, ?_⟩
  · intro w hw hb
    apply hb
    exact hk.subset_connectedComponentIn (F := U \ A w) hp
      (fun x hx => ⟨(hs hx).1, fun e => hw ⟨x,hx,e⟩⟩) hq
  · rintro ⟨x,hx,he⟩
    exact (hs hx).2 he

lemma measurable_continuum [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (A : Z → Set ℂ) (ha : ∀ z, IsCompact (A z))
    (hA : IsClosed {z : Z × ℂ | z.2 ∈ A z.1}) :
    MeasurableSet {z : Z | ContainsContinuum (A z)} := by
  have hm (U : Set ℂ) (x : ℂ) : MeasurableSet {z : Z | x ∈ U \ A z} := by
    by_cases hx : x ∈ U
    · have he : {z : Z | x ∈ U \ A z} = {z : Z | x ∈ A z}ᶜ := by
        ext z
        simp [hx]
      rw [he]
      exact (hA.preimage (Continuous.prodMk_left x)).measurableSet.compl
    · simp [hx]
  have he : {z : Z | ContainsContinuum (A z)} = ⋃ i : Test,
      {z | lo i ∈ window i \ A z} ∩ {z | hi i ∈ window i \ A z} ∩
      {z | Blocks (window i) (lo i) (hi i) (A z)} := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, and_assoc]
    exact continuum_iff_tests (ha z)
  rw [he]
  exact MeasurableSet.iUnion fun i => ((hm _ _).inter (hm _ _)).inter
    (closed_blocks A hA _ (window_open i) _ _).measurableSet

end Conjectures.BrownianBuriedPoints.IntersectionAux
