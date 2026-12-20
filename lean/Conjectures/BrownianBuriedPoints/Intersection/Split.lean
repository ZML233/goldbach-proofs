import Conjectures.BrownianBuriedPoints.Intersection.Barriers

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints.Splice modules
(MeasureZero, GridAccess, LocalAccess and LocalAccessMain), Apache-2.0.
-/

open Set Topology TopologicalSpace

namespace Conjectures.BrownianBuriedPoints.IntersectionAux

variable {U T D O W : Set ℂ} {p q : ℂ}

def Good (U T : Set ℂ) (p q : ℂ) (D O : Set ℂ) : Prop :=
  ∃ A : Set ℂ, IsClosed A ∧ A ⊆ T ∧ A ⊆ O ∧ Disjoint A D ∧ Blocks U p q A

def Fresh (U T : Set ℂ) (p q : ℂ) (D : Set ℂ) : Prop :=
  ∀ O, IsOpen O → Good U T p q D O → ∀ x : ℂ, Good U T p q (insert x D) O

/-- A countable set takes care of all the open regions where countably many
points suffice to hit the barriers. This uses only the upper Vietoris opens. -/
lemma exists_fresh (U T : Set ℂ) (p q : ℂ) (ht : IsCompact T) :
    ∃ D : Set ℂ, D.Countable ∧ Fresh U T p q D := by
  classical
  let I := {i : Set ℂ × Set ℂ // IsOpen i.1 ∧ i.2.Countable ∧ ¬Good U T p q i.2 i.1}
  let V (i : I) := {K : Compacts ℂ | (K : Set ℂ) ⊆ i.val.1}
  obtain ⟨s, hs, he⟩ := isOpen_iUnion_countable V
    (fun i => Compacts.isOpen_subsets_of_isOpen i.property.1)
  let E := ⋃ i ∈ s, i.val.2
  have hc : E.Countable := hs.biUnion fun i _ => i.property.2.1
  refine ⟨E, hc, ?_⟩
  rintro O ho ⟨A, ha, hat, hao, had, hb⟩ x
  by_contra hn
  let i : I := ⟨(O, insert x E), ho, hc.insert _, hn⟩
  let K : Compacts ℂ := ⟨A, ht.of_isClosed_subset ha hat⟩
  have hmem : K ∈ ⋃ j, V j := mem_iUnion.mpr ⟨i, hao⟩
  rw [← he] at hmem
  obtain ⟨j, hj, hkj⟩ := mem_iUnion₂.mp hmem
  exact j.property.2.2 ⟨A, ha, hat, hkj, had.mono_right
    (fun _ hz => mem_biUnion hj hz), hb⟩

/-- Take finitely many obstacles with empty common intersection. At each point of
the strip the two extreme frontiers of their union cannot both be present. -/
lemma split_sides (ht : IsCompact T) (ho : IsOpen U) (hp : p ∈ U \ T)
    (hq : q ∈ U \ T) (hf : Fresh U T p q D) (hO : IsOpen O)
    (hg : Good U T p q D O) :
    ∃ A : Set ℂ, IsClosed A ∧ A ⊆ T ∧ A ⊆ O ∧ Disjoint A D ∧ Blocks U p q A ∧
      ∀ x ∈ U, x ∈ closure (connectedComponentIn (U \ A) p) →
        x ∉ closure (connectedComponentIn (U \ A) q) := by
  classical
  have hx : ∀ x : ℂ, ∃ A : Set ℂ, IsClosed A ∧ A ⊆ T ∧ A ⊆ O ∧
      Disjoint A (insert x D) ∧ Blocks U p q A := hf O hO hg
  choose F hc hs hO' hd hb using hx
  have hi : Disjoint T (⋂ i, F i) := disjoint_left.mpr fun x _ he =>
    disjoint_left.mp (hd x) (mem_iInter.mp he x) (mem_insert _ _)
  obtain ⟨s, hs'⟩ := ht.elim_finite_subfamily_closed F hc hi
  let A := ⋃ i ∈ insert (0 : ℂ) s, F i
  have sub (i : ℂ) (hi : i ∈ insert (0 : ℂ) s) : F i ⊆ A :=
    fun _ h => mem_iUnion₂.mpr ⟨i, hi, h⟩
  have hat : A ⊆ T := iUnion₂_subset fun i _ => hs i
  have hba : Blocks U p q A := (hb 0).mono (sub 0 (Finset.mem_insert_self _ _))
  have hca : IsClosed A := isClosed_biUnion_finset fun i _ => hc i
  refine ⟨A, hca, hat, iUnion₂_subset fun i _ => hO' i, ?_, hba, ?_⟩
  · refine disjoint_left.mpr fun x hxa hxd => ?_
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hxa
    exact disjoint_left.mp (hd i) hi (mem_insert_of_mem _ hxd)
  · intro x hxu hxp hxq
    have hxa := hba.common ho hca ⟨hp.1, fun h => hp.2 (hat h)⟩
      ⟨hq.1, fun h => hq.2 (hat h)⟩ hxu hxp hxq
    apply disjoint_left.mp hs' (hat hxa)
    refine mem_iInter₂.mpr fun i hi => ?_
    have hia := sub i (Finset.mem_insert_of_mem hi)
    exact (hb i).common ho (hc i) ⟨hp.1, fun h => hp.2 (hs i h)⟩
      ⟨hq.1, fun h => hq.2 (hs i h)⟩ hxu
      (closure_mono (connectedComponentIn_mono p (sdiff_subset_sdiff Subset.rfl hia)) hxp)
      (closure_mono (connectedComponentIn_mono q (sdiff_subset_sdiff Subset.rfl hia)) hxq)

end Conjectures.BrownianBuriedPoints.IntersectionAux
