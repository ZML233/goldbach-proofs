import Conjectures.BrownianBuriedPoints.Intersection.Janiszewski

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints.Splice modules
(MeasureZero, GridAccess, LocalAccess and LocalAccessMain), Apache-2.0.
-/

open Set Topology TopologicalSpace

namespace Conjectures.BrownianBuriedPoints.IntersectionAux

open Complex Metric Filter

variable {U A : Set ℂ} {p q : ℂ}

lemma connected_obstacle (ho : IsOpen U) (hc : Convex ℝ U) (hp : p ∈ U \ A)
    (ha : IsClosed A) (h : Blocks U p q A) :
    ∃ C ⊆ A, IsPreconnected C ∧ Blocks U p q C := by
  let S := {B : Set ℂ | IsClosed B ∧ Blocks U p q B}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hcs hi hn
    have := hn.to_subtype
    let F (i : c) := i.val
    have hF : ∀ i, IsClosed (F i) := fun i => (hcs i.property).1
    have hd : Directed (· ⊇ ·) F := by
      intro i j
      rcases hi.total i.property j.property with hij | hji
      · exact ⟨i, Subset.rfl, hij⟩
      · exact ⟨j, hji, Subset.rfl⟩
    exact ⟨⋂ i, F i, ⟨isClosed_iInter hF,
      blocks_iInter ho F hF hd (fun i => (hcs i.property).2)⟩,
      fun s hs => iInter_subset F ⟨s, hs⟩⟩
  obtain ⟨C, hca, hm⟩ := zorn_superset_nonempty S hchain A ⟨ha, h⟩
  obtain ⟨hcl, hb⟩ := show IsClosed C ∧ Blocks U p q C from hm.1
  refine ⟨C, hca, (isPreconnected_iff_subset_of_fully_disjoint_closed hcl).mpr ?_, hb⟩
  intro L R hl hr hsub hd
  have he : C = (C ∩ L) ∪ (C ∩ R) := by
    rw [← inter_union_distrib_left, inter_eq_self_of_subset_left hsub]
  have hp' : p ∈ U \ C := ⟨hp.1, fun e => hp.2 (hca e)⟩
  rw [he] at hp' hb
  rcases blocks_union ho hc (hcl.inter hl) (hcl.inter hr)
    (hd.mono inter_subset_right inter_subset_right) hp' hb with h1 | h2
  · exact Or.inl ((hm.2 (show C ∩ L ∈ S from ⟨hcl.inter hl, h1⟩) inter_subset_left).trans
      inter_subset_right)
  · exact Or.inr ((hm.2 (show C ∩ R ∈ S from ⟨hcl.inter hr, h2⟩) inter_subset_left).trans
      inter_subset_right)

lemma puncture (ho : IsOpen U) (hc : Convex ℝ U) (x : ℂ) :
    IsPreconnected (U \ {x}) := by
  by_cases hx : x ∈ U
  case neg =>
    rw [show U \ {x} = U from Subset.antisymm sdiff_subset (fun z hz => ⟨hz, fun e => hx ((mem_singleton_iff.mp e) ▸ hz)⟩)]
    exact hc.isPreconnected
  have he (v : ℂ) : ∀ᶠ r : ℝ in 𝓝[>] 0, x + (r : ℂ) * v ∈ U := by
    have ht : Continuous (fun r : ℝ => x + (r : ℂ) * v) := by fun_prop
    exact (ht.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (ho.eventually_mem (by simp [hx]))
  obtain ⟨r, hr, h1, h2, h3⟩ := (eventually_mem_nhdsWithin.and
    ((he (1 + I)).and ((he (-1 + I)).and (he (-1 - I))))).exists
  change 0 < r at hr
  let L := U ∩ {z : ℂ | z.re < x.re}
  let R := U ∩ {z : ℂ | x.re < z.re}
  let B := U ∩ {z : ℂ | z.im < x.im}
  let T := U ∩ {z : ℂ | x.im < z.im}
  have hrt : (R ∩ T).Nonempty := ⟨_, ⟨h1, by simp [hr]⟩, ⟨h1, by simp [hr]⟩⟩
  have hlt : (L ∩ (R ∪ T)).Nonempty :=
    ⟨_, ⟨h2, by simp [hr]⟩, Or.inr ⟨h2, by simp [hr]⟩⟩
  have hbl : (B ∩ (L ∪ (R ∪ T))).Nonempty :=
    ⟨_, ⟨h3, by simp [hr]⟩, Or.inl ⟨h3, by simp [hr]⟩⟩
  have heq : U \ {x} = B ∪ (L ∪ (R ∪ T)) := by
    ext z
    simp only [B, L, R, T, Set.mem_sdiff, mem_singleton_iff, Complex.ext_iff, mem_union,
      mem_inter_iff, mem_ofPred_eq]
    grind only
  rw [heq]
  exact (hc.inter (convex_halfSpace_im_lt _)).isPreconnected.union' hbl
    ((hc.inter (convex_halfSpace_re_lt _)).isPreconnected.union' hlt
      ((hc.inter (convex_halfSpace_re_gt _)).isPreconnected.union' hrt
        (hc.inter (convex_halfSpace_im_gt _)).isPreconnected))

end Conjectures.BrownianBuriedPoints.IntersectionAux
