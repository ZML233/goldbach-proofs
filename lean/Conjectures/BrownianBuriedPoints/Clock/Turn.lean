import Conjectures.BrownianBuriedPoints.Clock.Reflect

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ClockAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ClockFoundation

variable {f : Ω} {a b t s r : ℝ} {y x : ℂ} {e : Option Route}

lemma cut_rev (ht : t ∈ Icc a b) : 1-t ∈ Icc (1-b) (1-a) :=
  ⟨sub_le_sub_left ht.2 _,sub_le_sub_left ht.1 _⟩

lemma cut_back (ht : t ∈ Icc (1-b) (1-a)) : 1-t ∈ Icc a b :=
  ⟨by linarith [ht.2],by linarith [ht.1]⟩

lemma rest_rev (ht : t ∈ rest a b) : 1-t ∈ rest (1-b) (1-a) := by
  rcases ht with h|h
  · exact .inr ⟨sub_le_sub_left h.2 _,sub_le_self _ h.1⟩
  exact .inl ⟨sub_nonneg.mpr h.2,sub_le_sub_left h.1 _⟩

lemma mirror_out (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (f : Ω) :
    MapsTo (mirror f) (exterior f a b) (exterior (back f) (1-b) (1-a)) := by
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨1-t,rest_rev ht,back_X f (rest_sub ha hab hb ht)⟩

lemma mirror_inside (ha : 0 ≤ a) (hb : b ≤ 1) (hy : y ∈ segment f a b) :
    mirror f y ∈ segment (back f) (1-b) (1-a) := by
  obtain ⟨t,ht,rfl⟩ := hy
  exact ⟨1-t,cut_rev ht,back_X f (show t ∈ I_unit from ⟨ha.trans ht.1,ht.2.trans hb⟩)⟩

lemma rev_in_unit (ha : 0 ≤ a) (hb : b ≤ 1) (f : Ω)
    (ht : t ∈ Icc (1-b) (1-a)) : X (back f) t = mirror f (X f (1-t)) := by
  have he := back_X f (show 1-t ∈ I_unit from
    ⟨ha.trans (cut_back ht).1,(cut_back ht).2.trans hb⟩)
  rwa [sub_sub_cancel] at he

lemma quiet_back (ha : 0 ≤ a) (hb : b ≤ 1)
    (hq : quiet f a b r) : quiet (back f) (1-b) (1-a) r := by
  intro u hu v hv
  rw [rev_in_unit ha hb f hu,rev_in_unit ha hb f hv,mirror_dist]
  exact hq _ (cut_back hu) _ (cut_back hv)

lemma eligible_back (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : eligible f s e a b) : eligible (back f) (1-s) (opposite e) (1-b) (1-a) := by
  have hs := rest_sub ha hab hb h.1
  refine ⟨rest_rev h.1,?_,?_⟩
  · rw [mark_back _ hs,back_X _ hs,mirror_cluster]
    exact h.2.1
  rcases h.2.2 with rfl|hd
  · exact .inl rfl
  right
  rw [back_X _ hs]
  apply disjoint_left.mpr
  rintro _ hm ⟨t,ht,rfl⟩
  rw [rev_in_unit ha hb _ ht,mirror_cluster] at hm
  exact disjoint_left.mp hd hm ⟨_,cut_back ht,rfl⟩

lemma hit_back (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (ht : t ∈ Icc a b) (hle : a+(b-a)/2 ≤ t)
    (h : X f t ∈ RClass (exterior f a b) x) :
    ∃ u ∈ Icc (1-b) ((1-b)+((1-a)-(1-b))/2),
      X (back f) u ∈ RClass (exterior (back f) (1-b) (1-a)) (mirror f x) := by
  refine ⟨1-t,⟨(cut_rev ht).1,by linarith⟩,?_⟩
  rw [back_X f (show t ∈ I_unit from ⟨ha.trans ht.1,ht.2.trans hb⟩)]
  exact convey (mirror_cont _) (mirror_inj _) (mirror_out ha hab hb f) h

end
end Conjectures.BrownianBuriedPoints.ClockAux
