import Conjectures.BrownianBuriedPoints.Clock.Compact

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

variable {S A B W : Set ℂ} {x y z : ℂ} {g : ℝ → ℂ} {n : ℕ}

lemma truncate (hs : IsClosed S) (hw : IsClosed W)
    (hg : ContinuousOn g I_unit) (hi : InjOn g I_unit) (ht : MapsTo g I_unit (S ∪ W))
    (h₀ : g 0 ∉ W) (h₁ : g 1 ∈ B) :
    ∃ q : ℝ → ℂ, ContinuousOn q I_unit ∧ InjOn q I_unit ∧ MapsTo q I_unit S ∧
      q 0 = g 0 ∧ q 1 ∈ W ∪ B ∧ q '' I_unit ⊆ g '' I_unit := by
  by_cases h : (I_unit ∩ g ⁻¹' W).Nonempty
  swap
  · exact ⟨g,hg,hi,fun t ht' => (ht ht').resolve_right fun e => h ⟨t,ht',e⟩,
      rfl,.inr h₁,Subset.rfl⟩
  obtain ⟨u,hu,hl⟩ := (isCompact_Icc.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed isClosed_Icc hw) inter_subset_left).exists_isLeast h
  have hu₀ : 0 < u := hu.1.1.lt_of_ne (fun e => h₀ (e.symm ▸ (show g u ∈ W from hu.2)))
  have hm : Ico (0:ℝ) u ⊆ I_unit ∩ g ⁻¹' S := by
    intro t hti
    have htu : t ∈ I_unit := ⟨hti.1,hti.2.le.trans hu.1.2⟩
    exact ⟨htu,(ht htu).resolve_right fun e => hti.2.not_ge (hl ⟨htu,e⟩)⟩
  have hm' := closure_minimal hm (hg.preimage_isClosed_of_isClosed isClosed_Icc hs)
  rw [closure_Ico hu₀.ne] at hm'
  let q := pathSub g 0 u
  have hsub : q '' I_unit ⊆ g '' Icc 0 u := (pathSub_mapsTo_Icc hu₀.le).image_subset
  refine ⟨q,pathSub_continuousOn zero_mem_I_unit hu.1 hg,?_,
    mapsTo_iff_image_subset.mpr (hsub.trans (image_subset_iff.mpr (hm'.trans inter_subset_right))),
    pathSub_zero _ _ _,.inl (by unfold q; rw [pathSub_one]; exact hu.2),
    hsub.trans (image_mono (Icc_subset_Icc_right hu.1.2))⟩
  intro s hs t ht he
  have hst : ∀ v ∈ I_unit, v*u ∈ I_unit := fun v hv =>
    ⟨mul_nonneg hv.1 hu₀.le,(mul_le_of_le_one_left hu₀.le hv.2).trans hu.1.2⟩
  simp only [q,pathSub,mul_zero,zero_add] at he
  exact mul_right_cancel₀ hu₀.ne' (hi (hst _ hs) (hst _ ht) he)

lemma trim (hs : IsClosed S) (hw : IsClosed W)
    (hd : Disjoint A W) (h : arc (S ∪ W) A B n) : arc S A (W ∪ B) n := by
  obtain ⟨g,hg,hdis⟩ := h
  choose q hq hi ht h₀ h₁ hsub using fun i => truncate hs hw (hg i).1 (hg i).2.1
    (hg i).2.2.1 (disjoint_left.mp hd (hg i).2.2.2.1) (hg i).2.2.2.2
  exact ⟨q,fun i => ⟨hq i,hi i,ht i,(h₀ i).symm ▸ (hg i).2.2.2.1,h₁ i⟩,
    fun i j hne => (hdis i j hne).mono (hsub i) (hsub j)⟩

lemma cut_window (hs : IsClosed S) (hw : IsCompact W) (hx : x ∉ W) (hy : y ∈ RClass (S ∪ W) x) :
    (RClass S x ∩ W).Nonempty ∨ y ∈ RClass S x := by
  by_cases e : x = y
  · subst y
    exact .inr (related_self (hy.1.resolve_right hx))
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hw.isClosed.isOpen_compl _ hx
  have hc : comes S x (W ∪ {y}) := by
    intro r hr n
    have hh := trim hs hw.isClosed
      (show Disjoint (ball x (min δ r)) W from disjoint_left.mpr fun _ hz =>
        hsub (ball_subset_ball (min_le_left _ _) hz))
      (hy.2.2.resolve_left e _ (lt_min hδ hr) n)
    refine arc_expand hh Subset.rfl (ball_subset_ball (min_le_right _ _)) (union_subset ?_
      ((ball_subset_ball (min_le_right _ _)).trans (ball_subset_thickening (Or.inr rfl) r)))
    exact fun z hz => mem_thickening_iff.mpr ⟨z,.inl hz,by simpa⟩
  obtain ⟨p,hp,hp'|hp'⟩ := comes_hit hs (hw.union isCompact_singleton) hc
  · exact .inl ⟨p,hp,hp'⟩
  exact .inr ((show p = y from hp') ▸ hp)

lemma freeze (hs : IsClosed S) (hw : IsCompact W) (hx : x ∈ S ∪ W)
    (hd : Disjoint (RClass (S ∪ W) x) W) : RClass (S ∪ W) x = RClass S x := by
  refine Subset.antisymm (fun _ hy =>
    (cut_window hs hw (disjoint_left.mp hd (related_self hx)) hy).resolve_left ?_)
    (fun _ hy => related_mono hy subset_union_left)
  rintro ⟨z,hz,hz'⟩
  exact disjoint_left.mp hd (related_mono hz subset_union_left) hz'

end
end Conjectures.BrownianBuriedPoints.ClockAux
